import TheEndOfRH.GL2LitSym.Spine.Grid
import TheEndOfRH.GL2AdjointMismatch.Spine.Fiber

/-! Native GoodEuler coefficients and the all-number-field R07 test.
Each F retains its own exceptional set, including any extra omissions.
Neither the lift nor a local exponent occurs in the arithmetic predicate. -/

set_option autoImplicit false
noncomputable section

namespace R07GL2.GoodEuler

open GrandRHGL12.Arithmetic R07GL2.GoodGrid
open scoped Classical NumberField BigOperators

universe u
variable {K : Type u} [Field K] [NumberField K]

/-- Finite arithmetic support obtained from the native prime-ideal coding. -/
theorem finite_good (F : CuspEigen K) (M : ℕ) :
    Set.Finite {v : PrimePlace K | v ∉ F.bad ∧ q v ≤ M} := by
  obtain ⟨d, p, f, slot, hp, hf, hq, hinj⟩ := GL2Mismatch.place_data K
  let S : Set (PrimePlace K) := {v | v ∉ F.bad ∧ q v ≤ M}
  have bound (v : S) : p v.val < M+1 := by
    have hl : p v.val ≤ q v.val := by
      rw [hq]
      simpa only [pow_one] using Nat.pow_le_pow_right (hp v.val).pos (show 1 ≤ f v.val from hf v.val)
    exact Nat.lt_succ_of_le (hl.trans v.property.2)
  let code : S → Fin (M+1) × Fin d := fun v => (⟨p v.val, bound v⟩, slot v.val)
  have hc : Function.Injective code := by
    intro v w h
    -- Forget the bound on the rational prime and retain the slot.
    have hpair := congrArg (fun z : Fin (M+1) × Fin d => (z.1.val, z.2)) h
    apply Subtype.ext
    apply hinj
    exact hpair
  change S.Finite
  exact Set.finite_coe_iff.mp (Finite.of_injective code hc)

def places (F : CuspEigen K) (n : ℕ) : Finset (PrimePlace K) :=
  (finite_good F (cutoff n)).toFinset

@[simp] theorem mem_places (F : CuspEigen K) (n : ℕ) (v : PrimePlace K) :
    v ∈ places F n ↔ v ∉ F.bad ∧ q v ≤ cutoff n := by
  simp [places]

/-- The coefficient of T^j in the reciprocal of
1 − xT + (2x−2)T² − xT³ + T⁴, where x is the squared Hecke modulus. -/
def factor (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | 2 => x^2 - 2*x + 2
  | 3 => x^3 - 4*x^2 + 5*x
  | j + 4 => x * factor x (j+3) - (2*x-2) * factor x (j+2) +
      x * factor x (j+1) - factor x j

theorem denominator (x T : ℝ) :
    (1-T)^2 * (1-(x-2)*T+T^2) = 1-x*T+(2*x-2)*T^2-x*T^3+T^4 := by ring

/-- A direct finite specification. Sparse Dirichlet convolution is more
efficient for computation. Each place has its own exponent coordinate. -/
abbrev Assignment (F : CuspEigen K) (n : ℕ) :=
  ↥(places F n) → Fin (n+2)

def normIndex (F : CuspEigen K) (n : ℕ) (e : Assignment F n) : ℕ :=
  ∏ v : ↥(places F n), q v.val ^ (e v).val

def contribution (F : CuspEigen K) (n : ℕ) (e : Assignment F n) : ℝ :=
  ∏ v : ↥(places F n), factor (‖eigenvalue F v.val‖^2) (e v).val

def coeff (F : CuspEigen K) (n m : ℕ) : ℝ :=
  ∑ e : Assignment F n,
    if normIndex F n e = m then contribution F n e else 0

def smoothing (K : Type u) [Field K] [NumberField K] : ℕ :=
  6 * Module.finrank ℚ K + 2

def stage (F : CuspEigen K) (n : ℕ) (t : ℝ) : ℝ :=
  contrast (smoothing K) n (coeff F n) t

/-- This predicate has no attached analytic parameters. -/
def FieldTest (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ F : CuspEigen K, Cofinal (stage F)

/-- The arithmetic target, with no free conjecture or analytic input. -/
def WX03 : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L], FieldTest L

theorem field_test_counts (L : Type u) [Field L] [NumberField L] :
    FieldTest L ↔ ∀ (F : CuspEigen L) (M : ℕ), ∃ n ≥ M, 4 ≤ n ∧
        (failures (stage F) n).card = 0 := by
  simp only [FieldTest, Cofinal, pass_iff_count]

abbrev Place (K : Type u) [Field K] [NumberField K] :=
  Sum (PrimePlace K) (NumberField.InfinitePlace K)

def omitted (F : CuspEigen K) : Place K → Prop
  | .inl v => v ∈ F.bad
  | .inr _ => True

def AllTempered (θ : CuspEigen K → Place K → ℝ) : Prop :=
  ∀ F v, θ F v ≤ 0

def omittedCount (F : CuspEigen K) : ℕ :=
  F.bad.card + Fintype.card (NumberField.InfinitePlace K)

/-- The pointwise version of the strict minimum bound in equation (1).
The grid consists precisely of the dyadics in [1/n,1/4] for n ≥ 4. -/
def PolynomialPass (F : CuspEigen K) (n : ℕ) : Prop :=
  4 ≤ n ∧ ∀ k : ℕ, OnGrid n k →
    gate n < 1 / (n : ℝ)^(4 * omittedCount F) ∧
    1 / (n : ℝ)^(4 * omittedCount F) < |stage F n (mesh n k)|

theorem PolynomialPass.pass {F : CuspEigen K} {n : ℕ}
    (h : PolynomialPass F n) : Pass (stage F) n := by
  refine ⟨h.1, ?_⟩
  intro k _ hk
  exact lt_trans (h.2 k hk).1 (h.2 k hk).2

theorem PolynomialPass.zero_count {F : CuspEigen K} {n : ℕ}
    (h : PolynomialPass F n) : (failures (stage F) n).card = 0 :=
  ((pass_iff_count (stage F) n).mp h.pass).2

end R07GL2.GoodEuler
end
