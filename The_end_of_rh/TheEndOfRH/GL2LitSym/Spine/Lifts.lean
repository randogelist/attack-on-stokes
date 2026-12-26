import TheEndOfRH.GL2LitSym.Spine.GoodEuler

/-!
The all-place lift conjecture and the classical local implications have
separate interfaces. The input GL₂ systems are the native Hecke classes.
The output type for isobaric representations and the local Langlands
parameter types still require a mathematical realization.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler Filter
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]

/-- Passing from a vector to its Hecke class does not choose an omission set. -/
def systemOf (F : CuspEigen K) : CuspTwo K := ⟨heckeClass F, F, rfl⟩

/-- Rank-indexed parameter data. The local parameter at a finite ramified
place includes the monodromy. At infinity it is a Weil parameter. -/
structure Parameters (K : Type u) [Field K] [NumberField K] where
  Param : Place K → ℕ → Type u
  Isobaric : ℕ → Type u
  source : CuspTwo K → (v : Place K) → Param v 2
  symPower : (v : Place K) → (n : ℕ) → Param v 2 → Param v (n+1)
  component : (d : ℕ) → Isobaric d → (v : Place K) → Param v d
  unitarySum : (d : ℕ) → Isobaric d → Prop
  exponents : (v : Place K) → (d : ℕ) → Param v d → Set ℝ
  theta : CuspTwo K → Place K → ℝ

/-- Every place is matched by the same global isobaric lift. -/
def MatchAt (D : Parameters K) (π : CuspTwo K) (n : ℕ)
    (liftRep : D.Isobaric (n+1)) (v : Place K) : Prop :=
  D.component (n+1) liftRep v = D.symPower v n (D.source π v)

def HasLift (D : Parameters K) (π : CuspTwo K) (n : ℕ) : Prop :=
  ∃ liftRep : D.Isobaric (n+1), ∀ v, MatchAt D π n liftRep v

def CofinalLifts (D : Parameters K) : Prop :=
  ∀ (π : CuspTwo K) (M : ℕ), ∃ n ≥ M, 0 < n ∧ HasLift D π n

structure FamilyData where
  dataAt : ∀ (L : Type u) [Field L] [NumberField L], Parameters L

/-- All-place symmetric-power functoriality, Raghuram and Shahidi §2.
There is no bound, grid estimate or lift cuspidality condition in this CX. -/
def CX_LIT_SYM (D : FamilyData.{u}) : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] (π : CuspTwo L) (n : ℕ),
    0 < n → HasLift (D.dataAt L) π n

theorem CX_LIT_SYM.cofinal {D : FamilyData.{u}} (cx : CX_LIT_SYM D)
    (L : Type u) [Field L] [NumberField L] : CofinalLifts (D.dataAt L) := by
  intro π M
  exact ⟨M+1, Nat.le_succ M, Nat.succ_pos M, cx L π (M+1) (Nat.succ_pos M)⟩

/-- Signed exponents of the n-th symmetric power of a complementary pair. -/
def weights (n : ℕ) (x : ℝ) : Set ℝ :=
  Set.range fun j : Fin (n+1) => ((n : ℝ) - 2 * (j.val : ℝ)) * x

theorem extreme_weight (n : ℕ) (x : ℝ) : (n : ℝ) * x ∈ weights n x := by
  refine ⟨⟨0, Nat.succ_pos n⟩, ?_⟩
  simp

/-- Classical local inputs. Unitarity of the summands uses only almost
everywhere matching (Ramakrishnan, Lemma 3.1.1). Bounding the exponent
at a specified v will separately use equality at that actual place. -/
structure LocalLaws (D : Parameters K) : Prop where
  nonneg : ∀ π v, 0 ≤ D.theta π v
  complementary : ∀ π v n, 0 < D.theta π v → 0 < n →
    D.exponents v (n+1) (D.symPower v n (D.source π v)) = weights n (D.theta π v)
  summands : ∀ π n (liftRep : D.Isobaric (n+1)), 0 < n →
    (∀ᶠ w in (Filter.cofinite : Filter (PrimePlace K)), MatchAt D π n liftRep (.inl w)) →
    D.unitarySum (n+1) liftRep
  unitary_bound : ∀ d (liftRep : D.Isobaric d), D.unitarySum d liftRep →
    ∀ v x, x ∈ D.exponents v d (D.component d liftRep v) → |x| < 1 / 2

variable {D : Parameters K}

/-- One degree, one place. This inequality only requires the one given lift. -/
theorem degree_bound (laws : LocalLaws D) {π : CuspTwo K} {n : ℕ}
    (hn : 0 < n) (hlift : HasLift D π n) (v : Place K) :
    (n : ℝ) * D.theta π v < 1 / 2 := by
  rcases (laws.nonneg π v).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    norm_num
  obtain ⟨liftRep, hall⟩ := hlift
  have hu := laws.summands π n liftRep hn (Eventually.of_forall fun w => hall (.inl w))
  have hm : (n : ℝ) * D.theta π v ∈ D.exponents v (n+1) (D.component (n+1) liftRep v) := by
    have he := hall v
    unfold MatchAt at he
    rw [he, laws.complementary π v n hp hn]
    exact extreme_weight n _
  exact (le_abs_self _).trans_lt (laws.unitary_bound (n+1) liftRep hu v _ hm)

/-- The cutoff may depend on the class and the place. -/
theorem theta_zero (laws : LocalLaws D) (lifts : CofinalLifts D)
    (π : CuspTwo K) (v : Place K) : D.theta π v = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (laws.nonneg π v)
  intro hp
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 / 2 : ℝ) / D.theta π v)
  obtain ⟨n, hMn, hn, hlift⟩ := lifts π M
  have hb : (1 / 2 : ℝ) < (n : ℝ) * D.theta π v :=
    (div_lt_iff₀ hp).mp (hM.trans_le (by exact_mod_cast hMn))
  exact (degree_bound laws hn hlift v).not_ge hb.le

def thetaOn (D : Parameters K) (F : CuspEigen K) : Place K → ℝ :=
  D.theta (systemOf F)

theorem all_tempered (laws : LocalLaws D) (lifts : CofinalLifts D) :
    AllTempered (thetaOn D) :=
  fun F v => (theta_zero laws lifts (systemOf F) v).le

/-- Standard spherical normalization at the native good places. -/
def SatakeComparison (D : Parameters K) : Prop :=
  ∀ (F : CuspEigen K) (v : PrimePlace K), v ∉ F.bad →
    ∃ α β : ℂ, eigenvalue F v = α + β ∧
      ‖α‖ ≤ (q v : ℝ)^(thetaOn D F (.inl v)) ∧
      ‖β‖ ≤ (q v : ℝ)^(thetaOn D F (.inl v))

theorem hecke_bound (laws : LocalLaws D) (lifts : CofinalLifts D)
    (hs : SatakeComparison D) (F : CuspEigen K) (v : PrimePlace K)
    (hv : v ∉ F.bad) : ‖eigenvalue F v‖ ≤ 2 := by
  obtain ⟨α, β, he, ha, hb⟩ := hs F v hv
  have hz : thetaOn D F (.inl v) = 0 := theta_zero laws lifts (systemOf F) _
  rw [hz, Real.rpow_zero] at ha hb
  rw [he]
  exact (norm_add_le α β).trans ((add_le_add ha hb).trans (by norm_num))

end R07GL2.LitSym
end
