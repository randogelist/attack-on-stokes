import New.Selmer.FitTwistsExist

/-!
GIGA_GP E01 · Definitions
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

-- New/Selmer/RibetElement.lean L28–38
open Module CoeffRing ENNReal Filter Finset Fintype Function Lift Matrix NeZero NumberField
  Polynomial Matrix.Module in
/-- Keep the crystalline term unchanged. Only the first coefficient is reduced. -/
noncomputable def gpRowBudget {P} (D : Data P) ℓ := D.h₂ ^ 26 * (crudeUnit ℓ D + padicValNat ℓ
  (exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose) + 4 * D.f * loss D ℓ

-- New/Selmer/FitTwistsExist.lean L18, L25–37, L55–65
section
open Submodule Data Polynomial Multiset Finset Real

/-- The chosen family exposes all three local estimates simultaneously.
No identification with the witness of a different IsFitFamily is needed. -/
structure Data.GPFit {P} (D : Data P) (θ : PrimePadicIso → D.MFoldTwist) : Prop where
  coprime (i : PrimePadicIso) : i.1.val.Coprime (θ i).levelNorm
  proj (j : D.LiftIndex) (i : PrimePadicIso) :
    DenominatorLe i.2 _ D.e₀ (D.goodLift ((θ i).powTwist j) j).range
      (gpRowBudget D i.1 * log i.1) ∧ ∀ p : D.Pair, ∀ h : p.IsRankOne j,
      DenominatorLe i.2 _ (tupleIdem _ fun _ ↦ .X - 1)
        (ℂ ∙ (p.lValueData h.1 ((θ i).powTwist j)).trivialLift)
        (gpRowBudget D i.1 * log i.1)
  inv (i : PrimePadicIso) (j : D.LiftIndex) (p : D.Pair) (s : ℤˣ) : p.IsRamified →
    ‖i.2 (p.ratio ((θ i).powTwist j) s)⁻¹‖ ≤ exp (9 * crudeUnit i.1 D * log i.1)

end

namespace Data
open Finset Real
noncomputable section

variable {P : Parameters} {D : Data P} {θ : PrimePadicIso → D.MFoldTwist}

abbrev gpUnit (D : Data P) (p : ℕ) : ℝ := 9 * crudeUnit p D * log p
abbrev gpBeta (D : Data P) (p : ℕ) : ℝ := gpRowBudget D p * log p

lemma gpUnit_nonneg (D : Data P) (p : ℕ) : 0 ≤ D.gpUnit p := by
  exact mul_nonneg (by positivity) (log_natCast_nonneg _)

/-- A finite-place cost, in units of gpUnit. -/
def GPLocal (D : Data P) (a : ℝ) (y : PrimePadicIso → ℂ) : Prop :=
  ∀ i : PrimePadicIso, ‖i.2 (y i)‖ ≤ exp (a * D.gpUnit i.1.val)

variable {a b : ℝ} {y y' : PrimePadicIso → ℂ}

lemma GPLocal.mul (h : D.GPLocal a y) (k : D.GPLocal b y') :
    D.GPLocal (a + b) (y * y') := by
  intro i
  rw [Pi.mul_apply, map_mul, norm_mul, add_mul, exp_add]
  exact mul_le_mul (h i) (k i) (norm_nonneg _) (exp_pos _).le

lemma GPLocal.pow (h : D.GPLocal a y) (n : ℕ) : D.GPLocal (n * a) (y ^ n) := by
  intro i
  rw [Pi.pow_apply, map_pow, norm_pow, mul_assoc, exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) _

lemma GPLocal.prod {J : Type*} {s : Finset J} {c : J → ℝ}
    {f : J → PrimePadicIso → ℂ} (h : ∀ j ∈ s, D.GPLocal (c j) (f j)) :
    D.GPLocal (∑ j ∈ s, c j) (∏ j ∈ s, f j) := by
  intro i
  rw [Finset.prod_apply, map_prod, norm_prod, sum_mul, exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => h j hj i

lemma GPFit.ratio (o : D.GPFit θ) (j : D.LiftIndex) (p : D.Pair) (s : ℤˣ)
    (hp : p.IsRamified) :
    D.GPLocal 1 (fun i => (p.ratio ((θ i).powTwist j) s)⁻¹) :=
  fun i => by simpa only [one_mul, gpUnit] using o.inv i j p s hp

lemma GPFit.local_of_level (o : D.GPFit θ) (h : D.GPLocal a y) (hab : a ≤ b)
    (hy : ∀ i, y' i ≠ 0 → ∃ k : ℤ, y' i = (θ i).levelNorm ^ k * y i) :
    D.GPLocal b y' := by
  intro i
  have hh : ‖i.2 (y' i)‖ ≤ ‖i.2 (y i)‖ :=
    (not_or_of_imp (hy i)).elim (by aesop) (by
      simp_all [(o.coprime i).norm_natCast_eq_one, -Nat.cast_prod])
  exact hh.trans ((h i).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hab (D.gpUnit_nonneg _))))

end
end Data
