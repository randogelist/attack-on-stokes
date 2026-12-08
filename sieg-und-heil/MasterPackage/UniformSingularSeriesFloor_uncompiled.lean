import MasterPackage.AffineSingularSeriesConvergenceV34_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.UniformSingularSeriesFloor

open ChallengerDefinitions AffineSingularSeriesPositivityV33
open AffineSingularSeriesConvergenceV34

/-!
SOURCE ONLY — UNCOMPILED.
For each fixed maximum number K of affine forms, every eligible system
has singular series at least a common strictly positive Euler product.
The floor is independent of coefficients, discriminants and the
exceptional-prime cutoff. This uses actual product convergence (V34),
not the default value of Lean's totalized infinite product.
-/

def defectConstant (K : ℕ) : ℝ :=
  (K : ℝ)^2 * (2 : ℝ)^K

def floorFactor (K p : ℕ) : ℝ :=
  max (1 / ((p : ℝ)+1)) (1 - defectConstant K / (p : ℝ)^2)

def singularFloor (K : ℕ) : ℝ := ∏' p : ℕ, floorFactor K p

theorem defectConstant_nonneg (K : ℕ) : 0 ≤ defectConstant K := by
  unfold defectConstant
  positivity

theorem defectConstant_mono {j K : ℕ} (h : j ≤ K) :
    defectConstant j ≤ defectConstant K := by
  unfold defectConstant
  have hr : (j : ℝ) ≤ K := by exact_mod_cast h
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) hr 2)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
    (by positivity) (by positivity)

theorem floorFactor_pos (K p : ℕ) : 0 < floorFactor K p := by
  unfold floorFactor
  exact lt_of_lt_of_le (by positivity : 0 < 1 / ((p : ℝ)+1)) (le_max_left _ _)

theorem floorFactor_le_one (K p : ℕ) : floorFactor K p ≤ 1 := by
  unfold floorFactor
  apply max_le
  · apply (div_le_iff₀ (by positivity : 0 < (p : ℝ)+1)).mpr
    have hp : 0 ≤ (p : ℝ) := by positivity
    linarith
  · have h : 0 ≤ defectConstant K / (p : ℝ)^2 :=
      div_nonneg (defectConstant_nonneg K) (sq_nonneg _)
    linarith

theorem floorFactor_lower_defect (K p : ℕ) :
    1 - floorFactor K p ≤ defectConstant K / (p : ℝ)^2 := by
  have h : 1 - defectConstant K / (p : ℝ)^2 ≤ floorFactor K p :=
    le_max_right _ _
  linarith

/-- Admissibility gives a universal local lower bound, even at exceptional
primes, independently of the size of the coefficients. -/
theorem reciprocal_le_singularFactor
    (S : FiniteAffineSystem) (ha : S.Admissible) (p : ℕ) :
    1 / ((p : ℝ)+1) ≤ S.singularFactor p := by
  classical
  unfold FiniteAffineSystem.singularFactor
  by_cases hp : p.Prime
  · rw [if_pos hp]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have hr : (S.localRootCount p : ℝ)+1 ≤ (p : ℝ) := by
      exact_mod_cast (show S.localRootCount p + 1 ≤ p from
        localRootCount_lt_prime S ha p hp)
    let b : ℝ := 1 - 1/(p : ℝ)
    have hb : 0 < b := by
      dsimp [b]
      have h := (div_lt_iff₀ hp0).mpr (show (1 : ℝ) < p by linarith)
      linarith
    have hb1 : b ≤ 1 := by
      dsimp [b]
      have h : 0 ≤ 1/(p : ℝ) := by positivity
      linarith
    have hden : 0 < b^S.forms.card := pow_pos hb _
    have hden1 : b^S.forms.card ≤ 1 := by
      simpa using pow_le_pow_left₀ hb.le hb1 S.forms.card
    have hnum : 1/(p : ℝ) ≤ 1 - (S.localRootCount p : ℝ)/(p : ℝ) := by
      have he : (1 : ℝ) - 1/(p : ℝ) = ((p : ℝ)-1)/(p : ℝ) := by
        field_simp [hp0.ne'] <;> ring
      have hdiv := div_le_div_of_nonneg_right
        (show (S.localRootCount p : ℝ) ≤ p-1 by linarith) hp0.le
      rw [← he] at hdiv
      linarith
    have hsmall : 1/((p : ℝ)+1) ≤ 1/(p : ℝ) := by
      apply (div_le_div_iff₀ (by positivity) hp0).mpr
      linarith
    apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ (1/((p : ℝ)+1))*1 :=
        mul_le_mul_of_nonneg_left hden1 (by positivity)
      _ = 1/((p : ℝ)+1) := by ring
      _ ≤ 1/(p : ℝ) := hsmall
      _ ≤ _ := hnum
  · rw [if_neg hp]
    apply (div_le_iff₀ (by positivity : 0 < (p : ℝ)+1)).mpr
    have hh : 0 ≤ (p : ℝ) := by positivity
    linarith

theorem floorFactor_le_singularFactor
    (K : ℕ) (S : FiniteAffineSystem) (ha : S.Admissible)
    (hK : S.forms.card ≤ K) (p : ℕ) :
    floorFactor K p ≤ S.singularFactor p := by
  unfold floorFactor
  apply max_le
  · exact reciprocal_le_singularFactor S ha p
  · have hd := singularFactor_lower_defect_bound S ha p
    have hc := div_le_div_of_nonneg_right (defectConstant_mono hK)
      (sq_nonneg (p : ℝ))
    unfold defectConstant at hc
    linarith

theorem floorFactor_multipliable (K : ℕ) :
    Multipliable (floorFactor K) := by
  have hmajor : Summable (fun p : ℕ => defectConstant K/(p : ℝ)^2) := by
    have h : Summable (fun p : ℕ => ((p : ℝ)^2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [div_eq_mul_inv] using h.mul_left (defectConstant K)
  have hsum : Summable (fun p : ℕ => 1-floorFactor K p) :=
    hmajor.of_nonneg_of_le (fun p => sub_nonneg.mpr (floorFactor_le_one K p))
      (floorFactor_lower_defect K)
  have hd : Summable (fun p : ℕ => floorFactor K p-1) := by
    simpa only [neg_sub] using hsum.neg
  have hl : Summable (fun p : ℕ => Real.log (floorFactor K p)) := by
    convert Real.summable_log_one_add_of_summable hd using 1
    funext p
    congr 1
    ring
  exact Real.multipliable_of_summable_log (floorFactor_pos K) hl

theorem SINGULAR_FLOOR_POS (K : ℕ) : 0 < singularFloor K :=
  tprod_pos_of_summable_lower_defect (floorFactor K) (floorFactor_pos K)
    (defectConstant K) (defectConstant_nonneg K) (floorFactor_lower_defect K)
    (floorFactor_multipliable K)

/-- Coefficient-independent positive lower bound at bounded order. -/
theorem UNIFORM_SINGULAR_SERIES_FLOOR
    (K : ℕ) (S : FiniteAffineSystem) (he : S.Eligible)
    (hK : S.forms.card ≤ K) :
    singularFloor K ≤ S.singularSeries := by
  unfold singularFloor FiniteAffineSystem.singularSeries
  apply le_of_tendsto_of_tendsto' (floorFactor_multipliable K).hasProd
    (ELIGIBLE_SINGULAR_SERIES_CONVERGES S he).hasProd
  intro t
  apply Finset.prod_le_prod
  · intro p _
    exact (floorFactor_pos K p).le
  · intro p _
    exact floorFactor_le_singularFactor K S he.2.2 hK p

#print axioms floorFactor_multipliable
#print axioms SINGULAR_FLOOR_POS
#print axioms UNIFORM_SINGULAR_SERIES_FLOOR

end MasterPackage.UniformSingularSeriesFloor
