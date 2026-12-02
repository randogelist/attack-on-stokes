import Main
import RiemannHypothesis.Xi.UnconditionalLagariasEquivalence
import RiemannHypothesis.Xi.RiemannHypothesisBridge
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Arithmetic completion and its real horizontal amplitude for a primitive
Dirichlet character. The conductor factor makes the nonprincipal functional
equation symmetric. The primitive principal branch is the entire Riemann xi. -/

noncomputable section

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

/-- Normalization intended for primitive characters. -/
def completion (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := by
  classical
  exact if χ = 1 then OverflowResidueRH.entireRiemannXi s
    else (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

def point (τ a : ℝ) : ℂ := ⟨1 / 2 + a, τ⟩

def amplitude (χ : DirichletCharacter ℂ N) (τ a : ℝ) : ℝ :=
  Complex.normSq (completion χ (point τ a)) /
    Complex.normSq (completion χ (point τ 1))

theorem completion_differentiable (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (completion χ) := by
  classical
  by_cases hχ : χ = 1
  · have hbranch : completion χ = OverflowResidueRH.entireRiemannXi := by
      funext s
      simp only [completion, if_pos hχ]
    rw [hbranch]
    exact OverflowResidueRH.entireRiemannXi_differentiable
  · have hbranch : completion χ =
        fun s : ℂ => (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s := by
      funext s
      simp only [completion, if_neg hχ]
    have hpow : Differentiable ℂ (fun z : ℂ => (N : ℂ) ^ (z / 2)) :=
      (differentiable_id.div_const (2 : ℂ)).const_cpow (.inl (NeZero.ne (N : ℂ)))
    rw [hbranch]
    exact hpow.mul (DirichletCharacter.differentiable_completedLFunction hχ)

/-- The nonprincipal functional equation after conductor normalization. -/
theorem completion_one_sub_nonprincipal {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (s : ℂ) :
    completion χ (1 - s) = χ.rootNumber * completion χ⁻¹ s := by
  classical
  have hinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
  have hpow : (N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2) =
      (N : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (NeZero.ne (N : ℂ))]
    congr 1 <;> ring
  simp only [completion, if_neg hχ, if_neg hinv, hprim.completedLFunction_one_sub]
  calc
    _ = ((N : ℂ) ^ ((1 - s) / 2) * (N : ℂ) ^ (s - 1 / 2)) *
        (χ.rootNumber * DirichletCharacter.completedLFunction χ⁻¹ s) := by ring
    _ = _ := by rw [hpow]; ring

/-- Compact GRH gives nonvanishing of the selected entire function throughout
the right half-plane, including the regularized principal value at s = 1. -/
theorem completion_ne_zero_right (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : (1 / 2 : ℝ) < s.re) : completion χ s ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · simpa only [completion, if_pos hχ] using
      ((OverflowResidueRH.riemannHypothesis_iff_entireXi_lagariasPositivity_unconditional.mp
        _root_.riemannHypothesis) s hs).1
  · simp only [completion, if_neg hχ]
    refine mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (N : ℂ)))) ?_
    intro hz
    apply _root_.LFunction_ne_zero_of_half_lt_re N χ s hs (.inl hχ)
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl hs0),
      hz, zero_div]

/-- In the critical strip every primitive L-zero is a zero of the selected
entire completion. This direction uses the functional definitions alone. -/
theorem completion_eq_zero_of_LFunction_eq_zero {χ : DirichletCharacter ℂ N} {s : ℂ}
    (hprim : χ.IsPrimitive) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : completion χ s = 0 := by
  classical
  have h0 : s ≠ 0 := by rintro rfl; simpa using hs0
  have h1 : s ≠ 1 := by rintro rfl; simpa using hs1
  by_cases hχ : χ = 1
  · subst χ
    have hN : N = 1 := by
      have h := (DirichletCharacter.isPrimitive_def _).mp hprim
      rwa [DirichletCharacter.conductor_one, eq_comm] at h
    subst N
    simp only [completion, if_pos rfl]
    apply (OverflowResidueRH.entireRiemannXi_eq_zero_iff_riemannZeta_eq_zero h0 h1
      (Complex.Gammaℝ_ne_zero_of_re_pos hs0)).mpr
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  · have hGamma : DirichletCharacter.gammaFactor χ s ≠ 0 := by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]
        exact Complex.Gammaℝ_ne_zero_of_re_pos hs0
      · rw [ho.gammaFactor_def]
        apply Complex.Gammaℝ_ne_zero_of_re_pos
        simp only [Complex.add_re, Complex.one_re]
        linarith
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl h0)] at hz
    simp only [completion, if_neg hχ, (div_eq_zero_iff.mp hz).resolve_right hGamma, mul_zero]

private theorem point_right (τ : ℝ) {a : ℝ} (ha : 0 < a) : (1 / 2 : ℝ) < (point τ a).re := by
  change 1 / 2 < 1 / 2 + a
  linarith

theorem amplitude_pos (χ : DirichletCharacter ℂ N) (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < amplitude χ τ a :=
  div_pos (Complex.normSq_pos.mpr (completion_ne_zero_right χ (point_right τ ha)))
    (Complex.normSq_pos.mpr (completion_ne_zero_right χ (point_right τ zero_lt_one)))

@[simp] theorem amplitude_one (χ : DirichletCharacter ℂ N) (τ : ℝ) :
    amplitude χ τ 1 = 1 :=
  div_self (Complex.normSq_pos.mpr (completion_ne_zero_right χ (point_right τ zero_lt_one))).ne'

private theorem point_eq_add (τ a : ℝ) :
    point τ a = (⟨1 / 2, τ⟩ : ℂ) + (a : ℂ) := by
  apply Complex.ext <;> simp [point]

/-- The horizontal derivative of the normalized squared modulus is its actual
arithmetic logarithmic response times the amplitude. -/
theorem amplitude_hasDerivAt (χ : DirichletCharacter ℂ N) (τ : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (amplitude χ τ)
      (2 * (deriv (completion χ) (point τ a) / completion χ (point τ a)).re *
        amplitude χ τ a) a := by
  let f := completion χ
  let d := deriv f (point τ a)
  let z := f (point τ a)
  let D := Complex.normSq (f (point τ 1))
  have hd : HasDerivAt (fun t : ℝ => f (point τ t)) d a := by
    have shift : HasDerivAt (fun w : ℂ => (⟨1 / 2, τ⟩ : ℂ) + w) 1 (a : ℂ) :=
      (hasDerivAt_id (a : ℂ)).const_add _
    have fc := ((completion_differentiable χ)
      ((⟨1 / 2, τ⟩ : ℂ) + (a : ℂ))).hasDerivAt.comp (a : ℂ) shift
    simpa only [d, f, point_eq_add, Function.comp_apply, mul_one, one_mul] using fc.comp_ofReal
  have hre : HasDerivAt (fun t : ℝ => (f (point τ t)).re) d.re a :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hd
  have him : HasDerivAt (fun t : ℝ => (f (point τ t)).im) d.im a :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hd
  have cal : HasDerivAt (amplitude χ τ)
      ((d.re * z.re + z.re * d.re + (d.im * z.im + z.im * d.im)) / D) a :=
    ((hre.mul hre).add (him.mul him)).div_const D
  have hz : Complex.normSq z ≠ 0 :=
    (Complex.normSq_pos.mpr (completion_ne_zero_right χ (point_right τ ha))).ne'
  have hD : D ≠ 0 :=
    (Complex.normSq_pos.mpr (completion_ne_zero_right χ (point_right τ zero_lt_one))).ne'
  apply cal.congr_deriv
  change _ = 2 * (d / z).re * (Complex.normSq z / D)
  rw [Complex.div_re]
  field_simp [hz, hD] <;> ring

end AHVR.Character
