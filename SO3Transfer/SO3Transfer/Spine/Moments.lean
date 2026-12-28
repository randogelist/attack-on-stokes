import SO3Transfer.Spine.Words

/-! Haar moments on the real group. The measure can have any Haar normalization. -/
namespace SO3Transfer
set_option autoImplicit false
noncomputable section
open MeasureTheory

local instance rotMeasurable : MeasurableSpace Rot := borel Rot
local instance rotBorel : BorelSpace Rot := ⟨rfl⟩

private abbrev μrot : Measure Rot := Measure.haar

private theorem rot_integrable (F : C(Rot, ℂ)) : Integrable F μrot :=
  F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private def haarLinear : C(Rot, ℂ) →ₗ[ℂ] ℂ where
  toFun F := ∫ x, F x ∂μrot
  map_add' F G := integral_add (rot_integrable F) (rot_integrable G)
  map_smul' c F := integral_const_mul c (fun x => F x)

def haarAverage : C(Rot, ℂ) →L[ℂ] ℂ :=
  haarLinear.mkContinuous (μrot.real Set.univ) (by
    intro F
    change ‖∫ x, F x ∂μrot‖ ≤ _
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (fun x => F.norm_coe_le_norm x)))

theorem haarAverage_apply (F : C(Rot, ℂ)) :
    haarAverage F = ∫ x, F x ∂μrot := rfl

def shift (g : Rot) (F : C(Rot, ℂ)) : C(Rot, ℂ) :=
  ⟨fun x => F (g * x), F.continuous.comp (continuous_const.mul continuous_id)⟩

theorem shift_apply (g : Rot) (F : C(Rot, ℂ)) (x : Rot) :
    shift g F x = F (g * x) := rfl

theorem haarAverage_shift (g : Rot) (F : C(Rot, ℂ)) :
    haarAverage (shift g F) = haarAverage F :=
  integral_mul_left_eq_self (μ := μrot) (fun x => F x) g

private theorem energy_ne_zero (F : C(Rot, ℂ)) (x : Rot) (hx : F x ≠ 0) :
    haarAverage (F * star F) ≠ 0 := by
  have hc : Continuous (fun y => ‖F y‖ ^ 2) := F.continuous.norm.pow 2
  have hp : 0 < ∫ y, ‖F y‖ ^ 2 ∂μrot :=
    integral_pos_of_integrable_nonneg_nonzero (x := x) hc
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun y => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have he (y : Rot) : (F * star F) y = ((‖F y‖ ^ 2 : ℝ) : ℂ) := by
    change F y * star (F y) = _
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [haarAverage_apply]
  simp_rw [he]
  rw [integral_complex_ofReal]
  exact_mod_cast hp.ne'

def moment (F : C(Rot, ℂ)) {d : ℕ} (a : Word d) : ℂ :=
  haarAverage (F * wordMap a)

/-- No density or nonvanishing hypothesis on the moments is required. -/
theorem detecting_word (F : C(Rot, ℂ)) (x : Rot) (hx : F x ≠ 0) :
    ∃ d : ℕ, ∃ a : Word d, moment F a ≠ 0 := by
  classical
  by_contra! h
  let Z := {P : C(Rot, ℂ) | haarAverage (F * P) = 0}
  have hz : IsClosed Z := by
    have hcont : Continuous (fun P : C(Rot, ℂ) => haarAverage (F * P)) :=
      haarAverage.continuous.comp (continuous_const.mul continuous_id)
    exact isClosed_eq hcont (continuous_const (y := (0 : ℂ)))
  have hsub : (wordSpan : Set C(Rot, ℂ)) ⊆ Z := by
    intro P hP
    change P ∈ Submodule.span ℂ words at hP
    change haarAverage (F * P) = 0
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨d, a, rfl⟩ := hP
      exact h d a
    | zero => rw [mul_zero, map_zero]
    | add P Q _ _ hP hQ => rw [mul_add, map_add, hP, hQ, add_zero]
    | smul c P _ hP => rw [mul_smul_comm, map_smul, hP, smul_zero]
  have hall := closure_minimal hsub hz
  rw [wordSpan_dense] at hall
  exact energy_ne_zero F x hx (hall (Set.mem_univ (star F)))

/-- Pull left translation off the function and onto the polynomial test. -/
theorem shifted_moment (u : RationalRotation) {d : ℕ} (a : Word d) :
    ∃ c : Word d → ℚ, ∀ F : C(Rot, ℂ),
      moment (shift u.g⁻¹ F) a = ∑ b, (c b : ℂ) * moment F b := by
  obtain ⟨c, hc⟩ := translate_monomial u.q a
  refine ⟨c, ?_⟩
  intro F
  have he : shift u.g (shift u.g⁻¹ F * wordMap a) =
      ∑ b : Word d, (c b : ℂ) • (F * wordMap b) := by
    apply ContinuousMap.ext
    intro x
    simp only [shift_apply, ContinuousMap.mul_apply, inv_mul_cancel_left,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, wordMap_apply]
    rw [u.translate x, hc (coords x), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  unfold moment
  rw [← haarAverage_shift u.g (shift u.g⁻¹ F * wordMap a), he, map_sum]
  simp only [map_smul, smul_eq_mul]

end
end SO3Transfer
