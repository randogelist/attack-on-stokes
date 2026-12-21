import FRONTIER_PRIME.Euler.TracePeriodic

/-! Compactness gives a single smaller scale dominating the whole unit box.
This removes the class integrability condition from the frame construction. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField MeasureTheory NumberField.Units.dirichletUnitTheorem
set_option autoImplicit false
noncomputable section

private theorem minkowski_le {r c : ℕ} (u v z : LogSpace r c) (hu : u ≤ v) :
    minkowskiSquare (u+z) ≤ minkowskiSquare (v+z) := by
  unfold minkowskiSquare
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num : (0 : ℝ) ≤ 2))
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add (hu.1 i) le_rfl) (by norm_num : (0 : ℝ) ≤ 2))
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add (hu.2 i) le_rfl) (by norm_num : (0 : ℝ) ≤ 2))

variable (K : Type) [Field K] [NumberField K]

theorem chart_lower_bound (t : ℝ) :
    ∃ t₀ : ℝ, ∀ y ∈ closure (unitBox K), archChart K (t₀,0) ≤ archChart K (t,y) := by
  have hc : IsCompact (closure (unitBox K)) :=
    (ZSpan.fundamentalDomain_isBounded _).isCompact_closure
  have hf : Continuous (fun y : logSpace K => archChart K (t,y)) :=
    (archChart K).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hc.image hf).isBounded
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (show 0 < Module.finrank ℚ K from Module.finrank_pos).ne'
  refine ⟨-R * (Module.finrank ℚ K : ℝ), ?_⟩
  intro y hy
  have h := hR (Set.mem_image_of_mem (fun z => archChart K (t,z)) hy)
  rw [Metric.mem_closedBall, dist_zero_right] at h
  rw [archChart_real, mul_div_cancel_right₀ _ hd]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hh := (norm_le_pi_norm (archChart K (t,y)).1 i).trans ((norm_fst_le _).trans h)
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hh : |(archChart K (t,y)).1 i| ≤ R)).1
  · have hh := (norm_le_pi_norm (archChart K (t,y)).2 i).trans ((norm_snd_le _).trans h)
    exact (abs_le.mp (by simpa only [Real.norm_eq_abs] using hh : |(archChart K (t,y)).2 i| ≤ R)).1

theorem lengths_integrable (δ : ℝ) (A : ClassGroup (𝓞 K) → logSpace K → LatticeFrame (Coord K))
    (hv : frameLengths K δ A) (t : ℝ) (C : ClassGroup (𝓞 K)) :
    Integrable (fun y => latticeTheta (scaleFrame (A C y) t)) (unitHaar K) := by
  letI : Nonempty (Coord K) := Fintype.card_pos_iff.mp
    ((card_coord K).symm ▸ (Module.finrank_pos : 0 < Module.finrank ℚ K))
  let f (n : NZ (Coord K)) (y : logSpace K) := frameTerm (A C y) t n
  have hc (n : NZ (Coord K)) : Continuous (f n) := by
    unfold f frameTerm
    simp_rw [← hv]
    unfold minkowskiSquare
    fun_prop
  obtain ⟨t₀,h₀⟩ := chart_lower_bound K t
  have hs : ContinuousOn (fun y => ∑' n, f n y) (closure (unitBox K)) := by
    refine continuousOn_tsum (f := f) (fun n => (hc n).continuousOn)
      (frameTerm_spec (A C 0) t₀).1 ?_
    intro n y hy
    unfold f frameTerm
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, ← hv, ← hv]
    exact mul_le_mul_of_nonpos_left (minkowski_le _ _ _ (h₀ y hy)) (neg_nonpos.mpr Real.pi_pos.le)
  have he (y : logSpace K) : latticeTheta (scaleFrame (A C y) t) = (∑' n, f n y) + 1 :=
    (sub_eq_iff_eq_add.mp (frameTerm_spec (A C y) t).2.symm)
  have hh : ContinuousOn (fun y => latticeTheta (scaleFrame (A C y) t)) (closure (unitBox K)) := by
    simp_rw [he]
    exact hs.add continuousOn_const
  have hb : IsCompact (closure (unitBox K)) :=
    (ZSpan.fundamentalDomain_isBounded _).isCompact_closure
  obtain ⟨c,heq⟩ := unitHaar_restrict K
  rw [heq]
  exact ((hh.integrableOn_compact hb).mono_set subset_closure).smul_measure_nnreal

end
end FrontierPrime.Expanded.IdealOrbit
