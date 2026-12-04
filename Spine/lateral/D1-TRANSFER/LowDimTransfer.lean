import ModifiedNSE.AllDimensions
import ModifiedNSE.PhysicalLowDimensions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace AttackOnStokes.Bridges.D1_TRANSFER
open ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal SchwartzMap ContDiff
noncomputable section

private theorem zero_finite (d : ℕ) : Euclidean.FiniteSlice (0 : Euclidean.Field d) := by
  intro i
  exact MemLp.zero

private theorem zero_moment (d m : ℕ) : Euclidean.fieldMoment m (0 : Euclidean.Field d) = 0 := by
  classical
  rw [Euclidean.fieldMoment,dif_pos (zero_finite d)]
  unfold Euclidean.spectralMoment
  suffices hh : ∀ᵐ ξ ∂(volume : Measure (Euclidean.Space d)), ∀ i, Euclidean.angularFourier (0:Euclidean.Field d) (zero_finite d) ξ i = 0 by
    rw [lintegral_congr_ae (g:=fun _ => 0) (by filter_upwards [hh] with k hk; simp [hk])]
    simp
  apply ae_all_iff.mpr
  intro i
  have hz : ((zero_finite d) i).toLp (Euclidean.vectorComponent (0:Euclidean.Field d) i) = 0 := by
    apply Lp.ext
    filter_upwards [((zero_finite d) i).coeFn_toLp,Lp.coeFn_zero ℂ 2 (volume : Measure (Euclidean.Space d))] with k h h'
    rw [h,h']; rfl
  unfold Euclidean.angularFourier; rw [hz,map_zero]
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure (Euclidean.Space d)) (inv_ne_zero (show 2*Real.pi ≠ 0 by positivity))).ae (Lp.coeFn_zero ℂ 2 volume)

private theorem zero_regular {d : ℕ} (a : Euclidean.Datum d) (ha : (a.value : Euclidean.Field d) = 0) (ν : ℝ) :
    Euclidean.Regular ν a := by
  refine ⟨fun _ _ => 0,fun _ _ => 0,ENNReal.zero_lt_top,contDiffOn_const,contDiffOn_const,ha.symm,?_,?_,?_,?_,?_⟩
  · intro t _ x; simp [Euclidean.divergence,Euclidean.spatialDerivative]
  · intro t _ x
    have H (i : Fin d) : Euclidean.spatialDerivative (fun _ : Euclidean.Space d => 0) i = 0 := by
      funext y; simp [Euclidean.spatialDerivative]
    simp [Euclidean.gradient,Euclidean.laplacian,H]
    rfl
  · intro t _; exact zero_finite d
  · intro m H _ _; exact ⟨0,ENNReal.zero_lt_top,fun _ _ => (zero_moment d m).le⟩
  · exact ⟨0,by simp⟩

private theorem one_datum_zero (a : Euclidean.Datum 1) : (a.value : Euclidean.Field 1) = 0 := by
  have hd x : fderiv ℝ a.value x = 0 := by
    have hz := a.divergence_free x
    rw [Euclidean.divergence,Fin.sum_univ_one,Euclidean.spatialDerivative] at hz
    have hb : fderiv ℝ a.value x (Euclidean.basis 0) = 0 := by
      apply PiLp.ext
      intro i
      have hi : i = (0:Fin 1) := Subsingleton.elim _ _
      subst i; exact hz
    ext z : 1
    have he : z = z 0 • Euclidean.basis (0 : Fin 1) := by
      apply PiLp.ext
      intro i; have hi : i = (0 : Fin 1) := Subsingleton.elim _ _; subst i
      simp [Euclidean.basis]
    conv_lhs => rw [he,map_smul,hb,smul_zero]
    rfl
  have hc : (a.value : Euclidean.Field 1) = fun _ => a.value 0 := funext (fun x =>
    is_const_of_fderiv_eq_zero a.value.differentiable hd x 0)
  have hi := a.value.tendsto_cocompact
  rw [hc] at hi
  have hz : a.value 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hi
  rw [hc,hz]; rfl

/-- In dimensions zero and one the two native physical propositions hold
separately. No existence of a Friedrichs family or transfer axiom is required. -/
theorem physical_le_one (d : ℕ) (hd : d ≤ 1) (ν : ℝ) :
    AllDimensions.NSE_A d ν ∧ AllDimensions.NSE_B d ν := by
  constructor
  · intro a
    apply zero_regular
    interval_cases d
    · funext x; exact PiLp.ext (fun i : Fin 0 => Fin.elim0 i)
    · exact one_datum_zero a
  · intro a
    change a.val ∈ {v | Periodic.Regular ν v}
    rw [regular_eq_smoothData_of_le_one d hd ν]
    exact a.property

theorem transfer_le_one (d : ℕ) (hd : d ≤ 1) (ν : ℝ) :
    AllDimensions.NSE_A d ν ↔ AllDimensions.NSE_B d ν :=
  iff_of_true (physical_le_one d hd ν).1 (physical_le_one d hd ν).2

#print axioms transfer_le_one
end
end AttackOnStokes.Bridges.D1_TRANSFER
