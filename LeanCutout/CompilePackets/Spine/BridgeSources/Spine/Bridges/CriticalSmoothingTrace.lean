import Spine.Bridges.CriticalMetric
import Spine.Bridges.StokesEvaluation

namespace AttackOnStokes.Bridges.CriticalSmoothingTrace
open MeasureTheory Set FourierTrace StokesSpectrum CriticalMetric
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}

/-- A physical frequency moment of the unitary trace coordinates. The moment
uses the actual radius (Euclidean wavenumber or mean-zero lattice radius). -/
def moment (W : Radius M) (j : ℕ) (u : H M) :=
  MemLp (fun ξ => (W.ρ ξ)^j • u.1 ξ) 2 M.μ

/-- The embedding from the high graph coordinate to the trace gains one
full spatial derivative. This also covers the inhomogeneous low frequencies. -/
theorem gain (W : Radius M) (j : ℕ) (u : H M) (h : moment W j u) :
    moment W (j+1) (J M u) := by
  let g := fun ξ => W.ρ ξ * (Real.sqrt (M.m ξ))⁻¹
  have gm : MemLp g ∞ M.μ := memLp_top_of_bound
    ((W.meas.mul M.meas.sqrt.inv).aestronglyMeasurable) 1 (.of_forall fun ξ => by
      have hp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (M.one_le ξ))
      rw [Real.norm_of_nonneg (mul_nonneg (W.nonneg _) (inv_nonneg.mpr hp.le))]
      exact (mul_le_mul_of_nonneg_right (W.bound ξ) (inv_nonneg.mpr hp.le)).trans
        (le_of_eq (mul_inv_cancel₀ hp.ne')))
  have hh : MemLp (fun ξ => g ξ • ((W.ρ ξ)^j • u.1 ξ)) 2 M.μ := MemLp.smul h gm
  apply hh.ae_eq
  filter_upwards [multiplier_ae M (lower M) u] with ξ he
  change _ = (W.ρ ξ)^(j+1) • ((J M u).1 ξ)
  rw [he,smul_smul,smul_smul]
  dsimp only [g,lower]
  rw [pow_succ]
  congr 1
  ring

/-- At almost every actual time of an arbitrary graph trajectory, spatial
moments of its high coordinate imply the next moment of its continuous
trace. The same exceptional set serves all integer orders. -/
theorem trace_gain (W : Radius M) {T : ℝ} (hT : 0 < T)
    (x : StokesEvaluation.X (scale M) T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ j, moment W j (x.1.2.1 t) →
      moment W (j+1) (StokesEvaluation.trace (scale M) hT x t) := by
  filter_upwards [StokesEvaluation.trace_ae (scale M) hT x] with t he j hj
  rw [he]; exact gain W j (x.1.2.1 t) hj

/-- Every open subinterval of a nonlinear graph solution's window contains
a time at which its actual velocity trace has a finite full first moment.
No differentiability of the graph hit or its data is used. -/
theorem one_order_slice (W : Radius M) {T a b : ℝ} (hT : 0 < T)
    (x : StokesEvaluation.X (scale M) T) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∃ t ∈ Ioo a b, moment W 1 (StokesEvaluation.trace (scale M) hT x t) := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
  · rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  · have sub : Ioo a b ⊆ Icc 0 T := fun _ h => ⟨ha.trans h.1.le, h.2.le.trans hb⟩
    filter_upwards [(ae_mono (Measure.restrict_mono sub le_rfl)) (trace_gain W hT x)] with t ht
    apply ht 0
    simpa [moment] using (Lp.memLp (x.1.2.1 t).1)

#print axioms trace_gain
#print axioms one_order_slice

end
end AttackOnStokes.Bridges.CriticalSmoothingTrace
