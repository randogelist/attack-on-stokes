import Spine.Bridges.CriticalPhaseAction
import Spine.Bridges.CriticalSmoothingTrace
import Spine.Bridges.NestedFourierOrbits

namespace AttackOnStokes.Bridges.CriticalHighMoments
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalSmoothingTrace CriticalMetric
open scoped ENNReal Interval Topology ContDiff InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)
    {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)

/-- Read the native high graph coordinate, with the original time and physical frequency measures. -/
def read : GraphData.Data M T →L[ℝ] Lp (Field M) 2 (volume.restrict (Icc 0 T)) :=
  let hi := (ContinuousLinearMap.fst ℝ (F M T) (F M T)).comp
    (ContinuousLinearMap.snd ℝ (H M) (F M T × F M T))
  let coord := hi.comp (StokesGraph.trajectories (J M) T).subtypeL
  ((solenoidal M).subtypeL.compLpL 2 (volume.restrict (Icc 0 T))).comp
    (coord.comp (GraphData.solve M b hT hν))

theorem read_ae (x : GraphData.Data M T) :
    ⇑(read M b hT hν x) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => ((GraphData.solve M b hT hν x).val.2.1 t).val :=
  (solenoidal M).subtypeL.coeFn_compLp _

/-- Coordinatewise regularity of the translated graph gives a radial high-channel moment
on almost every time slice, and a corresponding moment of the physical restart modes.
The covariance hypothesis concerns only the linear Stokes solver. -/
theorem radial {W : Radius M} (D : Fin d → Direction W)
    (radius : ∀ ξ, W.ρ ξ = Real.sqrt (∑ i, (D i).q ξ ^ 2))
    (x : GraphData.Data M T) (j : ℕ)
    (smooth : ∀ i, ContDiffAt ℝ j (fun h => CriticalPhaseAction.data M (D i).q
      (D i).meas (D i).odd h T x) 0)
    (cov : ∀ i h, (GraphData.solve M b hT hν (CriticalPhaseAction.data M (D i).q
      (D i).meas (D i).odd h T x)).val.2.1 =
      CriticalPhaseAction.time M (D i).q (D i).meas (D i).odd h T
        (GraphData.solve M b hT hν x).val.2.1) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), MemLp (fun ξ => W.ρ ξ ^ j • modes
      (StokesEvaluation.trace (scale M) hT (GraphData.solve M b hT hν x) t) ξ) 2 M.μ := by
  let k := fun i ξ => ((D i).q ξ : ℂ) * Complex.I
  let v := fun t => ((GraphData.solve M b hT hν x).val.2.1 t).val
  have hk (i : Fin d) : Measurable (k i) := (Complex.measurable_ofReal.comp (D i).meas).mul_const _
  have each (i : Fin d) : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemLp (fun ξ => (k i ξ)^j • v t ξ) 2 M.μ := by
    let A := fun h => CriticalPhaseAction.data M (D i).q (D i).meas (D i).odd h T x
    apply NestedFourierOrbits.frequencyMoments (fun h => read M b hT hν (A h)) (k i) _ j
    · intro h
      have actual := read_ae M b hT hν (A h)
      have cov' : (GraphData.solve M b hT hν (A h)).val.2.1 =
          CriticalPhaseAction.time M (D i).q (D i).meas (D i).odd h T
            (GraphData.solve M b hT hν x).val.2.1 := cov i h
      rw [cov'] at actual
      filter_upwards [actual,CriticalPhaseAction.time_ae M (D i).q (D i).meas (D i).odd h T
        (GraphData.solve M b hT hν x).val.2.1] with t hs ht
      rw [hs,ht]
      exact GraphPhaseRegularity.translate_ae M (D i).q (D i).meas (D i).odd _ h
    · exact (read M b hT hν).contDiff.contDiffAt.comp 0 (smooth i)
  filter_upwards [ae_all_iff.mpr each,modes_ae hT (GraphData.solve M b hT hν x)] with t ht he
  have hm := GraphFourierOrbits.radialFrequencyMoment k (fun ξ => v t ξ) j hk (Lp.memLp (v t)) ht
  have weight (ξ : Ω) : Real.sqrt (∑ i, ‖k i ξ‖^2) = W.ρ ξ := by
    rw [radius]; simp [k,Real.norm_eq_abs]
  simp_rw [weight] at hm
  exact hm.ae_eq (he.symm.mono fun ξ H => congrArg (fun z : Velocity d => W.ρ ξ ^ j • z) H)

theorem euclidean_radius (ξ : Euclidean d) :
    (physical (euclidean d) true).ρ ξ =
      Real.sqrt (∑ i, (euclideanDirection i).q ξ ^ 2) := by
  change Real.sqrt ((1+4*Real.pi^2*‖ξ‖^2)-1) = Real.sqrt (∑ i, (2*Real.pi*ξ i)^2)
  congr 1
  simp_rw [mul_pow (2*Real.pi)]
  rw [← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
  ring

theorem periodic_radius (homogeneous : Bool) (ξ : Lattice d) :
    (physical (periodic d homogeneous) (!homogeneous)).ρ ξ =
      Real.sqrt (∑ i, (periodicDirection homogeneous i).q ξ ^ 2) := by
  change Real.sqrt (((if homogeneous then 0 else 1)+latticeEigen ξ) -
    (if !homogeneous then 1 else 0)) = Real.sqrt (∑ i, (2*Real.pi*(ξ.val i : ℝ))^2)
  congr 1
  simp_rw [mul_pow (2*Real.pi)]
  rw [← Finset.mul_sum]
  cases homogeneous <;> simp [latticeEigen] <;> ring_nf <;> simp

#print axioms radial
end
end AttackOnStokes.Bridges.CriticalHighMoments
