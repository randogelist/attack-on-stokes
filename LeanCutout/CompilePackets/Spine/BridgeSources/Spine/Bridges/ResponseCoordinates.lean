import Spine.Bridges.GraphData
import Spine.Bridges.M4_2

namespace AttackOnStokes.Bridges.ResponseCoordinates
open MeasureTheory FourierTrace StokesSpectrum GraphData
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false

private def scalarEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (ha : a≠0) : E ≃L[ℝ] E where
  toFun x := a • x
  invFun x := a⁻¹ • x
  left_inv x := inv_smul_smul₀ ha x
  right_inv x := smul_inv_smul₀ ha x
  map_add' x y := smul_add a x y
  map_smul' r x := smul_comm a r x
  continuous_toFun := continuous_id.const_smul _
  continuous_invFun := continuous_id.const_smul _

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

/-- The weighted graph coordinates use the actual unweighted physical forcing
on the right hand side of the PDE. -/
def coordinates {T ν : ℝ} (hν : 0 < ν) : Data M T ≃L[ℝ] H M × F M T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (H M) (F M T)).trans
    ((ContinuousLinearEquiv.refl ℝ (H M)).prodCongr (scalarEquiv (F M T) (Real.sqrt ν) (Real.sqrt_pos.mpr hν).ne'))

theorem coordinates_apply {T ν : ℝ} (hν : 0 < ν) (x : Data M T) : coordinates M hν x=(x.fst,Real.sqrt ν • x.snd) := rfl
theorem inverse_apply {T ν : ℝ} (hν : 0 < ν) (a : H M) (f : F M T) :
    (coordinates M hν).symm (a,f) = WithLp.toLp 2 (a,(Real.sqrt ν)⁻¹ • f) := rfl

variable (b : Bool) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)

private def fields : Data M T →L[ℝ] F M T × F M T :=
  (ContinuousLinearMap.snd ℝ (H M) (F M T × F M T)).comp
    ((StokesGraph.trajectories (J M) T).subtypeL.comp (solve M b hT hν))

def timeDerivative := (ContinuousLinearMap.snd ℝ (F M T) (F M T)).comp (fields M b hT hν)
def diffusion :=
  (ν • (D M b).compLpL 2 (volume.restrict (Set.Icc 0 T))).comp
    ((ContinuousLinearMap.fst ℝ (F M T) (F M T)).comp (fields M b hT hν))

/-- The actual weak time derivative plus ν(−Δ)u, with both terms given in
the order s−1 Hilbert time field. -/
theorem physical (x : Data M T) : (coordinates M hν x).2 = timeDerivative M b hT hν x + diffusion M b hT hν x :=
  congrArg Prod.snd ((data_eq M b hT hν x).symm.trans (graphEquiv_apply M b hT hν (solve M b hT hν x)))

#print axioms physical
end
end AttackOnStokes.Bridges.ResponseCoordinates
