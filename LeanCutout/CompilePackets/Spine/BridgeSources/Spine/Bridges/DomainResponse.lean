import Spine.Bridges.M4_2
import Spine.Bridges.NormalizedResponse
import Spine.Bridges.TensorReadout
import Spine.Bridges.ResponseCoordinates

namespace AttackOnStokes.Bridges.DomainResponse
open MeasureTheory FourierTrace StokesSpectrum GraphData RetardedResponse NormalizedResponse
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000

variable {d : ℕ} {α W : Type*} [MeasurableSpace α] [NormedAddCommGroup W] [NormedSpace ℝ W] (M : Model d α)
variable {b : Bool} {T ν c D : ℝ} {hT : 0 < T} {hν : 0 < ν}
variable (Q : Bounded M b hT hν c) (hc : 0 ≤ c) (P : H M →L[ℝ] H M →L[ℝ] W)
    (B : H M →L[ℝ] H M →L[ℝ] H M) (hB : spatialNorm B ≤ D)


def euclideanContext : M4_2R.Context (H M) (Data M T) where
  nu := ν
  horizon := T
  productConstant := D
  embedding := c
  kappa := NormalizedResponse.kappa ν D c
  blocks := TimePartition.cells (NormalizedResponse.kappa ν D c)
  productNorm := TensorReadout.productNorm M Q hc P
  alphaNorm := TensorReadout.alphaNorm M Q hc
  trace u := u.fst
  duhamel := fun u v => duhamel M Q hc B u v
  signedStokes := fun u v => signedStokes M Q hc B u v
  linear := linear M Q hc B
  inverse := inv M Q hc B hB

theorem euclidean (hP : TensorReadout.tensorNorm P≤D)
    (hEmb : c=(1+ν*T)^(3/4:ℝ)*ν^(-(1/4:ℝ))) :
    M4_2R.conclusion (euclideanContext M Q hc P B hB) := by
  refine ⟨TensorReadout.bound M Q hc P hP,?_,?_,?_⟩
  · exact ⟨⟨fun u v => ⟨RetardedResponse.initial M Q hc B _ u v,duhamel_bound M Q hc B hB u v⟩,rfl⟩,
      hEmb,sign M Q hc B⟩
  · exact ⟨linear_eq M Q hc B,inverse_laws M Q hc B hB⟩
  · exact fun R hR => ⟨rfl,fun u hu => ball_bound M Q hc B hB hR u hu⟩

def periodicContext (hom : Bool) : M4_2T.Context (H M) (Data M T) where
  nu := ν
  homogeneous := hom
  productConstant := D
  embedding := c
  kappa := NormalizedResponse.kappa ν D c
  blocks := TimePartition.cells (NormalizedResponse.kappa ν D c)
  productNorm := TensorReadout.productNorm M Q hc P
  alphaNorm := TensorReadout.alphaNorm M Q hc
  trace u := u.fst
  duhamel := fun u v => duhamel M Q hc B u v
  signedStokes := fun u v => signedStokes M Q hc B u v
  linear := linear M Q hc B
  inverse := inv M Q hc B hB

theorem periodic (hom : Bool) (hP : TensorReadout.tensorNorm P≤D)
    (hEmb : if hom then c=ν^(-(1/4:ℝ)) else c=Real.sqrt (1+(4*Real.pi^2)⁻¹)*ν^(-(1/4:ℝ))) :
    M4_2T.conclusion (periodicContext M Q hc P B hB hom) := by
  refine ⟨TensorReadout.bound M Q hc P hP,?_,?_,?_⟩
  · exact ⟨⟨fun u v => ⟨RetardedResponse.initial M Q hc B _ u v,duhamel_bound M Q hc B hB u v⟩,rfl⟩,
      hEmb,sign M Q hc B⟩
  · exact ⟨linear_eq M Q hc B,inverse_laws M Q hc B hB⟩
  · exact fun R hR => ⟨rfl,fun u hu => ball_bound M Q hc B hB hR u hu⟩

theorem calibrated (u v : Data M T) :
    signedStokes M Q hc B u v = (ResponseCoordinates.coordinates M hν).symm (0,force M Q hc B u v) := by
  apply WithLp.ofLp_injective 2
  rfl

/-- Assembly on the same strong Stokes graph and its true PDE coordinates.
The frozen bounded change of coordinates can be chosen independently. -/
theorem aggregate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (safe : Data M T ≃L[ℝ] Y)
    (sym : ∀ x y, B x y=B y x) :
    M4_2.conclusion (M4_2.responseContext (ResponseCoordinates.coordinates M hν)
      (force M Q hc B) (ResponseCoordinates.timeDerivative M b hT hν) (ResponseCoordinates.diffusion M b hT hν)
      (inv M Q hc B hB) (gain (NormalizedResponse.kappa ν D c)) safe) := by
  let S := ResponseCoordinates.coordinates (T:=T) M hν
  let F := force M Q hc B
  have I := M4_2.identifyDifferential S F (force_symm M Q hc B sym)
    (fun u v => duhamel M Q hc B u v) (linear M Q hc B)
    (fun u v => (sign M Q hc B u v).trans (congrArg Neg.neg (calibrated M Q hc B u v))) (linear_eq M Q hc B)
  exact (M4_2.signedGraphAssembly S F (force_symm M Q hc B sym)
    (ResponseCoordinates.timeDerivative M b hT hν) (ResponseCoordinates.diffusion M b hT hν)
    (ResponseCoordinates.physical M b hT hν) (inv M Q hc B hB) (gain (NormalizedResponse.kappa ν D c)) safe
    (fun u v => (I u _).symm.trans (inverse_laws M Q hc B hB u v).1)
    (fun u v => (congrArg (inv M Q hc B hB u) (I u v).symm).trans (inverse_laws M Q hc B hB u v).2)
    (fun R hR u hu => ball_bound M Q hc B hB hR u hu)).1

#print axioms periodic
#print axioms euclidean
#print axioms aggregate
end
end AttackOnStokes.Bridges.DomainResponse
