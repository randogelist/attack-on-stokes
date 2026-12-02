import Spine.Bridges.EuclideanSmoothPath
import Spine.Bridges.M4_5

namespace AttackOnStokes.Bridges.StokesSharp
open Set Filter
open scoped Topology
noncomputable section
variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Initial data and forcing identify the weighted graph with its Hilbert coordinates. -/
def coordinates {ν : ℝ} (hν : 0 < ν) : Z V F ≃L[ℝ] V × F :=
  ContinuousLinearEquiv.ofBijective (read ν) (LinearMap.ker_eq_bot.mpr (by
    intro x y he
    change read ν x = read ν y at he
    rw [← input_read hν x,← input_read hν y,he])) (LinearMap.range_eq_top.mpr (by
    intro z; exact ⟨input (ν:=ν) z.1 z.2,read_input hν _ _⟩))

theorem coordinates_sq {ν : ℝ} (hν : 0 < ν) (x : Z V F) :
    ‖x‖^2 = ‖(coordinates hν x).1‖^2 + ‖(coordinates hν x).2‖^2/ν := by
  change _ = ‖(read ν x).1‖^2 + ‖(read ν x).2‖^2/ν
  rw [← input_sq hν,input_read hν]

end
end AttackOnStokes.Bridges.StokesSharp

namespace AttackOnStokes.Bridges.EuclideanHeat
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
variable {d : ℕ}

abbrev graphSpace (d : ℕ) (T : ℝ) := StokesSharp.Z (spaceH d) (EuclideanGraph.F d T)

set_option maxHeartbeats 1200000 in
def graphPath {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) : graphSpace d T ≃L[ℝ] EuclideanGraph.X d T :=
  (StokesSharp.coordinates (V:=spaceH d) (F:=EuclideanGraph.F d T) hν).trans (StokesSpectrum.graphEquiv (FourierTrace.euclidean d) true hT hν).symm

def graphContext {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s : ℝ) :=
  M4_5.graphContext ν (StokesSharp.coordinates (V:=spaceH d) (F:=EuclideanGraph.F d T) hν) (smoothData s)
    (smoothForcing d T s) {z | StokesSharp.coordinates hν z ∈ regularInputs hT hν s}

set_option maxHeartbeats 1000000 in
theorem graph_density (hd : 0 < d) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s : ℝ) :
    M4_5.conclusion (graphContext (d:=d) hT hν s) ∧
    ∀ a b : spaceH d, ∀ f g : EuclideanGraph.F d T,
      ‖(StokesSharp.coordinates hν).symm (a,f) - (StokesSharp.coordinates hν).symm (b,g)‖^2 =
        ‖a-b‖^2 + ‖f-g‖^2/ν := by
  apply M4_5.ofStokesCoordinates
  · exact data_dense hd s
  · exact EuclideanDensity.forcing_dense hd T (s-1)
  · intro a ha f hf
    change StokesSharp.coordinates hν ((StokesSharp.coordinates hν).symm (a,f)) ∈ regularInputs hT hν s
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact regular_pair hT hν s ha hf
  · exact StokesSharp.coordinates_sq (V:=spaceH d) (F:=EuclideanGraph.F d T) hν

def euclideanContext {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s : ℝ) : M4_5R.Context (spaceH d) (EuclideanGraph.F d T) (graphSpace d T) :=
  let c := graphContext (d:=d) hT hν s
  ⟨c.smoothData,c.smoothForce,c.smoothPath,c.trace,c.solve,c.nu⟩

/-- Smooth physical reference paths are dense, with the exact weighted graph error;
every datum in the intersection of all Sobolev orders can be kept fixed. -/
theorem euclideanConclusion (hd : 0 < d) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (s : ℝ) :
    M4_5R.conclusion (euclideanContext (d:=d) hT hν s) := by
  obtain ⟨H,metric⟩ := graph_density hd hT hν s
  refine ⟨H.1,?_,H.2.2⟩
  intro a f b g ha hf
  refine ⟨fun n => metric _ _ _ _,?_⟩
  exact (StokesSharp.coordinates hν).symm.continuous.continuousAt.tendsto.comp (ha.prodMk_nhds hf)

#print axioms graph_density
#print axioms euclideanConclusion
end
end AttackOnStokes.Bridges.EuclideanHeat
