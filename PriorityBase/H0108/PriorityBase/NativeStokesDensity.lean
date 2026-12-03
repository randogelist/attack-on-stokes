import PriorityBase.PeriodicStokesDensity
import Spine.Bridges.M4_5R_Native

namespace AttackOnStokes.Bridges.M4_5

open Set
open scoped Topology
noncomputable section

private def fromGraph {A F X : Type*} (ν : ℝ) [NormedAddCommGroup A] [NormedAddCommGroup F] [NormedAddCommGroup X]
    (e : X ≃ₜ A × F) (D : Set A) (C : Set F) (P : Set X) : Context A F X :=
  ⟨D,C,P,fun x => (e x).1,fun a f => e.symm (a,f),ν⟩

private theorem from_density {A F X : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F] [NormedAddCommGroup X]
    (ν : ℝ) (e : X ≃ₜ A × F) (D : Set A) (C : Set F) (P : Set X) (h : M4_5T.graphDensity ν e D C P) :
    conclusion (fromGraph ν e D C P) := ⟨h.1.1,h.2,h.1.2.2⟩

private theorem graph_dist {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {ν : ℝ} (hν : 0 < ν)
    (a b : V) (f g : F) :
    ‖(StokesSharp.coordinates hν).symm (a,f) - (StokesSharp.coordinates hν).symm (b,g)‖^2 =
    ‖a-b‖^2 + ‖f-g‖^2/ν := by
  let e := StokesSharp.coordinates (V:=V) (F:=F) hν
  have H := StokesSharp.coordinates_sq hν (e.symm (a,f)-e.symm (b,g))
  change _ = ‖(e (e.symm (a,f)-e.symm (b,g))).1‖^2 + ‖(e (e.symm (a,f)-e.symm (b,g))).2‖^2/ν at H
  rwa [map_sub,e.apply_symm_apply,e.apply_symm_apply] at H

open M4_5T

/-- Smooth reference paths in calibrated periodic Stokes coordinates. -/
def periodicContext {d : ℕ} {X : Type*} [NormedAddCommGroup X] (ν T : ℝ) (s : SobolevOrder)
    (e : X ≃ₜ FourierData d × FourierForcing d T) : Context (FourierData d) (FourierForcing d T) X :=
  fromGraph ν e (smoothData d s) (smoothForcings d T) {z | physicalSmooth ν s T (e z).1 (e z).2}

theorem periodic_density {d : ℕ} {X : Type*} [NormedAddCommGroup X] {ν : ℝ} (hν : 0 < ν) (T : ℝ) (s : SobolevOrder)
    (e : X ≃ₜ FourierData d × FourierForcing d T)
    (metric : ∀ a b : FourierData d, ∀ f g : FourierForcing d T,
      ‖e.symm (a,f) - e.symm (b,g)‖^2 = ‖a-b‖^2 + ‖f-g‖^2/ν) :
    conclusion (periodicContext ν T s e) :=
  from_density ν e (smoothData d s) (smoothForcings d T) _ (periodicConclusion ν s hν e metric)

/-- Both physical Stokes graphs have dense smooth trajectories, including the
fiber over every prescribed smooth initial datum, for each positive horizon. -/
theorem nativeConclusion (d : ℕ) (hd : 0 < d) {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (s : ℝ) (homogeneous : Bool) :
    conclusion (EuclideanHeat.graphContext (d:=d) hT hν s) ∧ conclusion
      (periodicContext ν T ⟨s,homogeneous⟩ (StokesSharp.coordinates (V:=FourierData d) (F:=FourierForcing d T) hν).toHomeomorph) :=
  ⟨(EuclideanHeat.graph_density hd hT hν s).1,periodic_density hν T _ _ (graph_dist (V:=FourierData d) (F:=FourierForcing d T) hν)⟩

#print axioms nativeConclusion
end
end AttackOnStokes.Bridges.M4_5
