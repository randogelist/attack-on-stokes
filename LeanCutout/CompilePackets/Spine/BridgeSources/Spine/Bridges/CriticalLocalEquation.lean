import Spine.Bridges.CriticalLocalPrefix
import Spine.Bridges.CriticalDuhamel
namespace AttackOnStokes.Bridges.CriticalLocal
open MeasureTheory Set FourierTrace StokesSpectrum GraphData
open scoped ENNReal Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1400000
variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
variable {b : Bool} {T ν c : ℝ} (hT : 0 < T) (hν : 0 < ν)


private theorem add_force {X A F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : X ≃L[ℝ] A × F) (a : A) (f : F) : e (e.symm (a,0)+e.symm (0,f)) = (a,f) := by
  rw [map_add,e.apply_symm_apply,e.apply_symm_apply]; simp

/-- The order s+1 velocity and order s−1 derivative in the native graph's
Bochner primitive satisfy the projected unforced NSE on the time set. -/
def EquationOn (b : Bool) (ν : ℝ) (B : H M →L[ℝ] H M →L[ℝ] H M) (x : GraphInterpolation.slab M T) (I : Set ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict I,
    x.1.2.2 r + ν • D M b (x.1.2.1 r) =
    -B (SpectralInterpolation.middle M (x.1.2.1 r)) (SpectralInterpolation.middle M (x.1.2.1 r))

/-- Physical forcing of a slab solution, in the unscaled data coordinates. -/
theorem force_eq (B : H M →L[ℝ] H M →L[ℝ] H M) (x : GraphInterpolation.slab M T) (hx : EquationOn M b ν B x (Icc 0 T)) :
    ∀ᵐ r ∂volume.restrict (Icc 0 T), (graphEquiv M b hT hν x).2 r =
    -B (SpectralInterpolation.middle M (x.1.2.1 r)) (SpectralInterpolation.middle M (x.1.2.1 r)) := by
  have eq := StokesGraph.coordinates_force_ae (J M) (D M b) ν x
  filter_upwards [eq,hx] with r hleft hright
  exact hleft.trans hright

/-- The full-horizon graph contains a short prefix solving the unforced nonlinear equation for any trace. -/
theorem on_prefix (Q : Bounded M b hT hν c) (hc : 0 ≤ c) (B : H M →L[ℝ] H M →L[ℝ] H M) (a : H M) :
    ∃ h ∈ Ioc 0 T, ∃ p : GraphInterpolation.slab M T, p.1.1 = a ∧ EquationOn M b ν B p (Ioc 0 h) := by
  let C := ResponseCoordinates.coordinates (T:=T) M hν
  let S := C.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (H M) (StokesSpectrum.F M T))
  let E := GraphData.embedding M Q hc
  let x₀ := C.symm (a,0)
  obtain ⟨h,hh,f,hf⟩ := local_forcing hT E S (-B) x₀
  let x := x₀ + S f
  let p := solve M b hT hν x
  have one : graphEquiv M b hT hν p = C x := data_eq M b hT hν x
  have two : C x = (a,f) := add_force C a f
  have data := one.trans two
  have htrace : p.1.1 = a := congrArg Prod.fst data
  refine ⟨h,hh,p,htrace,?_⟩
  have Hf : (graphEquiv M b hT hν p).2 = f := congrArg Prod.snd data
  have eq := StokesGraph.coordinates_force_ae (J M) (D M b) ν p
  have sub : Ioc 0 h ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hh.2)
  have restriction {P : ℝ → Prop} (hp : ∀ᵐ t ∂timeMeasure T, P t) : ∀ᵐ t ∂volume.restrict (Ioc 0 h), P t :=
    ae_mono (Measure.restrict_mono sub le_rfl) hp
  filter_upwards [hf,restriction (embedding_ae M Q hc x),restriction eq] with r hr h₁ h₂
  change f r = -(B (E x r) (E x r)) at hr
  change E x r = SpectralInterpolation.middle M (p.1.2.1 r) at h₁
  change (graphEquiv M b hT hν p).2 r = _ at h₂
  rw [Hf] at h₂
  exact h₂.symm.trans (hr.trans (by rw [h₁]))

#print axioms on_prefix
end
end AttackOnStokes.Bridges.CriticalLocal
