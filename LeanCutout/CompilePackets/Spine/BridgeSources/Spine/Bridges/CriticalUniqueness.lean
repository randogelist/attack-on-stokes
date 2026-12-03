import Spine.Bridges.CriticalLocalEquation

namespace AttackOnStokes.Bridges.CriticalLocal
open MeasureTheory Set FourierTrace StokesSpectrum GraphData
open scoped ENNReal Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1400000
variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
variable {b : Bool} {T ν c : ℝ} (hT : 0 < T) (hν : 0 < ν)

open ContinuousLinearMap in
private theorem injective_graph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : X →L[ℝ] X →L[ℝ] X) (H : ∀ u, Function.Injective (M4_2.differential Q u)) :
    Function.Injective (fun u => u-Q u u) := by
  intro u v he
  let z := (1/2:ℝ) • (u+v)
  have e : M4_2.differential Q z (u-v) = (u-Q u u)-(v-Q v v) := by
    simp only [M4_2.differential,z,sub_apply,id_apply,add_apply,flip_apply,map_smul,map_add,map_sub,smul_apply]
    module
  change u - Q u u = v - Q v v at he
  rw [he,sub_self] at e
  exact sub_eq_zero.mp (H z (e.trans (map_zero _).symm))

private def toData (p : GraphInterpolation.slab M T) : Data M T :=
  (ResponseCoordinates.coordinates M hν).symm (graphEquiv M b hT hν p)

private theorem solve_toData (p : GraphInterpolation.slab M T) : solve M b hT hν (toData M (b:=b) hT hν p) = p := by
  apply (graphEquiv M b hT hν).injective
  have e : graphEquiv M b hT hν (solve M b hT hν (toData M (b:=b) hT hν p)) =
      ResponseCoordinates.coordinates M hν (toData M (b:=b) hT hν p) := data_eq M b hT hν _
  exact e.trans ((ResponseCoordinates.coordinates M hν).apply_symm_apply _)

private theorem same_force (Q : Bounded M b hT hν c) (hc : 0 ≤ c)
    (B : H M →L[ℝ] H M →L[ℝ] H M) (x : Data M T)
    (hp : EquationOn M b ν B (solve M b hT hν x) (Icc 0 T)) :
    (graphEquiv M b hT hν (solve M b hT hν x)).2 = -(NormalizedResponse.force M Q hc B x x) := by
  apply Lp.ext
  have signed := Lp.coeFn_neg (NormalizedResponse.force M Q hc B x x)
  filter_upwards [force_eq M hT hν B _ hp, NormalizedResponse.force_ae M Q hc B x x, signed] with r h₁ h₂ h₃
  exact h₁.trans ((congrArg Neg.neg h₂.symm).trans h₃.symm)

private theorem subtract_force {X A Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : X ≃L[ℝ] A × Y) (G : X →L[ℝ] X →L[ℝ] Y) (x : X) (a : A)
    (h₁ : (C x).1 = a) (h₂ : (C x).2 = -(G x x)) :
    C (x - M4_2.signedDuhamel C G x x) = (a,0) := by
  rw [map_sub, M4_2.signedDuhamel_forcing]
  exact Prod.ext (by simpa only [Prod.fst_sub, sub_zero] using h₁)
    (by simpa only [Prod.snd_sub, sub_eq_zero] using h₂)

private theorem coordinate_graph (Q : Bounded M b hT hν c) (hc : 0 ≤ c) (B : H M →L[ℝ] H M →L[ℝ] H M)
    (p : GraphInterpolation.slab M T) (hp : EquationOn M b ν B p (Icc 0 T)) :
    let C := ResponseCoordinates.coordinates (T:=T) M hν
    let x := toData M (b:=b) hT hν p
    C (x-M4_2.signedDuhamel C (NormalizedResponse.force M Q hc B) x x) = (p.1.1,0) := by
  intro C x
  have equ : C x = graphEquiv M b hT hν p := C.apply_symm_apply _
  have eh : solve M b hT hν x = p := solve_toData M hT hν p
  apply subtract_force
  · exact (congrArg Prod.fst equ).trans (congrArg Prod.fst (graphEquiv_apply M b hT hν p))
  · have sol : EquationOn M b ν B (solve M b hT hν x) (Icc 0 T) := eh.symm ▸ hp
    have H := same_force M hT hν Q hc B x sol
    have eq_snd := congrArg (fun y : GraphInterpolation.slab M T => (graphEquiv M b hT hν y).2) eh.symm
    exact ((congrArg Prod.snd equ).trans eq_snd).trans H

/-- Two strong graph paths with the same initial trace solving the symmetric bilinear equation
on the same bounded slab coincide. -/
theorem unique (Q : Bounded M b hT hν c) (hc : 0 ≤ c) (B : H M →L[ℝ] H M →L[ℝ] H M)
    (hs : ∀ x y, B x y=B y x) (p q : GraphInterpolation.slab M T) (h : p.1.1=q.1.1)
    (hp : EquationOn M b ν B p (Icc 0 T)) (hq : EquationOn M b ν B q (Icc 0 T)) : p=q := by
  let C := ResponseCoordinates.coordinates (T:=T) M hν
  let G := NormalizedResponse.force M Q hc B
  let K := M4_2.signedDuhamel C G
  have inv := (DomainResponse.aggregate M Q hc B (D:=RetardedResponse.spatialNorm B) le_rfl (ContinuousLinearEquiv.refl ℝ _) hs).2.1.1
  have inj : Function.Injective (fun x => x-K x x) := injective_graph K fun u =>
    Function.LeftInverse.injective (fun v => (inv u v).2)
  have e := (coordinate_graph M hT hν Q hc B p hp).trans ((congrArg (fun a : H M => (a,(0:StokesSpectrum.F M T))) h).trans (coordinate_graph M hT hν Q hc B q hq).symm)
  have same := inj (C.injective e)
  exact (solve_toData M hT hν p).symm.trans ((congrArg (solve M b hT hν) same).trans (solve_toData M hT hν q))

/-- A solved physical slab determines weighted graph data at an actual hit of the
signed Duhamel map. Solving the linear Stokes coordinates recovers the same slab. -/
theorem exists_data_graph (Q : Bounded M b hT hν c) (hc : 0 ≤ c)
    (B : H M →L[ℝ] H M →L[ℝ] H M) (p : GraphInterpolation.slab M T)
    (hp : EquationOn M b ν B p (Icc 0 T)) :
    ∃ x : Data M T, solve M b hT hν x = p ∧
      (ResponseCoordinates.coordinates M hν) (x - M4_2.signedDuhamel
        (ResponseCoordinates.coordinates M hν) (NormalizedResponse.force M Q hc B) x x) = (p.1.1,0) :=
  ⟨toData M (b:=b) hT hν p,solve_toData M hT hν p,coordinate_graph M hT hν Q hc B p hp⟩

#print axioms unique
end
end AttackOnStokes.Bridges.CriticalLocal
