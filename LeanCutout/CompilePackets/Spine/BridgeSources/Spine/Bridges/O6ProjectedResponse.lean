import Spine.Bridges.O6LocalFrontContinuation
import Spine.Bridges.DomainResponse
import Spine.M02.CriticalFixedPoint
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# O6: stable projected nonlinear graph hits on reached slabs

Use the native finite-slab M4.2 response bound and the existing
reference-centered quadratic fixed point. Only the residual of one
fixed reached graph is required to tend to zero. A common response
bound is obtained from the norm contraction of the spatial output
projection. The result concerns local consistency, not cofinal
probability tightness or global graph existence.

The projected nonlinear graph and its initial value must still be
identified with the chosen physical Galerkin trajectory. The abstract
projection sequence below is strongly convergent and contractive;
a native cutoff construction supplies that sequence and calibration.
Source candidate, not native compiler evidence.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6ProjectedResponse
open MeasureTheory Set Filter FourierTrace StokesSpectrum
open AttackOnStokes
open scoped ENNReal Topology InnerProductSpace Interval
noncomputable section

section Quadratic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- Quantitative version of the registered reference-centered fixed point,
retaining the norm of the actual correction rather than only existence. -/
theorem hit_near_reference
    (Q : X →L[ℝ] X →L[ℝ] X) (v y : X) (R : X →L[ℝ] X)
    (β C : ℝ) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hQ : ∀ x z, ‖Q x z‖ ≤ β*‖x‖*‖z‖) (hR : ‖R‖ ≤ C)
    (inverse : ∀ e, R e - (Q v (R e) + Q (R e) v) = e)
    (small : 4*C^2*β*‖y - criticalDuhamelGraph Q v‖ < 1) :
    ∃ u : X, criticalDuhamelGraph Q u = y ∧
      ‖u-v‖ ≤ 2*C*‖y - criticalDuhamelGraph Q v‖ := by
  let e := y - criticalDuhamelGraph Q v
  let P : X →L[ℝ] X →L[ℝ] X :=
    (ContinuousLinearMap.compL ℝ X X X R).comp Q
  have hp (x z : X) : P x z = R (Q x z) := rfl
  have hnorm (w : X) : ‖R w‖ ≤ C*‖w‖ :=
    (R.le_opNorm w).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg w))
  have hb (x z : X) : ‖P x z‖ ≤ (C*β)*‖x‖*‖z‖ := by
    rw [hp]
    calc
      _ ≤ C*‖Q x z‖ := hnorm _
      _ ≤ C*(β*‖x‖*‖z‖) := mul_le_mul_of_nonneg_left (hQ x z) hC
      _ = _ := by ring
  have ha : StrictCriticalAdmission (C*β) ‖R e‖ := by
    refine ⟨mul_nonneg hC hβ,norm_nonneg _,?_⟩
    unfold criticalResponseGauge
    calc
      _ ≤ (4*(C*β))*(C*‖e‖) :=
        mul_le_mul_of_nonneg_left (hnorm e) (by positivity)
      _ = 4*C^2*β*‖e‖ := by ring
      _ < 1 := small
  obtain ⟨h,hh,hfix⟩ := criticalResponse_fixedPoint P (R e) (C*β) hb ha
  have hresponse : h = R (e + Q h h) := by
    calc
      h = R e + P h h := hfix
      _ = R e + R (Q h h) := by rw [hp]
      _ = _ := (map_add R _ _).symm
  have hl : h - (Q v h + Q h v) = e + Q h h := by
    calc
      _ = R (e+Q h h) - (Q v (R (e+Q h h)) + Q (R (e+Q h h)) v) :=
        congrArg (fun z => z-(Q v z+Q z v)) hresponse
      _ = _ := inverse _
  refine ⟨v+h,?_,?_⟩
  · rw [criticalDuhamelGraph_add,hl]
    dsimp [e]
    abel
  · have eq : v+h-v=h := by abel
    rw [eq]
    exact hh.trans (by
      calc
        2*‖R e‖ ≤ 2*(C*‖e‖) := mul_le_mul_of_nonneg_left (hnorm e) (by norm_num)
        _ = _ := by ring)

/-- Global uniqueness of each projected graph follows from its
differential left inverse at the midpoint of two candidate hits. -/
theorem graph_injective_of_response
    (Q : X →L[ℝ] X →L[ℝ] X) (R : X → X →L[ℝ] X)
    (left : ∀ v w, R v (M4_2.differential Q v w) = w) :
    Function.Injective (criticalDuhamelGraph Q) := by
  intro u v he
  let z := (1/2:ℝ) • (u+v)
  have e : M4_2.differential Q z (u-v) =
      (u-Q u u)-(v-Q v v) := by
    simp only [M4_2.differential,z,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.flip_apply,map_smul,map_add,map_sub,
      ContinuousLinearMap.smul_apply]
    module
  change u-Q u u=v-Q v v at he
  rw [he,sub_self] at e
  have hz := left z (u-v)
  rw [e,map_zero] at hz
  exact sub_eq_zero.mp hz.symm

/-- Uniform inverse and bilinear bounds turn vanishing residual into
convergence of the unique exact hits. No bound on those hits is
assumed in advance. -/
theorem hits_tendsto_of_residual
    (Q : ℕ → X →L[ℝ] X →L[ℝ] X) (R : ℕ → X → X →L[ℝ] X)
    (x : X) (y u : ℕ → X) (β C : ℝ) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hQ : ∀ j v w, ‖Q j v w‖ ≤ β*‖v‖*‖w‖)
    (hR : ∀ j, ‖R j x‖ ≤ C)
    (right : ∀ j v e, M4_2.differential (Q j) v (R j v e)=e)
    (left : ∀ j v w, R j v (M4_2.differential (Q j) v w)=w)
    (hit : ∀ j, criticalDuhamelGraph (Q j) (u j)=y j)
    (res : Tendsto (fun j => y j-criticalDuhamelGraph (Q j) x)
      atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 x) := by
  let e := fun j => y j-criticalDuhamelGraph (Q j) x
  have he : Tendsto (fun j => ‖e j‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using res.norm
  have hg : Tendsto (fun j => 4*C^2*β*‖e j‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (4*C^2*β)
  have hsmall := hg.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  have hbound : ∀ᶠ j in atTop, ‖u j-x‖ ≤ 2*C*‖e j‖ := by
    filter_upwards [hsmall] with j hj
    have inv (w : X) :
        R j x w-(Q j x (R j x w)+Q j (R j x w) x)=w := by
      exact right j x w
    obtain ⟨z,hz,hb⟩ := hit_near_reference (Q j) x (y j) (R j x)
      β C hβ hC (hQ j) (hR j) inv hj
    have eq := graph_injective_of_response (Q j) (R j) (left j)
      ((hit j).trans hz.symm)
    rw [eq]
    exact hb
  have hcap : Tendsto (fun j => 2*C*‖e j‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (2*C)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcap
    (Eventually.of_forall fun _ => norm_nonneg _) hbound

end Quadratic

section Spatial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual output projection of the bilinear convection operator. -/
def projectB (P : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) :
    V →L[ℝ] V →L[ℝ] V :=
  (ContinuousLinearMap.compL ℝ V V V P).comp B

theorem projectB_apply (P : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (x y : V) : projectB P B x y=P (B x y) := rfl

theorem projectB_norm (P : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (hP : ‖P‖ ≤ 1) : ‖projectB P B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _)
  intro x y
  rw [projectB_apply]
  have h := (P.le_opNorm (B x y)).trans
    (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  exact (by simpa only [one_mul] using h : ‖P (B x y)‖ ≤ ‖B x y‖).trans
    (B.le_opNorm₂ x y)

theorem projectB_symm (P : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (sym : ∀ x y, B x y=B y x) (x y : V) :
    projectB P B x y=projectB P B y x := by
  simp only [projectB_apply,sym x y]

end Spatial

section Native

open GraphData NormalizedResponse
variable {d : ℕ} {K : Type*} [MeasurableSpace K] (G : Model d K)
variable {b : Bool} {T ν c : ℝ} {hT : 0<T} {hν : 0<ν}
variable (emb : Bounded G b hT hν c) (hc : 0 ≤ c)
variable (B : H G →L[ℝ] H G →L[ℝ] H G)

/-- The native cutoff force is the output projection of the force of the
fixed reference graph, not the force of a freely selected trajectory. -/
theorem projected_force (P : H G →L[ℝ] H G) (x y : Data G T) :
    force G emb hc (projectB P B) x y =
      P.compLp (force G emb hc B x y) := by
  apply Lp.ext
  filter_upwards [force_ae G emb hc (projectB P B) x y,
    force_ae G emb hc B x y,
    P.coeFn_compLp (force G emb hc B x y)] with t h₁ h₂ h₃
  rw [h₁,h₃,h₂,projectB_apply]

def quadratic (A : H G →L[ℝ] H G →L[ℝ] H G) :
    Data G T →L[ℝ] Data G T →L[ℝ] Data G T :=
  M4_2.signedDuhamel (ResponseCoordinates.coordinates G hν)
    (force G emb hc A)

theorem quadratic_eq (A : H G →L[ℝ] H G →L[ℝ] H G)
    (x y : Data G T) :
    quadratic G emb hc A x y = duhamel G emb hc A x y := by
  have h := (sign G emb hc A x y).trans
    (congrArg Neg.neg (DomainResponse.calibrated G emb hc A x y))
  exact h.symm

/-- The uniform inverse gain does not depend on the cutoff. The datum x
is one fixed reached reference graph. The remaining residual convergence
can be obtained from strong convergence of the trace projection and of
the projected fixed reference force in L². -/
theorem native_projected_hits_tendsto
    (sym : ∀ x y, B x y=B y x)
    (P : ℕ → H G →L[ℝ] H G) (hP : ∀ j, ‖P j‖ ≤ 1)
    (x : Data G T) (y u : ℕ → Data G T)
    (hit : ∀ j, criticalDuhamelGraph
      (quadratic G emb hc (projectB (P j) B)) (u j)=y j)
    (res : Tendsto (fun j => y j-criticalDuhamelGraph
      (quadratic G emb hc (projectB (P j) B)) x) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 x) := by
  let A := fun j => projectB (P j) B
  let Q := fun j => quadratic G emb hc (A j)
  let D := ‖B‖
  have hD (j : ℕ) : RetardedResponse.spatialNorm (A j) ≤ D :=
    projectB_norm (P j) B (hP j)
  let R := fun j => inv G emb hc (A j) (hD j)
  let β := kappa ν D c
  let C := max 0 (gain β ‖x‖)
  have hβ : 0 ≤ β := by
    dsimp [β,kappa,scale,D]
    positivity
  have hC : 0 ≤ C := le_max_left _ _
  have bound (j : ℕ) (v w : Data G T) :
      ‖Q j v w‖ ≤ β*‖v‖*‖w‖ := by
    change ‖quadratic G emb hc (A j) v w‖ ≤ _
    rw [quadratic_eq]
    exact duhamel_bound G emb hc (A j) (hD j) v w
  have invbound (j : ℕ) : ‖R j x‖ ≤ C :=
    (ball_bound G emb hc (A j) (hD j) (norm_nonneg x) x le_rfl).trans
      (le_max_right _ _)
  have laws (j : ℕ) (v w : Data G T) :
      M4_2.differential (Q j) v (R j v w)=w ∧
        R j v (M4_2.differential (Q j) v w)=w :=
    (DomainResponse.aggregate G emb hc (A j) (hD j)
      (ContinuousLinearEquiv.refl ℝ _)
      (projectB_symm (P j) B sym)).2.1.1 v w
  exact hits_tendsto_of_residual Q R x y u β C hβ hC bound invbound
    (fun j v w => (laws j v w).1) (fun j v w => (laws j v w).2) hit res

/-- The spatial convergence input is imposed on the actual trace and
on the single force of the fixed reference graph. No derivative
operator-norm convergence is required. -/
theorem residual_tendsto_of_trace_and_force
    (P : ℕ → H G →L[ℝ] H G) (x : Data G T) (a : H G)
    (hx : criticalDuhamelGraph (quadratic G emb hc B) x =
      (ResponseCoordinates.coordinates G hν).symm (a,0))
    (traceConv : Tendsto (fun j => P j a) atTop (𝓝 a))
    (forceConv : Tendsto (fun j => (P j).compLp (force G emb hc B x x))
      atTop (𝓝 (force G emb hc B x x))) :
    Tendsto (fun j => (ResponseCoordinates.coordinates G hν).symm (P j a,0) -
      criticalDuhamelGraph (quadratic G emb hc (projectB (P j) B)) x)
      atTop (𝓝 0) := by
  let C := ResponseCoordinates.coordinates (T:=T) G hν
  have ht : Tendsto (fun j => C.symm (P j a,0)) atTop (𝓝 (C.symm (a,0))) :=
    C.symm.continuous.continuousAt.tendsto.comp
      (traceConv.prodMk_nhds tendsto_const_nhds)
  have hf : Tendsto (fun j => quadratic G emb hc (projectB (P j) B) x x)
      atTop (𝓝 (quadratic G emb hc B x x)) := by
    have h := (C.symm.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds forceConv)).neg
    have eq (j : ℕ) : quadratic G emb hc (projectB (P j) B) x x =
        -C.symm (0,(P j).compLp (force G emb hc B x x)) := by
      change -C.symm (0,force G emb hc (projectB (P j) B) x x) = _
      rw [projected_force]
    have eq0 : quadratic G emb hc B x x =
        -C.symm (0,force G emb hc B x x) := rfl
    simpa only [eq,eq0] using h
  have h := ht.sub (tendsto_const_nhds.sub hf)
  change x-quadratic G emb hc B x x=C.symm (a,0) at hx
  simpa only [criticalDuhamelGraph,hx,sub_self] using h

end Native

#check @hit_near_reference
#check @hits_tendsto_of_residual
#check @native_projected_hits_tendsto
#check @residual_tendsto_of_trace_and_force

end
end AttackOnStokes.Bridges.O6ProjectedResponse
