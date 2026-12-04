import Spine.Bridges.O3BesselJetReadout
import Spine.Bridges.O3FiniteRankTests
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# O3.4: moving Bessel-coordinate trajectories and their literal jets

Uniform convergence of the compact-core fields and their coordinate
derivatives identifies the derivatives of the actual decoded field.
The time derivative is obtained by composing the normalized trajectory
with the continuous linear point evaluation. The only time input is
strong C¹ regularity on the open positive half-line in the native chart.

The compact test receiver is supplied with actual velocity, time and
space jets, not derivatives of arbitrary L² representatives.
No claim of native graph regularity or compiler verification is made.
-/
namespace AttackOnStokes.Bridges.O3DecodedJetTrajectory
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace SchwartzMap LineDeriv
open D3_QFB.EnergyPath
open O3EuclideanCurlCore O3WeightedCompactCore O3BesselJetReadout
open O3WindowWorkConvergence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Sol (d : ℕ) := FourierTrace.solenoidal (FourierTrace.euclidean d)

def decoded (d : ℕ) (q : ℝ → Sol d) : Velocity (d:=d) (Ω:=Vec d) :=
  fun t x => realPoint d none x (q t).val

/-- All pointwise spatial derivative readouts follow from uniform
convergence in the native weighted Hilbert chart, including at the
actual physical point used in the definition of dx. -/
theorem decoded_dx (d : ℕ) (hd : 0<d) (q : Sol d)
    (i : Fin d) (x : Vec d) :
    dx (euclidean d) (fun y => realPoint d none y q.val) i x =
      realPoint d (some i) x q.val := by
  obtain ⟨z,hz,lim⟩ := mem_closure_iff_seq_limit.mp
    (native_weighted_dense d (d+2) hd q)
  have ex (n : ℕ) : ∃ f : RTest d, normalized d (d+2) f=z n := by
    obtain ⟨f,_,he⟩ := hz n
    exact ⟨f,he⟩
  choose f hf using ex
  obtain ⟨C,hC,bound⟩ := common_real_bound d
  let y (r : ℝ) := x+r • coordinateVector i
  have p (j : Option (Fin d)) (n : ℕ) (r : ℝ) :
      ‖realJet j (f n) (y r)-realPoint d j (y r) q.val‖ ≤
        C*‖z n-q.val‖ := by
    rw [← realPoint_on_core, hf n,← map_sub]
    exact (bound j (z n-q.val)).2 (y r)
  have e : Tendsto (fun n => C*‖z n-q.val‖) atTop (𝓝 0) := by
    have H := (lim.sub tendsto_const_nhds).norm.const_mul C
    simpa only [sub_self,norm_zero,mul_zero] using H
  have unif : TendstoUniformly
      (fun n r => realJet (some i) (f n) (y r))
      (fun r => realPoint d (some i) (y r) q.val) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro eps he
    filter_upwards [e.eventually_lt_const he] with n hn r
    rw [dist_comm,dist_eq_norm]
    exact (p (some i) n r).trans_lt hn
  have val (r : ℝ) : Tendsto (fun n => f n (y r)) atTop
      (𝓝 (realPoint d none (y r) q.val)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => p none n r) e
  have der (n : ℕ) (r : ℝ) :
      HasDerivAt (fun s => f n (y s)) (realJet (some i) (f n) (y r)) r := by
    have hy : HasDerivAt y (coordinateVector i) r :=
      (hasDerivAt_const r x).add ((hasDerivAt_id r).smul_const (coordinateVector i))
    have H := ((f n).hasFDerivAt (y r)).comp_hasDerivAt hy
    simpa only [Function.comp_def,realJet,SchwartzMap.lineDerivOp_apply_eq_fderiv] using H
  have H := hasDerivAt_of_tendstoUniformly unif (.of_forall der) val (0:ℝ)
  simpa only [dx,euclidean,y,coordinateVector,zero_smul,add_zero] using H.deriv

/-- The actual time derivative is a bounded linear point readout
of the strong Bessel-coordinate derivative. -/
theorem decoded_dt (d : ℕ) (q dq : ℝ → Sol d) {t : ℝ}
    (der : HasDerivAt (fun r => (q r).val) (dq t).val t) (x : Vec d) :
    timeJet (decoded d q) t x = realPoint d none x (dq t).val :=
  ((realPoint d none x).hasFDerivAt.comp_hasDerivAt der).deriv

theorem decoded_slice (d : ℕ) (hd : 0<d) (q dq : ℝ → Sol d) {t : ℝ}
    (der : HasDerivAt (fun r => (q r).val) (dq t).val t) :
    Slice (euclidean d) (decoded d q) t := by
  have mem (r : Sol d) (j : Option (Fin d)) :
      MemLp (fun x => realPoint d j x r.val) 2 volume :=
    (Lp.memLp (realTwo d j r.val)).ae_eq (readout_native d hd r j)
  have dt : timeJet (decoded d q) t =
      fun x => realPoint d none x (dq t).val :=
    funext (decoded_dt d q dq der)
  have dxj (i : Fin d) : spaceJet (euclidean d) (decoded d q) t i =
      fun x => realPoint d (some i) x (q t).val :=
    funext (decoded_dx d hd (q t) i)
  obtain ⟨C,hC,bound⟩ := common_real_bound d
  refine ⟨mem (q t) none,?_,?_,C*‖(q t).val‖,by positivity,?_⟩
  · rw [dt]; exact mem (dq t) none
  · intro i; rw [dxj i]; exact mem (q t) (some i)
  · intro i x; rw [dxj i]; exact (bound (some i) (q t).val).2 x

/-- The reference trajectory is the same normalized state and rate
in the fixed high-order chart on every positive time window. -/
structure PositiveC1 (d : ℕ) (q dq : ℝ → Sol d) : Prop where
  derivative : ∀ t,0<t → HasDerivAt (fun r => (q r).val) (dq t).val t
  continuousRate : ContinuousOn (fun r => (dq r).val) (Ioi 0)

/-- Schwartz time-polynomial data obtained from finite-rank spectral
approximation. The constant term and its derivative are read out
exactly by the same normalized linear map. -/
theorem rank_lift (d : ℕ) (hd : 0<d) (q dq : ℝ → Sol d)
    (reg : PositiveC1 d q dq) {s T : ℝ} (hs : 0<s) (hT : s≤T)
    {e : ℝ} (he : 0<e) :
    ∃ (m : ℕ) (f : Option (Fin m) → spatialCore d)
      (c : Option (Fin m) → ℝ → ℝ),
      (∀ j,ContDiff ℝ ∞ (c j)) ∧
      let F := fun t => ∑ j,c j t • (f j).val
      let D := fun t => ∑ j,deriv (c j) t • (f j).val
      (∀ t∈Icc s T,
        ‖normalized d (d+2) (F t)-(q t).val‖≤e*(1+3*(T-s))) ∧
      ∀ t∈Icc s T,
        ‖normalized d (d+2) (D t)-(dq t).val‖≤3*e := by
  let S := spectralCore d (d+2)
  have dense (u : Sol d) (eps : ℝ) (hp : 0<eps) :
      ∃ z:S,‖(z:Spectrum d)-u.val‖≤eps := by
    obtain ⟨z,hz,hnear⟩ := Metric.mem_closure_iff.mp
      (native_weighted_dense d (d+2) hd u) eps hp
    exact ⟨⟨z,hz⟩,(by simpa only [dist_eq_norm,norm_sub_rev] using hnear.le)⟩
  have sub : Icc s T ⊆ Ioi 0 := fun _ h => hs.trans_le h.1
  obtain ⟨m,z0,z,w,hw,hval,hrate⟩ :=
    O3TimeFiniteRank.finite_rank_C1 S hT (fun t => (q t).val)
      (fun t => (dq t).val) (fun t ht => reg.derivative t (sub ht))
      (reg.continuousRate.mono sub)
      (dense (q s)) (fun t _ => dense (dq t)) he
  let a : Option (Fin m) → S := fun j => j.elim z0 z
  have lift (j : Option (Fin m)) :
      ∃ f : spatialCore d,normalized d (d+2) f.val=(a j).val := by
    obtain ⟨f,hf,eq⟩ := (a j).property
    exact ⟨⟨f,hf⟩,eq⟩
  choose f hf using lift
  let c : Option (Fin m) → ℝ → ℝ := fun j => j.elim (fun _ => 1) w
  have hc (j : Option (Fin m)) : ContDiff ℝ ∞ (c j) := by
    cases j with
    | none => exact contDiff_const
    | some j => exact hw j
  let G (t : ℝ) := z0.val+∑ j : Fin m,w j t • (z j).val
  have eq (t : ℝ) : normalized d (d+2) (∑ j,c j t • (f j).val)=G t := by
    rw [map_sum]
    simp_rw [map_smul,hf]
    simp [Fintype.sum_option,c,a,G]
  have derivG (t : ℝ) : HasDerivAt G
      (∑ j : Fin m,deriv (w j) t • (z j).val) t := by
    apply HasDerivAt.const_add
    exact HasDerivAt.fun_sum fun j _ =>
      ((hw j).differentiable (by simp) t).hasDerivAt.smul_const (z j).val
  have eqD (t : ℝ) :
      normalized d (d+2) (∑ j,deriv (c j) t • (f j).val)=deriv G t := by
    rw [map_sum,(derivG t).deriv]
    simp_rw [map_smul,hf]
    simp [Fintype.sum_option,c,a]
  refine ⟨m,f,c,hc,?_,?_⟩
  · intro t ht; rw [eq]; exact hval t ht
  · intro t ht; rw [eqD]; exact hrate t ht

#check @decoded_dx
#check @decoded_slice
#check @rank_lift
end
end AttackOnStokes.Bridges.O3DecodedJetTrajectory
