import Spine.Bridges.O2PeriodicShellAdmission
import Spine.Bridges.O2PeriodicExponentialDecay

/-!
# O2: unconditional unweighted signed shell budget

The original kinetic defect inequality pays the sum of all positive
integrated shell injections; the rate-weighted kinetic energy pays
the sum of all negative injections. Disjoint shell unions spend the
physical energy only once. This gives absolute summability of the
integrated signed injection sequence in every finite dimension.

The geometric critical weight is controlled on a finite prefix,
uniformly over paths. No estimate for its infinite weighted tail
is asserted. All results here are uncompiled source candidates.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicUnweightedShellBudget

open MeasureTheory Set Filter
open scoped ENNReal Interval BigOperators ContDiff
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicGradientReadout
open O2PeriodicKineticDefect O2PeriodicExponentialDecay
open O2PeriodicWindowBalance O2PeriodicLateWindow O2PeriodicShellInjection

noncomputable section

variable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}

def shellRate (p : LHPath (periodic d) ν a) (q : ℕ) (S : ℝ) (n : ℕ) : ℝ :=
  ∫ t in window S,rate q S t*finiteSq d 0 (shell d n) (p.1 t)

theorem rate_integral_one (q : ℕ) (S : ℝ) :
    (∫ t in window S,rate q S t)=1 := by
  have hs : S ≤ S+1 := by linarith
  have hw : ContDiff ℝ 1 (weight q S) := by
    unfold weight momentWeight
    fun_prop
  have H := hw.contDiffOn.absolutelyContinuousOnInterval
    (a:=S) (b:=S+1)
  have he := H.integral_deriv_eq_sub
  have eq : deriv (weight q S)=rate q S :=
    funext (fun t => (weight_derivative q S t).deriv)
  rw [eq,weight_left,weight_right,sub_zero,
    intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc] at he
  exact he

theorem finite_gradient_ae (p : LHPath (periodic d) ν a)
    (F : Finset (Lattice d)) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      finiteSq d 2 F (p.1 t) ≤ dissip (periodic d) p.2.grad t := by
  filter_upwards [native_gradient_readout d ν a p] with t ht
  obtain ⟨g,same,G⟩ := ht
  have H := gradient_bessel d (p.1 t) g G F
  rw [gradient_norm_readout g (p.2.grad t) same] at H
  exact H

private theorem rate_nonneg_window (q : ℕ) {S t : ℝ} (ht : t ∈ window S) :
    0 ≤ rate q S t :=
  rate_nonneg q ht.1

private theorem weight_nonneg_window (q : ℕ) {S t : ℝ} (ht : t ∈ window S) :
    0 ≤ weight q S t := by
  unfold weight momentWeight
  exact pow_nonneg (div_nonneg (sub_nonneg.mpr ht.1) zero_le_one) _

/-- On each shell, positive and negative signed injections are paid
by the terminal plus viscous energy and the rate energy respectively. -/
theorem shell_sign_bounds (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q n : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    max 0 (shellJ p q S n) ≤
      finiteSq d 0 (shell d n) (p.1 (S+1))+2*ν*shellV p q S n ∧
    max 0 (-shellJ p q S n) ≤ shellRate p q S n := by
  have B := shell_balance p hν q n hS
  change finiteSq d 0 (shell d n) (p.1 (S+1))+2*ν*shellV p q S n =
    shellRate p q S n+shellJ p q S n at B
  have hR : 0 ≤ shellRate p q S n := by
    unfold shellRate
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht
    exact mul_nonneg (rate_nonneg_window q ht)
      (finiteSq_nonneg d 0 (shell d n) (p.1 t))
  have hE := finiteSq_nonneg d 0 (shell d n) (p.1 (S+1))
  have hV := shellV_nonneg p q n S
  have hL : 0 ≤ finiteSq d 0 (shell d n) (p.1 (S+1))+2*ν*shellV p q S n :=
    add_nonneg hE (mul_nonneg (by positivity) hV)
  exact ⟨max_le hL (by linarith only [B,hR]),
    max_le hR (by linarith only [B,hL])⟩

/-- The nonnegative physical energy quantities bound the sums over
any finite collection of disjoint shells. -/
theorem finite_shell_sign_budget (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) (I : Finset ℕ) {S κ : ℝ} (hS : 0 ≤ S)
    (kinetic : ∀ t ∈ window S,‖p.1 t‖^2 ≤ κ) :
    (∑ n ∈ I,max 0 (shellJ p q S n)) ≤ κ ∧
    (∑ n ∈ I,max 0 (-shellJ p q S n)) ≤ κ := by
  classical
  let F := I.biUnion (shell d)
  let e (t : ℝ) := ‖p.1 t‖^2
  let g := dissip (periodic d) p.2.grad
  have hs : S ≤ S+1 := by linarith
  have sub : window S ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1
  have sub' : window S ⊆ Icc (0:ℝ) (S+1) := fun _ h => ⟨hS.trans h.1,h.2⟩
  have disj : Set.PairwiseDisjoint (↑I : Set ℕ) (shell d) :=
    fun i _ j _ hij => shell_disjoint d hij
  have eq (m : ℕ) (t : ℝ) :
      finiteSq d m F (p.1 t)=∑ n ∈ I,finiteSq d m (shell d n) (p.1 t) := by
    unfold F finiteSq
    exact Finset.sum_biUnion disj
  have hw (G : Finset (Lattice d)) :
      IntegrableOn (fun t => weight q S t*finiteSq d 2 G (p.1 t)) (window S) :=
    ((weight_continuous q S).continuousOn.mul
      ((finiteSq_continuous p 2 G).mono sub)).integrableOn_Icc
  have hr (G : Finset (Lattice d)) :
      IntegrableOn (fun t => rate q S t*finiteSq d 0 G (p.1 t)) (window S) :=
    ((rate_continuous q S).continuousOn.mul
      ((finiteSq_continuous p 0 G).mono sub)).integrableOn_Icc
  have hgi := (p.2.finiteDissipation (S+1) (by linarith)).mono_set sub'
  have hei := kinetic_integrable p hν hS
  have hG : IntegrableOn (fun t => weight q S t*g t) (window S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 hgi).continuousOn_mul
        (weight_continuous q S).continuousOn)
  have hE : IntegrableOn (fun t => rate q S t*e t) (window S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 hei).continuousOn_mul
        (rate_continuous q S).continuousOn)
  have hrate : IntegrableOn (rate q S) (window S) :=
    (rate_continuous q S).continuousOn.integrableOn_Icc
  have hcap : (∫ t in window S,rate q S t*e t) ≤ κ := by
    have H := integral_mono_ae hE (hrate.mul_const κ) (show
        ∀ᵐ t ∂volume.restrict (window S),rate q S t*e t ≤ rate q S t*κ from by
          filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
            with t ht
          exact mul_le_mul_of_nonneg_left (kinetic t ht) (rate_nonneg_window q ht))
    rw [integral_mul_const,rate_integral_one,one_mul] at H
    exact H
  have hV : (∑ n ∈ I,shellV p q S n) ≤ ∫ t in window S,weight q S t*g t := by
    unfold shellV
    rw [← integral_finsetSum I (fun n _ => hw (shell d n))]
    simp_rw [← Finset.mul_sum,← eq]
    apply integral_mono_ae (hw F) hG
    filter_upwards [(finite_gradient_ae p F).filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl)),
      ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht htI
    exact mul_le_mul_of_nonneg_left ht (weight_nonneg_window q htI)
  have hR : (∑ n ∈ I,shellRate p q S n) ≤ ∫ t in window S,rate q S t*e t := by
    unfold shellRate
    rw [← integral_finsetSum I (fun n _ => hr (shell d n))]
    simp_rw [← Finset.mul_sum,← eq]
    apply integral_mono_ae (hr F) hE
    filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht
    exact mul_le_mul_of_nonneg_left (native_bessel d (p.1 t) F) (rate_nonneg_window q ht)
  have hEnd : (∑ n ∈ I,finiteSq d 0 (shell d n) (p.1 (S+1))) ≤ e (S+1) := by
    rw [← eq]
    exact native_bessel d (p.1 (S+1)) F
  have hdef := kineticDefect_nonneg p hν q hS
  change 0 ≤ (∫ t in window S,rate q S t*e t)-e (S+1)-
    2*ν*(∫ t in window S,weight q S t*g t) at hdef
  constructor
  · have H := Finset.sum_le_sum (s:=I) (fun n _ => (shell_sign_bounds p hν q n hS).1)
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at H
    have K := mul_le_mul_of_nonneg_left hV (show 0 ≤ 2*ν by positivity)
    linarith only [H,hEnd,K,hdef,hcap]
  · exact (Finset.sum_le_sum (fun n _ => (shell_sign_bounds p hν q n hS).2)).trans
      (hR.trans hcap)

/-- Absolute summability with an explicit unweighted bound. This is
a bound for time-integrated signed shell injections, not instantaneous
absolute triadic transfer. -/
theorem unweighted_shell_abs (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) {S κ : ℝ} (hS : 0 ≤ S)
    (kinetic : ∀ t ∈ window S,‖p.1 t‖^2 ≤ κ) :
    Summable (fun n => |shellJ p q S n|) ∧ (∑' n,|shellJ p q S n|) ≤ 2*κ := by
  have H (I : Finset ℕ) : (∑ n ∈ I,|shellJ p q S n|) ≤ 2*κ := by
    have eq (x : ℝ) : |x|=max 0 x+max 0 (-x) := by
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx,max_eq_right hx,max_eq_left (neg_nonpos.mpr hx),add_zero]
      · have hy := le_of_not_ge hx
        rw [abs_of_nonpos hy,max_eq_left hy,max_eq_right (neg_nonneg.mpr hy),zero_add]
    simp_rw [eq,Finset.sum_add_distrib]
    obtain ⟨hp,hm⟩ := finite_shell_sign_budget p hν q I hS kinetic
    linarith only [hp,hm]
  have hs : Summable (fun n => |shellJ p q S n|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) H
  exact ⟨hs,hasSum_le_of_sum_le hs.hasSum H⟩

theorem exponential_shell_budget (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    Summable (fun n => |shellJ p q S n|) ∧
      (∑' n,|shellJ p q S n|) ≤ 2*(‖a‖^2*Real.exp (-(2*ν*S))) := by
  apply unweighted_shell_abs p hν q hS
  intro t ht
  apply (path_kinetic_exponential p hν (hS.trans ht.1)).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ‖a‖)
  apply Real.exp_le_exp.mpr
  have H := mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ 2*ν by positivity)
  linarith only [H]

/-- Uniform finite prefix budget, with an explicit time/frequency
tradeoff. The quantifiers do not pass to the unbounded prefix. -/
theorem moving_prefix_budget (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q N : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    (∑ n ∈ Finset.range (N+1),scale q n*max 0 (shellJ p q S n)) ≤
      scale q N*(‖a‖^2*Real.exp (-(2*ν*S))) := by
  let κ := ‖a‖^2*Real.exp (-(2*ν*S))
  have kin : ∀ t ∈ window S,‖p.1 t‖^2 ≤ κ := by
    intro t ht
    apply (path_kinetic_exponential p hν (hS.trans ht.1)).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ‖a‖)
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ 2*ν by positivity)
    linarith only [H]
  have H := (finite_shell_sign_budget p hν q (Finset.range (N+1)) hS kin).1
  calc
    _ ≤ ∑ n ∈ Finset.range (N+1),scale q N*max 0 (shellJ p q S n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : n ≤ N := by have H := Finset.mem_range.mp hn; omega
      apply mul_le_mul_of_nonneg_right _ (le_max_left _ _)
      unfold scale
      exact pow_le_pow_left₀ (radius_pos n).le (radius_mono hn') _
    _ = scale q N*(∑ n ∈ Finset.range (N+1),max 0 (shellJ p q S n)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left H (by unfold scale; positivity)

#check @finite_shell_sign_budget
#check @exponential_shell_budget
#check @moving_prefix_budget

end
end AttackOnStokes.Bridges.O2PeriodicUnweightedShellBudget
