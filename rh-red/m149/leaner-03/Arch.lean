import GammaStep
import Spectrum
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace M149.Anchored
open MeasureTheory Real GPArithmetic.M40.RR Set DirichletCharacter
open scoped Classical
open M149Samples UniversalRR TheEndOfRH
open Secondgen.Admission.OddURH.GrandReadout

open Filter
open scoped Topology

def poles (s : ℝ) := 1/s + 1/(s-1)
def gammaPart (e o s : ℝ) := e * gam s + o * gam (s+1)
def arch (q : ℕ) [NeZero q] (s : ℝ) : ℝ :=
  poles s + conductorTotal q / 2 + gammaPart (evens q) (odds q) s

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem gamma_factor (s : ℝ) (hs : 1 < s) :
    DifferentiableAt ℂ (gammaFactor χ) (s:ℂ) ∧
    (logDeriv (gammaFactor χ) (s:ℂ)).re = gam s + oddBit χ * (gam (s+1)-gam s) := by
  rcases χ.even_or_odd with h|h
  · rw [show gammaFactor χ = Complex.Gammaℝ from funext h.gammaFactor_def]
    exact ⟨gamma_diff (by simpa using zero_lt_one.trans hs),by simp [oddBit,h,gam]⟩
  · rw [show gammaFactor χ = fun z => Complex.Gammaℝ (z+1) from funext h.gammaFactor_def]
    have hp : 0 < ((s:ℂ)+1).re := by simp;linarith
    constructor
    · exact (gamma_diff hp).comp (s:ℂ) (differentiableAt_id.add_const 1)
    · rw [logDeriv_apply,deriv_comp_add_const]
      simp [gam,logDeriv_apply,oddBit,h.not_even]

theorem xi_factor (s : ℝ) (hs : 1 < s) :
    DifferentiableAt ℂ Xi.factor (s:ℂ) ∧
    (logDeriv Xi.factor (s:ℂ)).re = poles s + gam s := by
  let z := (s:ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hp : z-1 ≠ 0 := sub_ne_zero.mpr (by intro h; have := congrArg Complex.re h; simp [z] at this;linarith)
  have hr : 0 < z.re := by simp [z];linarith
  have ha := gamma_diff hr
  have hb : HasDerivAt (fun z : ℂ => z - 1) 1 z := (hasDerivAt_id' z).sub_const _
  have hd : DifferentiableAt ℂ (fun z : ℂ => (1/2:ℂ)*z) z :=
    by fun_prop
  have hu : (1/2:ℂ) ≠ 0 := by norm_num
  have he := hd.mul hb.differentiableAt
  constructor
  · exact he.mul ha
  · change (logDeriv (fun z => 1/2*z*(z-1)*Complex.Gammaℝ z) z).re = _
    rw [logDeriv_mul (f := fun z : ℂ => 1/2*z*(z-1)) (g := Complex.Gammaℝ)
      z (mul_ne_zero (mul_ne_zero hu hz) hp) (Complex.Gammaℝ_ne_zero_of_re_pos hr) he ha,
      logDeriv_mul (f := fun z : ℂ => 1/2*z) (g := fun z => z-1)
      z (mul_ne_zero hu hz) hp hd hb.differentiableAt,
      logDeriv_const_mul (f := fun z : ℂ => z) z _ hu,logDeriv_id',
      logDeriv_apply (fun z : ℂ => z-1), hb.deriv]
    rw [show z-1 = ((s-1:ℝ):ℂ) by simp [z]]
    rw [one_div (↑(s - 1) : ℂ),← Complex.ofReal_inv]
    rw [Complex.add_re,Complex.add_re,Complex.ofReal_re]
    simp [poles,gam,z,logDeriv_apply]

theorem arch_char (hp : χ.IsPrimitive) (s : ℝ) (hs : 1 < s) :
    DifferentiableAt ℂ (Primitive.factor χ) (s:ℂ) ∧
    (logDeriv (Primitive.factor χ) (s:ℂ)).re =
      (if χ = 1 then poles s else 0) + log N / 2 + gam s +
        oddBit χ * (gam (s+1)-gam s) := by
  by_cases h : χ = 1
  · subst χ
    have hn := (DirichletCharacter.isPrimitive_def _).mp hp
    rw [DirichletCharacter.conductor_one] at hn
    subst N
    have he : (1:DirichletCharacter ℂ 1).Even := by
      unfold DirichletCharacter.Even
      rw [Subsingleton.elim (-1:ZMod 1) 1,map_one]
    rw [show Primitive.factor (1 : DirichletCharacter ℂ 1) = Xi.factor by
      funext z; simp [Primitive.factor]]
    simpa [oddBit,he] using xi_factor s hs
  have hn := NeZero.ne (N:ℂ)
  have hc : HasDerivAt (fun z : ℂ => z/2) (1/2) (s:ℂ) := (hasDerivAt_id' _).div_const _
  have hx := hc.const_cpow (.inl hn)
  have hg := gamma_factor χ s hs
  have hh : 0 < (s:ℂ).re := by simp;linarith
  have hne : gammaFactor χ (s:ℂ) ≠ 0 := by
    rcases χ.even_or_odd with he|ho
    · rw [he.gammaFactor_def];exact Complex.Gammaℝ_ne_zero_of_re_pos hh
    · rw [ho.gammaFactor_def];apply Complex.Gammaℝ_ne_zero_of_re_pos;simp;linarith
  rw [show Primitive.factor χ = fun z : ℂ => (N:ℂ)^(z/2) * gammaFactor χ z by
    funext z; simp [Primitive.factor,h],if_neg h]
  refine ⟨hx.differentiableAt.mul hg.1, ?_⟩
  rw [logDeriv_mul (f := fun z : ℂ => (N:ℂ)^(z/2)) (g := gammaFactor χ)
    (s:ℂ) (Complex.cpow_ne_zero_iff.mpr (.inl hn)) hne hx.differentiableAt hg.1,
    logpow hn hc,Complex.add_re,hg.2]
  rw [show Complex.log N = (Real.log N : ℝ) by rw [Complex.ofReal_log (by positivity)]; simp]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  norm_num
  ring

theorem xi_eq (hp : χ.IsPrimitive) (s : ℝ) (hs : 1 < s) :
    (logDeriv (LanglandsAssembly.AHVRPNTSharpCutoff.completion χ) (s:ℂ)).re =
      (if χ = 1 then poles s else 0) + log N / 2 + gam s +
        oddBit χ * (gam (s+1)-gam s) + slope χ s := by
  have hr : 1 < (s:ℂ).re := hs
  have hn : (s:ℂ) ≠ 1 := fun e => by rw [e,Complex.one_re] at hr;exact lt_irrefl _ hr
  have he : LanglandsAssembly.AHVRPNTSharpCutoff.completion χ =ᶠ[𝓝 (s:ℂ)]
      fun z => Primitive.factor χ z * LFunction χ z := by
    filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hr] with z hz
    exact (Primitive.product χ hp z hz).2
  rw [(logDeriv_congr_nhds he).eq_of_nhds,
    logDeriv_mul (f := Primitive.factor χ) (g := LFunction χ) _
      (Primitive.product χ hp _ hr).1 (χ.LFunction_ne_zero_of_one_le_re (.inr hn) hr.le)
      (arch_char χ hp s hs).1 (χ.differentiableAt_LFunction _ (.inl hn)),
    Complex.add_re,(arch_char χ hp s hs).2]
  rfl

variable {q : ℕ} [NeZero q]
theorem producer_char (χ : DirichletCharacter ℂ q) (s : ℝ) (hs : 1 < s) :
    producer (inducing χ) (s-1/2) =
      (if χ = 1 then poles s else 0) + log χ.conductor / 2 + gam s +
        oddBit χ * (gam (s+1)-gam s) +
        @slope χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s := by
  let d := inducing χ
  have ha : 1/2 < s-1/2 := by linarith
  have he : (centeredData d).rrFull (s-1/2) = producer d (s-1/2) :=
    (Primitive.object d 0).rr_prime_eq _ ha
  rw [← he,full_eq_xi,show (1/2:ℂ)+((s-1/2:ℝ):ℂ) = (s:ℂ) by push_cast; ring]
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hz := xi_eq χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs
  simp only [induced_trivial,oddBit,induced_parity] at hz ⊢
  exact hz

theorem level_arch (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q] {s : ℝ} (hs : 1 < s) :
    level q s = arch q s + totalSlope q s := by
  rw [level_eq h q hs]
  simp_rw [fun χ : DirichletCharacter ℂ q => producer_char χ s hs]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.sum_div,Finset.sum_const,Finset.card_univ,total_chars,nsmul_eq_mul,← Finset.sum_mul]
  unfold arch gammaPart evens odds conductorTotal totalSlope
  ring

theorem arch_anchor (hq : 2 ≤ q) :
    2 * arch q 2 = 3 + conductorTotal q - q.totient * gammaMean q := by
  have hp := parity hq
  unfold arch poles gammaPart evens gammaMean
  rw [show (2:ℝ)+1=3 by norm_num]
  by_cases hh : q = 2
  · rw [if_pos hh] at hp ⊢
    have hz : odds q = 0 := by linarith
    rw [hz]
    linarith only [congrArg (fun z : ℝ => (q.totient:ℝ)*z) gam_anchor]
  · rw [if_neg hh] at hp ⊢
    linarith only [congrArg (fun z : ℝ => ((q.totient:ℝ) - odds q)*z) gam_anchor,
      congrArg (fun z : ℝ => odds q*z) gam_odd,congrArg (fun z : ℝ => z*(1-log 2)) hp]

theorem arch_difference {s : ℝ} (hs : 0 < s) :
    (arch q (s+2) - poles (s+2)) - (arch q s - poles s) =
      evens q / s + odds q / (s+1) := by
  unfold arch gammaPart
  rw [show s + 2 + 1 = s + 1 + 2 by ring,gam_step hs,gam_step (show 0 < s+1 by linarith)]
  ring
theorem anchor_bounds (h : DirichletLZerosOnLine) (hq : 2 ≤ q) :
    (0 ≤ 2*arch q 2 ∧ 2*arch q 2 ≤ 3+q.totient*log q) ∧
    (0 ≤ level q 2 ∧ 2*level q 2 ≤ 2*arch q 2 ∧ 2*level q 2 ≤ q.totient * zeroCost q) := by
  have he : level q 2 = arch q 2 + primitiveSlope q := by
    rw [level_arch h q (by norm_num : (1:ℝ) < 2)]
    simp [totalSlope,slope,primitiveSlope]
  have hv : 0 ≤ level q 2 :=
    hasSum_le (term_pos (by norm_num : (1:ℝ) ≤ 2)) hasSum_zero (term_sum h q (by norm_num))
  have hs : primitiveSlope q ≤ 0 := primitiveSlope_nonpos q
  have ha := arch_anchor hq
  have hc : 0 ≤ gammaMean q := by
    unfold gammaMean
    split <;> linarith [characterEstimates.gamma, Real.log_two_gt_d9]
  have hl := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
  have ht := conductorTotal_le q
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) q.totient) hc
  refine ⟨⟨by linarith, by linarith⟩,hv,by linarith,?_⟩
  linarith only [he,ha,hadamardTotal_le characterEstimates hq]
#print axioms level_arch
#print axioms anchor_bounds
end M149.Anchored
end
