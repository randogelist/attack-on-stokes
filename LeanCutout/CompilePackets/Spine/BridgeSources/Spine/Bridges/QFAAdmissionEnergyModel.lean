import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # O1/M3: dynamic energy-only obstruction

This is a scalar spectral packet budget, NOT an NSE weak solution.
It strengthens the static high-frequency obstruction by realizing the
exact time-dependent energy equality with a constant critical charge
in the high packet. The genuine momentum equation is not imposed.

Physical on-paper realization:
Let m=d-4>0. Choose real divergence-free Schwartz packets l and b,
with compact Fourier support in disjoint annuli. Normalize ||l||_2=1,
put kappa=||grad l||_2^2. For a sufficiently large initial dilation
lambda0, put b0(x)=lambda0*b(lambda0*x), H=||b0||_2^2 and
G=||grad b0||_2^2, so G>2*kappa*H, with the high Fourier support
outside twice the low radius. Dilation exp(k*t) of b0 gives kinetic
H*exp(-q*t), dissipation G*exp(-p*t), and invariant critical charge.
The physical field sqrt(lowEnergy(t))*l + exp(k*t)*b0(exp(k*t)*x)
has orthogonal Fourier supports, hence exactly the scalar budget below.
All energy identities between nonnegative times are exact. Both energies
tend to zero, while the high critical charge stays positive.

The separated physical packets cannot satisfy the NSE momentum equation:
testing with the high packet leaves only the strain coupling
-<h,(h dot grad)l_t>, since the low-low product has support below the
high packet and the two transport terms cancel. Thus the high energy
must obey H_high'/2+nu*G_high <= ||grad l_t||_infty*H_high.
For this model G_high/H_high grows exponentially, while the low strain
decays. The required inequality fails for large time.

The Lean statements here concern the explicit scalar budget and dilation
identity. The physical packet realization and the momentum exclusion
above are on-paper arguments, not additional Lean-verified declarations.
No native compilation, final audit, or O1 closure is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionEnergyModel

open MeasureTheory
open scoped Interval
noncomputable section

structure Parameters where
  m : ℕ
  m_pos : 0 < m
  nu : ℝ
  nu_pos : 0 < nu
  kappa : ℝ
  kappa_pos : 0 < kappa
  H : ℝ
  H_pos : 0 < H
  G : ℝ
  separation : 2*kappa*H < G

namespace Parameters

variable (P : Parameters)

def p : ℝ := 4*P.nu*P.kappa
def k : ℝ := P.p / (P.m:ℝ)
def q : ℝ := ((P.m+2:ℕ):ℝ)*P.k
def A : ℝ := P.G/P.kappa
def B : ℝ := P.q*P.H/(P.q-2*P.nu*P.kappa)

def highEnergy (t : ℝ) : ℝ := P.H*Real.exp (-P.q*t)
def highDissipation (t : ℝ) : ℝ := P.G*Real.exp (-P.p*t)
def lowEnergy (t : ℝ) : ℝ :=
  P.A*Real.exp (-P.p*t)-P.B*Real.exp (-P.q*t)
def energy (t : ℝ) : ℝ := P.lowEnergy t+P.highEnergy t
def dissipation (t : ℝ) : ℝ := P.kappa*P.lowEnergy t+P.highDissipation t
def dilation (t : ℝ) : ℝ := Real.exp (P.k*t)

theorem p_pos : 0 < P.p := by
  unfold p
  exact mul_pos (mul_pos (by norm_num) P.nu_pos) P.kappa_pos

theorem k_pos : 0 < P.k := by
  have hm : 0 < (P.m:ℝ) := by exact_mod_cast P.m_pos
  exact div_pos P.p_pos hm

theorem q_eq : P.q = P.p+2*P.k := by
  have hm : (P.m:ℝ) ≠ 0 := by exact_mod_cast P.m_pos.ne'
  have he : (P.m:ℝ)*P.k=P.p := by
    unfold k
    field_simp [hm] <;> ring
  unfold q
  push_cast
  rw [add_mul,he]

theorem p_le_q : P.p ≤ P.q := by
  rw [P.q_eq]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) P.k_pos.le)

theorem q_pos : 0 < P.q := P.p_pos.trans_le P.p_le_q

theorem denominator_pos : 0 < P.q-2*P.nu*P.kappa := by
  have hp := P.p_le_q
  change 4*P.nu*P.kappa ≤ P.q at hp
  nlinarith only [hp,mul_pos P.nu_pos P.kappa_pos]

theorem G_pos : 0 < P.G :=
  (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) P.kappa_pos) P.H_pos).trans P.separation

theorem A_gt : 2*P.H < P.A := by
  unfold A
  apply (lt_div_iff₀ P.kappa_pos).mpr
  calc
    2*P.H*P.kappa = 2*P.kappa*P.H := by ring
    _ < P.G := P.separation

theorem B_nonneg : 0 ≤ P.B :=
  div_nonneg (mul_nonneg P.q_pos.le P.H_pos.le) P.denominator_pos.le

theorem B_le : P.B ≤ 2*P.H := by
  unfold B
  apply (div_le_iff₀ P.denominator_pos).mpr
  have hp := P.p_le_q
  change 4*P.nu*P.kappa ≤ P.q at hp
  nlinarith only [mul_nonneg P.H_pos.le (sub_nonneg.mpr hp)]

theorem low_positive {t : ℝ} (ht : 0 ≤ t) : 0 < P.lowEnergy t := by
  have hExp : Real.exp (-P.q*t) ≤ Real.exp (-P.p*t) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg ht (sub_nonneg.mpr P.p_le_q)]
  have hAB : P.B < P.A := P.B_le.trans_lt P.A_gt
  unfold lowEnergy
  apply sub_pos.mpr
  exact (mul_le_mul_of_nonneg_left hExp P.B_nonneg).trans_lt
    (mul_lt_mul_of_pos_right hAB (Real.exp_pos _))

theorem energy_positive {t : ℝ} (ht : 0 ≤ t) : 0 < P.energy t := by
  exact add_pos (P.low_positive ht) (mul_pos P.H_pos (Real.exp_pos _))

theorem dissipation_positive {t : ℝ} (ht : 0 ≤ t) : 0 < P.dissipation t := by
  exact add_pos (mul_pos P.kappa_pos (P.low_positive ht))
    (mul_pos P.G_pos (Real.exp_pos _))

private theorem kappa_A : P.kappa*P.A = P.G := by
  unfold A
  field_simp [P.kappa_pos.ne'] <;> ring

private theorem A_p : P.A*P.p = 4*P.nu*P.G := by
  unfold A p
  field_simp [P.kappa_pos.ne'] <;> ring

private theorem B_q : P.B*P.q = P.q*P.H+2*P.nu*P.kappa*P.B := by
  have h : P.B*(P.q-2*P.nu*P.kappa)=P.q*P.H := by
    unfold B
    exact div_mul_cancel₀ _ P.denominator_pos.ne'
  nlinarith only [h]

private theorem dissipation_formula (t : ℝ) :
    P.dissipation t =
      2*P.G*Real.exp (-P.p*t)-P.kappa*P.B*Real.exp (-P.q*t) := by
  unfold dissipation lowEnergy highDissipation
  calc
    _ = (P.kappa*P.A+P.G)*Real.exp (-P.p*t)-
          P.kappa*P.B*Real.exp (-P.q*t) := by ring
    _ = _ := by rw [P.kappa_A]; ring

/-- Exact differential energy equality for this scalar packet budget. -/
theorem energy_derivative (t : ℝ) :
    HasDerivAt P.energy (-(2*P.nu)*P.dissipation t) t := by
  have hd (r : ℝ) :
      HasDerivAt (fun s : ℝ => Real.exp (-r*s)) ((-r)*Real.exp (-r*t)) t := by
    convert (Real.hasDerivAt_exp (-r*t)).comp t
      (hasDerivAt_const_mul (-r)) using 1 <;> ring
  have h := (((hd P.p).const_mul P.A).sub
      ((hd P.q).const_mul P.B)).add ((hd P.q).const_mul P.H)
  change HasDerivAt P.energy
    (P.A*((-P.p)*Real.exp (-P.p*t))-
     P.B*((-P.q)*Real.exp (-P.q*t))+
     P.H*((-P.q)*Real.exp (-P.q*t))) t at h
  have he :
      P.A*((-P.p)*Real.exp (-P.p*t))-
      P.B*((-P.q)*Real.exp (-P.q*t))+
      P.H*((-P.q)*Real.exp (-P.q*t)) = -(2*P.nu)*P.dissipation t := by
    rw [P.dissipation_formula]
    calc
      _ = -(P.A*P.p)*Real.exp (-P.p*t)+
          (P.B*P.q-P.H*P.q)*Real.exp (-P.q*t) := by ring
      _ = _ := by rw [P.A_p,P.B_q]; ring
  rwa [he] at h

/-- The budget satisfies the exact integrated energy law on every
finite interval, not merely an inequality from time zero. -/
theorem energy_identity (s t : ℝ) :
    P.energy t+2*P.nu*(∫ r in s..t, P.dissipation r) = P.energy s := by
  have hc : Continuous (fun r : ℝ => -(2*P.nu)*P.dissipation r) := by
    unfold dissipation lowEnergy highDissipation
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=s) (b:=t) (fun r _ => P.energy_derivative r) hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at h
  linarith only [h]

/-- The critical squared Sobolev charge of the high packet is invariant
under its increasing dilation. Multiply this identity by the fixed
initial spectral shape factor to obtain the actual physical moment. -/
theorem critical_invariance (t : ℝ) :
    (P.dilation t)^(P.m+2)*P.highEnergy t = P.H := by
  unfold dilation highEnergy
  rw [← Real.exp_nat_mul]
  have he : ((P.m+2:ℕ):ℝ)*(P.k*t)=P.q*t := by unfold q; ring
  rw [he]
  calc
    _ = P.H*(Real.exp (P.q*t)*Real.exp (-P.q*t)) := by ring
    _ = P.H := by
      rw [← Real.exp_add,show P.q*t+(-P.q*t)=0 by ring,Real.exp_zero,mul_one]

end Parameters

#check @Parameters.low_positive
#check @Parameters.energy_derivative
#check @Parameters.energy_identity
#check @Parameters.critical_invariance

end
end AttackOnStokes.Bridges.QFAAdmissionEnergyModel
