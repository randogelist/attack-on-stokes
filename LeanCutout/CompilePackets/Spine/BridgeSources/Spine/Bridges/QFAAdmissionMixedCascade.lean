import Spine.Bridges.QFAAdmissionSignedCascade

/-!
# O1/M3: Euclidean capped mixed work, retaining the kinetic defect

Cross-inference from O2_PERIODIC_CAPPED_HIGH_HIGH_HIGH. In the
Euclidean problem there is no positive lattice frequency gap.
Use an inhomogeneous cap solely in the intermediate energy estimate:

  m=d-4>0, rho=2*pi*|xi|,
  b_L(rho)=min((1+rho)^m,(1+L)^m), c_L=(1+L)^m,
  B_L=b_L(D), A_L=c_L I-B_L.

A_L is supported in rho<=L. B_L is bounded, nonnegative, and
its dissipative charge increases to
  integral rho^2*(1+rho)^m*|uhat|^2 >= wholeSq d (d-2) u.
No critical initial membership is needed.

ON-PAPER PHYSICAL BRIDGE (native formal calibration still open).
For a fixed physical path let E=||u||_2^2, G=||grad u||_2^2.
On I=[S,S+1], w=(t-S)^(m+1), define
  A=int_I w' E - E(S+1) - 2*nu int_I w G >= 0.
The sign follows by integrating the native laterEnergy inequality
from a.e. r in I to S+1 against w'(r), then Tonelli. The finite-band
Hilbert momentum identity tested with A_L u gives, by subtraction,
  M_L(S+1)+2*nu int_I w D_L+c_L A
    = int_I w' M_L + int_I w W_L,
where M_L=<B_L u,u>, D_L=<B_L grad u,grad u>,
and W_L=2 B(u,u,A_L u), B(a,b,c)=int (a.grad)b . c.
The work is defined in divergence form when the test is band-limited.
This identity does not assume equality for the full weak kinetic energy.

The pointwise inhomogeneous temporal absorption below yields
  w' M_L <= nu*w D_L + B E,
  B=(m+1)*(1+sqrt((m+1)/nu))^m.
In addition M_L <= D_L+2^m E, with no spectral-gap premise.

MIXED WORK (on paper, a.e. H1 slices).
Let v=P_{rho<=K}u, h=u-v, K>=1. Write
  J_K=int_{rho<=K}|uhat|, c=(1+K)^(m/2).
All trilinear terms containing v are integrable: v and its spatial
derivatives are bounded, u and h lie in H1. Also B_L preserves H1
for finite L. The skew identities B(v,u,u)=0 and
B(h,v,u)+B(h,h,v)=0 are legitimate on these slices. Use them only
for mixed work, never for the all-high cubic energy pairing.
Then
  W_L = Mixed + High,
  Mixed=-2 B(v,u,B_L u)-2 B(h,v,B_L u)-2 B(h,h,B_L v),
  High=2 B(h,h,A_L h).
The all-high test A_L h is genuinely band-limited.

The elementary shift inequality below gives
  b_L(rho(xi+zeta)) <= (1+rho(zeta))^m b_L(rho(xi)).
Young/Minkowski on the continuous Fourier integral gives
  ||B_L^(1/2)(v.grad u)||_2 <= c J_K sqrt(D_L),
  ||B_L^(1/2)(h.grad v)||_2 <= K c J_K sqrt(M_L).
The second bound uses the low differentiated mode zeta for the
shift of h and ||B_L^(1/2)h||_2<=sqrt(M_L).
The third mixed term obeys, by skew symmetry,
  |B(h,h,B_L v)| <= K(1+K)^m J_K ||h||_2^2
                 <= K(1+K)^m J_K M_L.
Consequently
  |Mixed| <= 5(1+K)^(m+1) J_K (D_L+M_L)
          <= 10(1+K)^(m+1) J_K (D_L+2^m E).
By the Euclidean disk volume and Cauchy-Schwarz,
  J_K <= c_d K^(d/2) sqrt(E),
  c_d=sqrt(volume{rho<=1}).
Set alpha=m+1+d/2. If E<=e on I, mixed work is therefore
bounded by delta*(D_L+2^m E) uniformly in L, with
  delta=10 c_d (1+K)^alpha sqrt(e).

UNIFORM L2 DECAY (on-paper native adapter).
The fixed-band momentum estimate in arbitrary d gives
  sqrt(E_{<=R}(t)) <= sqrt(E_{<=R}(0))+
    t*(C_d R^(1+d/2)||a||_2^2 + nu R^2 ||a||_2).
It follows by density of smooth transverse compact-frequency tests,
their finite-band first derivative L-infinity and Laplacian L2
bounds, and physical weak-time testing. With R=kappa/sqrt(t), t>=1,
both growth terms are uniformly small for small kappa when d>=2.
Initial low-band energy also tends to zero as kappa tends to zero.
If E>=eta a.e. on [1,T], choose kappa so E_{<=R}<=eta/2, then
G>=kappa^2 eta/(2t). This contradicts the total dissipation bound
for sufficiently large T, common to all paths. The actual
laterEnergy restart then keeps every later trace below eta.
Thus e(S)=sup_{p,t>=S} ||p(t)||_2^2 tends to zero on paper.
This uses no supercritical regularity.

For 0<e(S)<=1 choose K=e(S)^(-1/(4 alpha)); then
delta<=10 c_d 2^alpha e(S)^(1/4)->0. If e(S)=0 there is
nothing to prove. All mixed work, including a growing low band,
is absorbed uniformly in L at late times.

FINAL RECEIVING ESTIMATE.
Put V_L=int_I w D_L and H_L=int_I w High. Dropping the
nonnegative terminal moment gives
  (nu-delta) V_L <= (B+2^m delta)e(S)+ H_L-c_L A.
The favorable actual kinetic defect is preserved.

If Q_{d,nu,S+1}(a)>eta then select one original path with
critical charge>=eta a.e. on [0,S+1]. On I, monotone convergence
gives lim_L V_L >= eta/(m+2). Therefore
  liminf_L (H_L-c_L A)
    >= (nu-delta)*eta/(m+2) - (B+2^m delta)e(S)
when delta<nu. This is a necessary purely all-high net cascade,
not an exclusion theorem. The path may depend on S, never on L.
No conclusion of global admission follows from the energy bound alone.

Lean scope: elementary cap inequalities and signed scalar receiving
algebra below. Physical low-band momentum, mixed convolution,
uniform decay and limiting integration above are on-paper ports.
No native compilation or final certification is claimed.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionMixedCascade

open QFAAdmissionSignedCascade

noncomputable section

def cap (m : ℕ) (L r : ℝ) : ℝ :=
  min ((1+r)^m) ((1+L)^m)

def ceiling (m : ℕ) (L : ℝ) : ℝ := (1+L)^m

def complement (m : ℕ) (L r : ℝ) : ℝ := ceiling m L-cap m L r

theorem cap_nonneg (m : ℕ) {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) :
    0 ≤ cap m L r := by
  unfold cap
  exact le_min (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

theorem cap_le_radius (m : ℕ) (L r : ℝ) :
    cap m L r ≤ (1+r)^m := min_le_left _ _

theorem complement_nonneg (m : ℕ) (L r : ℝ) :
    0 ≤ complement m L r := sub_nonneg.mpr (min_le_right _ _)

theorem complement_zero (m : ℕ) {L r : ℝ} (hL : 0 ≤ L) (h : L ≤ r) :
    complement m L r = 0 := by
  unfold complement cap ceiling
  rw [min_eq_right (pow_le_pow_left₀ (by linarith : 0 ≤ 1+L)
    (by linarith : 1+L ≤ 1+r) m),sub_self]

theorem cap_mono (m : ℕ) {L L' r : ℝ} (hL : 0 ≤ L) (h : L ≤ L') :
    cap m L r ≤ cap m L' r :=
  min_le_min le_rfl (pow_le_pow_left₀ (by linarith) (by linarith) m)

/-- The Euclidean shift estimate requires no lower bound on s. -/
theorem cap_shift (m : ℕ) {L r s j : ℝ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hs : 0 ≤ s) (hj : 0 ≤ j)
    (tri : r ≤ s+j) :
    cap m L r ≤ (1+j)^m * cap m L s := by
  have ht : 1+r ≤ (1+j)*(1+s) := by
    nlinarith only [tri,mul_nonneg hj hs]
  have H : (1+r)^m ≤ (1+j)^m*(1+s)^m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) ht _
  have K : (1+L)^m ≤ (1+j)^m*(1+L)^m :=
    le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ (by linarith))
  unfold cap
  by_cases b : (1+s)^m ≤ (1+L)^m
  · rw [min_eq_left b]
    exact (min_le_left _ _).trans H
  · rw [min_eq_right (le_of_not_ge b)]
    exact (min_le_right _ _).trans K

/-- Replace the missing Euclidean Poincare gap by a lower-order
kinetic term, uniformly in the upper cap. -/
theorem cap_energy_le_dissipation (m : ℕ) {L r : ℝ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) :
    cap m L r ≤ r^2*cap m L r+2^m := by
  by_cases h : r ≤ 1
  · have hc : cap m L r ≤ (2:ℝ)^m :=
      (cap_le_radius m L r).trans
        (pow_le_pow_left₀ (by linarith) (by linarith) m)
    exact hc.trans (le_add_of_nonneg_left
      (mul_nonneg (sq_nonneg r) (cap_nonneg m hL hr)))
  · have hr2 : 1 ≤ r^2 := by nlinarith only [le_of_not_ge h,sq_nonneg (r-1)]
    exact (le_mul_of_one_le_left (cap_nonneg m hL hr) hr2).trans
      (le_add_of_nonneg_right (by positivity))

/-- Dimension-independent normalized time estimate for the cap. -/
theorem normalized_inhom_absorption (m : ℕ) {x r L k : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hr : 0 ≤ r)
    (hL : 0 ≤ L) (hk : 0 ≤ k) :
    k^2*(x^m*cap m L r) ≤
      x*r^2*(x^m*cap m L r)+k^2*(1+k)^m := by
  have hc : 0 ≤ x^m*cap m L r :=
    mul_nonneg (pow_nonneg hx _) (cap_nonneg m hL hr)
  by_cases h : k^2 ≤ x*r^2
  · exact (mul_le_mul_of_nonneg_right h hc).trans
      (le_add_of_nonneg_right (by positivity))
  · have hs : (x*r)^2 ≤ k^2 := by
      calc
        (x*r)^2 = x*(x*r^2) := by ring
        _ ≤ 1*(x*r^2) :=
          mul_le_mul_of_nonneg_right hx1 (mul_nonneg hx (sq_nonneg _))
        _ ≤ k^2 := by rw [one_mul]; exact (lt_of_not_ge h).le
    have hxr : x*r ≤ k := (sq_le_sq₀ (mul_nonneg hx hr) hk).mp hs
    have hxp : x*(1+r) ≤ 1+k := by
      nlinarith only [hx1,hxr]
    have hb : x^m*cap m L r ≤ (1+k)^m := by
      calc
        _ ≤ x^m*(1+r)^m :=
          mul_le_mul_of_nonneg_left (cap_le_radius m L r) (pow_nonneg hx _)
        _ = (x*(1+r))^m := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hx (by linarith)) hxp _
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg k)).trans
      (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hx (sq_nonneg r)) hc))

def inhomCost (m : ℕ) (ν T : ℝ) : ℝ :=
  ((m+1:ℕ):ℝ)/T*(1+clockRadius m ν T)^m

theorem inhom_clock_absorption (m : ℕ) {ν T t r L : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (ht : 0 ≤ t) (htT : t ≤ T)
    (hr : 0 ≤ r) (hL : 0 ≤ L) :
    clockSlope m T t*cap m L r ≤
      ν*clockWeight m T t*r^2*cap m L r+inhomCost m ν T := by
  let k := clockRadius m ν T
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hx : 0 ≤ t/T := div_nonneg ht hT.le
  have hx1 : t/T ≤ 1 := (div_le_iff₀ hT).mpr (by simpa using htT)
  have he : ν*k^2 = ((m+1:ℕ):ℝ)/T := by
    change ν*(Real.sqrt (((m+1:ℕ):ℝ)/(ν*T)))^2 = _
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hν.ne',hT.ne'] <;> ring
  calc
    _ = ν*(k^2*((t/T)^m*cap m L r)) := by
      unfold clockSlope
      rw [← he]
      ring
    _ ≤ ν*((t/T)*r^2*((t/T)^m*cap m L r)+k^2*(1+k)^m) :=
      mul_le_mul_of_nonneg_left
        (normalized_inhom_absorption m hx hx1 hr hL hk) hν.le
    _ = _ := by
      unfold clockWeight inhomCost
      rw [← he,pow_succ]
      change _ = ν*((t/T)^m*(t/T))*r^2*cap m L r+ν*k^2*(1+k)^m
      ring

/-- Capped balance with nonnegative terminal energy; the kinetic
defect is retained, not estimated by its absolute value. -/
theorem net_high_budget {ν V M_end A c Y Mixed High B E δ C : ℝ}
    (balance : M_end+2*ν*V+c*A = Y+Mixed+High)
    (terminal : 0 ≤ M_end)
    (absorb : Y ≤ ν*V+B*E)
    (mixed : Mixed ≤ δ*(V+C*E)) :
    (ν-δ)*V ≤ (B+C*δ)*E+High-c*A := by
  nlinarith only [balance,terminal,absorb,mixed]

#check @cap_shift
#check @cap_energy_le_dissipation
#check @inhom_clock_absorption
#check @net_high_budget

end
end AttackOnStokes.Bridges.QFAAdmissionMixedCascade
