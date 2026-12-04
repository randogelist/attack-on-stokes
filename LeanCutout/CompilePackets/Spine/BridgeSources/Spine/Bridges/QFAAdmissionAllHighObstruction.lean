import Spine.Bridges.QFAAdmissionMixedCascade

/-!
# O1/M3: all-high instantaneous absorption obstruction

This is a spatial nonlinear obstruction, NOT a counterexample to the
NSE, to eventual regularity, or to the proposed late-window depletion
condition. It excludes replacing the remaining temporal argument by
an instantaneous estimate based only on small kinetic and gradient
energies. The source preserves the native O1 target.

ON-PAPER PHYSICAL STATEMENT.
Fix finite d>=5, m=d-4, nu>0, K>=0, and gamma>=0.
For every epsilon>0 there exist a real solenoidal Schwartz field u
and L>K, whose spectrum vanishes on rho<=K, with

  E(u)+G(u)<epsilon,
  W_L(u)-gamma*nu*D_L(u)>1,

where rho=2*pi*|xi|, E=||u||_2^2, G=||grad u||_2^2,
b_L(rho)=min((1+rho)^m,(1+L)^m),
a_L(rho)=(1+L)^m-b_L(rho),
D_L=int rho^2*b_L(rho)*|uhat|^2,
W_L=2*int ((u.grad)u).(a_L(D)u).

The numerical margin 1 can be replaced by any positive number.

1. An explicit positive signed triad.
Use wave coordinates k=2*pi*xi, and embed p=(1,0), q=(0,2),
r=p+q=(1,2) in the first two coordinates of R^d. Let J be the skew
linear map J(x)=(x_2,-x_1,0,...,0). Choose a real, even, nonnegative
smooth bump sum chi supported in small balls around +/-p,+/-q,+/-r,
positive in smaller balls around their centers. Define

  bhat(xi)=i*J(2*pi*xi)*chi(2*pi*xi).

Thus b is real, divergence free, Schwartz, and its Fourier support
is separated from zero. All Fourier integrals below are absolutely
convergent. Choose L0=3/2 and the bump balls sufficiently small that
only the balls around +/-p meet rho<=L0.

For k=s+t, the ordered real convection kernel (with the three
chi factors removed) is

  -(J s . t)*(J t . J k).

The sum of this kernel and its input-swapped kernel is precisely

  (J s . t)*(|J s|^2-|J t|^2).

At (s,t)=(r,-q) this is 2. At (-q,r), (-r,q), (q,-r)
it is also 2. Among the six centers, these are exactly the ordered
pairs with sums +/-p. By shrinking the common ball radius, every
contributing pair with output in the +/-p balls has positive
symmetrized kernel: all other center pairs have a fixed positive
distance from these output centers. The kernel is continuous, so
the strict center signs persist in sufficiently small balls.

The homogeneous complement
  a_*(rho)=L0^m-min(rho,L0)^m
is positive on the +/-p balls and zero on the four other balls.
Plancherel and the absolutely convergent convolution formula give

  W_* = 2 B(b,b,a_*(D)b) > 0.

Indeed input exchange replaces the ordered kernel by half the
symmetrized kernel. Its integrand is nonnegative wherever the
complement and three bumps are nonzero and strictly positive on
an open set near (r,-q). The wave-coordinate Jacobian is the positive
constant (2*pi)^(-2*d). No periodic or nonintegrable plane waves
are being used as the Euclidean data.

2. Critical scaling and a uniform positive margin.
Fix amplitude A>0 and let u_lambda(x)=A*lambda*b(lambda*x),
lambda>=1, L=lambda*L0. Then

  E(u_lambda)=A^2*lambda^(2-d)*E(b),
  G(u_lambda)=A^2*lambda^(4-d)*G(b).

After the change of Fourier variables in the actual work and
dissipative moment, the power lambda^(4-d) is canceled by lambda^m.
In detail, with z=min(rho,L0),

  lambda^(-m)*a_(lambda L0)(lambda rho)
    = (L0+1/lambda)^m-(z+1/lambda)^m
    >= L0^m-z^m,

  D_(lambda L0)(u_lambda)
    = A^2*int rho^2*(z+1/lambda)^m*|bhat|^2
    <= A^2*(1+L0)^m*G(b).

The first inequality is the elementary offset-power gap proved
below. The symmetrized kernel has the same positive sign on the
support of every one of these complements. Hence

  W_(lambda L0)(u_lambda) >= A^3*W_*.

Choose A so A^3 W_* - gamma*nu*A^2*(1+L0)^m*G(b)>1.
Then choose lambda large. Both unweighted energies tend to zero
because d>4, the spectrum moves completely above K, and the same
positive margin holds. In fact the preceding mixed-work cutoff
K(e)=e^(-1/(4 alpha)), alpha=(3d-6)/2, also fails to include any
packet eventually if e=E(u_lambda): it grows only as lambda^(1/6),
whereas the packet radii grow linearly in lambda.

3. Exact scope of the obstruction.
Every such u is legitimate smooth initial data for local NSE.
No instantaneous inequality of the form
  W_L <= gamma*nu*D_L+o(1)
can hold uniformly for all smooth fields as E+G tends to zero,
even when the mixed term is exactly absent. The positive kinetic
defect is not an available pointwise regularizer on a smooth
solution (its energy equality has zero defect).

This argument does not invalidate the late-window integrated
condition H_L-(1+L)^m A_S <= theta*nu*V_L+o(1).
A concentration burst under NSE scaling lives on the time scale
lambda^(-2), so its integrated critical contribution can tend to
zero. That temporal depletion is the actual open obligation.

Lean scope below: the exact signed two-input kernel algebra,
its center signs, the elementary offset-power bound and scaling
of the complement, and a scalar cubic/quadratic margin lemma.
The packet construction, physical convolution and change of
variables above are an on-paper proof, not Lean-verified claims.
No native build, final certification, or O1 closure is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.QFAAdmissionAllHighObstruction

open QFAAdmissionMixedCascade
noncomputable section

/-- Ordered kernel restricted to the two active coordinates. -/
def orderedKernel (s t : ℝ × ℝ) : ℝ :=
  -(s.2*t.1-s.1*t.2) *
    (t.2*(s.2+t.2)+t.1*(s.1+t.1))

def signedKernel (s t : ℝ × ℝ) : ℝ :=
  (s.2*t.1-s.1*t.2) *
    (s.1^2+s.2^2-(t.1^2+t.2^2))

theorem input_exchange (s t : ℝ × ℝ) :
    orderedKernel s t+orderedKernel t s = signedKernel s t := by
  unfold orderedKernel signedKernel
  ring

theorem signedKernel_swap (s t : ℝ × ℝ) :
    signedKernel t s = signedKernel s t := by
  unfold signedKernel
  ring

theorem signedKernel_reflection (s t : ℝ × ℝ) :
    signedKernel (-s.1,-s.2) (-t.1,-t.2) = signedKernel s t := by
  unfold signedKernel
  simp only [Prod.fst,Prod.snd]
  ring

theorem positive_centers :
    signedKernel (1,2) (0,-2) = 2 ∧
    signedKernel (0,-2) (1,2) = 2 ∧
    signedKernel (-1,-2) (0,2) = 2 ∧
    signedKernel (0,2) (-1,-2) = 2 := by
  norm_num [signedKernel]

/-- Adding the same nonnegative offset to both radii cannot decrease
the difference of their nonnegative integer powers. -/
theorem offset_power_gap (m : ℕ) {r L c : ℝ}
    (hr : 0 ≤ r) (h : r ≤ L) (hc : 0 ≤ c) :
    L^m-r^m ≤ (L+c)^m-(r+c)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hgap : 0 ≤ L^m-r^m :=
      sub_nonneg.mpr (pow_le_pow_left₀ hr h m)
    have h1 : L*(L^m-r^m) ≤ (L+c)*((L+c)^m-(r+c)^m) :=
      mul_le_mul (le_add_of_nonneg_right hc) ih hgap (by linarith)
    have h2 : (L-r)*r^m ≤ (L-r)*(r+c)^m :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr (le_add_of_nonneg_right hc) m)
        (sub_nonneg.mpr h)
    calc
      L^(m+1)-r^(m+1) = L*(L^m-r^m)+(L-r)*r^m := by
        simp only [pow_succ]
        ring
      _ ≤ (L+c)*((L+c)^m-(r+c)^m)+(L-r)*(r+c)^m :=
        add_le_add h1 h2
      _ = (L+c)^(m+1)-(r+c)^(m+1) := by
        simp only [pow_succ]
        ring

/-- Exact cap complement at a scaled frequency below the cap. -/
theorem scaled_complement (m : ℕ) {lambda L r : ℝ}
    (hlambda : 0 < lambda) (hr : 0 ≤ r) (h : r ≤ L) :
    complement m (lambda*L) (lambda*r) =
      lambda^m*((L+lambda⁻¹)^m-(r+lambda⁻¹)^m) := by
  have h1 : 0 ≤ 1+lambda*r := by positivity
  have h2 : 1+lambda*r ≤ 1+lambda*L :=
    add_le_add_left (mul_le_mul_of_nonneg_left h hlambda.le) 1
  have he (x : ℝ) : 1+lambda*x = lambda*(x+lambda⁻¹) := by
    rw [mul_add,mul_inv_cancel₀ hlambda.ne']
    ring
  unfold complement ceiling cap
  rw [min_eq_left (pow_le_pow_left₀ h1 h2 m),he L,he r,mul_pow,mul_pow]
  ring

theorem uniform_scaled_gap (m : ℕ) {lambda L r : ℝ}
    (hlambda : 0 < lambda) (hr : 0 ≤ r) (h : r ≤ L) :
    lambda^m*(L^m-r^m) ≤ complement m (lambda*L) (lambda*r) := by
  rw [scaled_complement m hlambda hr h]
  exact mul_le_mul_of_nonneg_left
    (offset_power_gap m hr h (inv_nonneg.mpr hlambda.le))
    (pow_nonneg hlambda.le m)

/-- A positive signed cubic transfer can dominate any fixed
quadratic dissipation coefficient by an arbitrary positive margin. -/
theorem amplitude_margin {W D c margin : ℝ}
    (hW : 0 < W) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hm : 0 ≤ margin) :
    ∃ A : ℝ, 1 ≤ A ∧ margin < A^3*W-c*A^2*D := by
  let A : ℝ := (c*D+margin)/W+1
  have hA : 1 ≤ A := by
    unfold A
    linarith only [div_nonneg (add_nonneg (mul_nonneg hc hD) hm) hW.le]
  have he : A*W=c*D+margin+W := by
    unfold A
    rw [add_mul,div_mul_cancel₀ _ hW.ne',one_mul]
  have hs : 1 ≤ A^2 := by
    nlinarith only [hA,sq_nonneg (A-1)]
  have H : A^2*margin < A^2*(margin+W) :=
    mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hW)
      (by linarith only [hs])
  have H' : margin ≤ A^2*margin :=
    le_mul_of_one_le_left hm hs
  calc
    margin ≤ A^2*margin := H'
    _ < A^2*(margin+W) := H
    _ = A^3*W-c*A^2*D := by
      calc
        A^2*(margin+W) = A^2*(A*W-c*D) := by rw [he]; ring
        _ = _ := by ring

#check @input_exchange
#check @positive_centers
#check @offset_power_gap
#check @uniform_scaled_gap
#check @amplitude_margin

end
end AttackOnStokes.Bridges.QFAAdmissionAllHighObstruction
