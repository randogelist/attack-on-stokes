# O2 — parabolic concentration and a global scalar obstruction

Status: on-paper analytical reduction and countermodel to a proposed
inference. It is not a counterexample to Navier-Stokes or a proof
of nonregularity. Native verification remains outstanding.

This note strengthens the analysis of O2_PARABOLIC_SHELL_SUPPLY.md.
Keep the actual native modal equation, signed capped work, and
conditional admission receivers unchanged.

## 1. Frequency-localized gradient control of nonlinear supply

Use q=d-4>0, sigma=(d-2)/2=1+q/2, lambda_n=2^n,
U_n=||u_hat|_(S_n)||_2, b_n=lambda_n^sigma U_n. Put

    v_n=lambda_n U_n,  g_n=v_n^2,
    G_n=sum_(i>=0) 2^(-|i-n|) g_i.

The g_n here use lower shell radii, so sum g_n <= actual
||grad u||_2^2 at a.e. physical gradient time. Consequently G_n
is finite there. All sums of nonnegative terms can also be taken
in extended nonnegative reals. At times with no gradient readout,
no finite bound on G_n is assumed.

Write P_n and H_n for the separated and comparable input terms
in O2_PARABOLIC_SHELL_SUPPLY.md.

For |m-n|<=1 and i<=m-2, i<=n-1 and

    b_m * 2^(i-n) b_i
       <= 2^(q/2) lambda_n^q 2^(sigma*(i-n)) v_m v_i.

Use 2 v_m v_i <= g_m+g_i, sigma>=1 and
sum_(i<n) 2^(sigma*(i-n)) <= 1. Also
sum_(|m-n|<=1) g_m <= 2 G_n. Thus

    P_n <= (5/2)*2^(q/2) lambda_n^q G_n.

For the comparable terms, m>=max(0,n-1), and the diagonal
term in H_n is exactly lambda_n^q 2^(-2*(m-n)) g_m.
The off-diagonal term (m>=1) is
2^(-q/2) lambda_n^q 2^(-2*(m-n)) v_m v_(m-1).
Use the same elementary quadratic inequality. For m>=n-1,

    2^(-2*(m-n)) <= 8*2^(-|m-n|).

For i=m-1>=max(0,n-2),

    2^(-2*(i+1-n)) <= 16*2^(-|i-n|).

The diagonal and the two off-diagonal quadratic bounds give

    H_n <= 20 lambda_n^q G_n.

Therefore, with C'_q=20+3*2^(q/2),

    P_n+H_n <= C'_q lambda_n^q G_n.                  (1)

These inequalities are finite-sum comparisons followed by monotone
limits. In particular they are valid without finite sup_n b_n.

## 2. A spacetime concentration receiver

For a fixed path and S>=1 define, t in [S-1,S+1],

    C_n(S,t)=lambda_n^(q+2) int_(S-1)^t
                  exp(-nu lambda_n^2(t-r)) G_n(r) dr.

Then the nonlinear supply R_n in O2_PARABOLIC_SHELL_SUPPLY.md
satisfies R_n<=C'_q C_n. In the actual modal Duhamel estimate,

    b_n(t) <= inherited heat term + C_d C'_q C_n(S,t).

Tonelli, the integral of the exponential kernel, and
sum_(n>=0) 2^(-|i-n|)<=3 give

    sum_(n>=0) lambda_n^(-q) int_S^(S+1) C_n(S,t) dt
       <= (1/nu) sum_(n>=0) int_(S-1)^(S+1) G_n(r) dr
       <= (3/nu) int_(S-1)^(S+1) ||grad u(r)||_2^2 dr.    (2)

The RHS becomes small uniformly late: for S>=2, choose a good
energy time s in [S-2,S-1] and use the later-energy inequality
and the all-trace kinetic exponential bound. In particular

    int_(S-1)^(S+1) ||grad u||_2^2
       <= ||a||_2^2 exp(-2nu*(S-2))/(2nu).

For every threshold alpha>0, Markov gives the weighted
exceptional-time estimate

    sum_n lambda_n^(-q)
        |{t in [S,S+1]: C_n(S,t)>alpha}|
       <= (3/(nu*alpha)) int_(S-1)^(S+1) ||grad u||_2^2.

This does not imply small measure of the union over n. Removing
the frequency weight is the remaining concentration problem.
A sufficient new hypothesis would be sup_n C_n(S,t) small a.e.
on the selected late windows. It is not asserted unconditionally.

## 3. Global countermodel to closing the unsigned scalar inequalities

The following example is a family of nonnegative scalar shell
amplitudes, NOT Fourier coefficients of a solution. It satisfies
the full scalar parabolic upper inequality of the preceding note,
as well as the exact scalar total energy equality, for all t>=0.
It shows that an argument using only those scalar estimates cannot
prove universal O2 admission.

Fix nu>0, q>0, a forcing constant C>0, and a plateau B>=nu/C.
Take a fixed low shell index l>=0, c_l=nu lambda_l^2, and
a high start M>l. Choose gamma>0 with

    2*c_l*gamma < q*log 2.

For n>=M set release times tau_n=gamma*(n-M+1), and define

    b_n(t)=B exp(-nu lambda_n^2 max(0,t-tau_n)),
    U_n(t)=lambda_n^(-sigma)b_n(t).

For l<n<M, and for n<l, set U_n=b_n=0. The low shell is
specified below. Each high shell is constant until its release
time, then follows exact linear heat decay. Every finite shell
amplitude is continuous, locally absolutely continuous, and
nonnegative.

For every finite time t there are infinitely many n with
tau_n>=t. Hence

    sup_(n>=M) b_n(t)=B,
    sum_(n>=M) b_n(t)^2=infinity.                    (3)

Nevertheless the high kinetic and gradient energies

    e_h=sum_(n>=M) U_n^2,
    g_h=sum_(n>=M) lambda_n^2 U_n^2

are finite. Uniformly in time,

    e_h <= B^2 sum_(n>=M) lambda_n^(-(q+2)),
    g_h <= B^2 sum_(n>=M) lambda_n^(-q).

Both can be arbitrarily small by increasing M.

Define the active gradient expenditure

    A_h(t)=B^2 sum_(n>=M,t<tau_n) lambda_n^(-q).

For a.e. t, the high-shell derivatives give

    e_h'(t)+2nu g_h(t)=2nu A_h(t).                   (4)

Interchanging the derivative and sum is justified on finite time
intervals by the integrable uniform bound
2nu B^2 sum_(n>=M) lambda_n^(-q) on the sum of absolute derivatives.
Equivalently sum the integrated identities of each shell using
Tonelli and dominated convergence.

The total weighted future cost is finite:

    I=2nu int_0^infty exp(2 c_l r) A_h(r) dr
      =(nu/c_l) B^2 sum_(n>=M)
               lambda_n^(-q) (exp(2 c_l tau_n)-1) < infinity.

The ratio of the two relevant geometric series is less than one
by the choice of gamma. Moreover I=O(lambda_M^(-q)), with the
constant independent of M, when l, gamma, q, nu, B are fixed.

## 4. Low-shell reservoir and exact energy equality

Set E=I+lambda_M^(-q)>I and define the low shell by

    e_l(t)=exp(-2 c_l t)
               (E-2nu int_0^t exp(2 c_l r) A_h(r) dr),
    U_l(t)=sqrt(e_l(t)),
    b_l(t)=lambda_l^sigma U_l(t).

The reservoir stays strictly positive for all finite t and

    e_l'(t)+2nu lambda_l^2 e_l(t)=-2nu A_h(t)        (a.e.).

Adding (4), the total scalar energy e=e_l+e_h and dissipation
g=lambda_l^2 e_l+g_h satisfy exactly

    e(t)+2nu int_s^t g(r) dr=e(s)   (0<=s<=t).

Since every lambda_n>=1, g>=e. Thus e(t)<=e(0) exp(-2nu t),
and the total scalar initial kinetic and gradient energies can
both be arbitrarily small by choosing M large. This model satisfies
even the strong energy equality rather than merely the inequality.

The individual signed injection rate can be defined by the
exact scalar shell balance:
for n>=M it is 2nu B^2 lambda_n^(-q) 1_(t<tau_n), for the low
shell it is -2nu A_h(t), and elsewhere zero. Its sum is zero.
The integrated signed injections obey the unweighted budgets
and have zero total kinetic defect. Their geometrically weighted
positive sum is infinite on every nontrivial unit window,
because infinitely many high shells remain unreleased throughout
that window.

## 5. Verification of the unsigned parabolic upper inequality

Build P_n and H_n from these scalar b_n by exactly the formulae
in O2_PARABOLIC_SHELL_SUPPLY.md. These sums are finite for every n:
the energy e is finite. In particular H_n>=b_n^2 from the m=n
diagonal term, at every time.

For n>=M, c_n=nu lambda_n^2 and

    b_n'(t)+c_n b_n(t)
        = c_n B 1_(t<tau_n) <= C lambda_n^2 b_n(t)^2
        <= C lambda_n^2(P_n(t)+H_n(t)).

Here B>=nu/C. After release the derivative plus damping is zero.
At the low shell, e_l(t)<=exp(-2 c_l(t-s)) e_l(s) follows from
the nonincreasing bracket in its definition. Taking square roots
gives b_l(t)<=exp(-c_l(t-s)) b_l(s). The other shells are zero.

The scalar integrating factor or the explicit release formula now
gives, for EVERY n and 0<=s<=t,

    b_n(t) <= exp(-nu lambda_n^2(t-s))*b_n(s)
       + C lambda_n^2 int_s^t exp(-nu lambda_n^2(t-r))
                                  (P_n(r)+H_n(r)) dr.

This is precisely the unsigned shell upper inequality, including
the inherited heat term, for arbitrarily small initial scalar
H^1 energy and exact total scalar energy equality.

Yet (3) holds at every time. For fixed N, there are always
unreleased shells above N, so the high critical shell supremum
does not become small if B is chosen above the required threshold.
The critical Hilbert sum is infinite for all t.

## 6. Consequence for the proof strategy

This countermodel does NOT solve the actual modal momentum
equation. Its signed transfers are only scalar bookkeeping.
It does NOT disprove O2, high-shell amplitude depletion or
Navier-Stokes regularity. It only rules out a logical inference
from the stated scalar energy identities and unsigned shell
upper inequality to universal depletion.

In particular, making the same nonnegative Volterra comparison
more elaborate cannot by itself close the main obligation.
A new input must use actual signed nonlinear structure, e.g.
an estimate for coherent triadic transfer that cannot be
simulated by a draining low-shell reservoir feeding infinitely
many critical plateaus at their tiny energy costs.

The next O2 analysis should retain the signed flux, pressure
projection, or another native structural restriction, rather
than claiming that ordinary energy and time convolution alone
force all-frequency critical smallness.

This note changes neither the project target nor the evidence
tier. No compiler execution or final certification was performed.
