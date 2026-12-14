# GGH V3 — Conditional analytic reductions and proof instructions

Status: COMMENT-ONLY RESEARCH NOTES. The original 1,000 acceptance objectives and the original unforced GGH root are unchanged. These arguments are proposed conditional on the native graph, inverse-response and certificate-flow interfaces. They neither supply those interfaces nor prove the outstanding all-data analytical estimates. No Lean execution or evidence promotion.

## N0 — Fix a single native carrier before using a donor

At fixed i=(d,Omega,nu,T,s), use the actual safe Stokes isometry S:X→Y, norm ||u||_X²=||tr u||_{H^s}²+nu^-1||u_t+nu A u||²_{L²H^(s-1)}, E=S^-1(a,0), Q(u,v)=S^-1(0,-B_sym(u,v)), F=Id-Q_diag, L_u=DF(u), r=F(U)-Ea, R_u=L_u^-1 if established. C_u=I-(I+L_u L_u*)^-1 acts on this normalized residual space. All adjoints below refer to its actual real Hilbert inner product. The raw derivative is S L_u, raw residual is S r; the raw inverse is R_u S^-1 and the raw Gram is S(L_u L_u*)S^-1. Critical and safe levels are separately tagged; neither a norm equivalence nor a matching filename supplies the actual isometric transport needed for a Gram calculation.

Proof owners: G001–G025, G061–G064. S1 and S2 of SAFE_CONSTRUCTIONS.md remain applicable with their original prerequisites.

## N1 — Direct construction of the normal-equation resolvent, before spectral machinery

Given a bounded real Hilbert operator L:X→Y, set T_L=I+LL*. For every z∈Y,

  <z,T_L z>=||z||²+||L*z||² >= ||z||².

Cauchy–Schwarz gives ||T_L z||>=||z||, hence injectivity and closed range: if T_L z_n converges, z_n is Cauchy. The orthogonal complement of the range is ker(T_L*)=ker(T_L)={0}, so the closed range is all Y. The bounded inverse A_res=T_L^-1 satisfies ||A_res||<=1 and is self-adjoint. For y=T_L z, <y,A_res y>=||z||²+||L*z||²>=0. Similarly,

  <y,(I-A_res)y>=||LL*z||²+||L*z||²>=0.

Thus C=I-A_res is a positive contraction. For another bounded L', the ordinary inverse identity gives A_L-A_L'=A_L(T_L'-T_L)A_L'. This directly supplies the norm estimate <=||T_L'-T_L||. No inverse of L, spectral theorem, moment measure, HVR, BKQR or finite library is needed. Later use of L^-1 requires its own native inverse-response proof.

For z=A_res r, p=L*z, the existing algebraic donors DC09–DC12 give

  D=<r,C r>=||Lp||²+||p||²,
  ||r||²-4||p||²=||z-Lp||²,
  J_r(h)+||h-p||²+||L(h-p)||²=D.

These are statements about the same actual L and r. The direct full score optimum is not conditional on constructing the finite-library lane. Local Lipschitz continuity of L_u and F then gives the normalized vector field V locally Lipschitz (use the reciprocal norm, not a derivative of ||r|| at zero). Construct the local ODE via a short-interval contraction in continuous paths if no matching Banach ODE library is available. The bound ||V||<=1/2 and completeness give global certificate-time existence, not a bounded infinite-time orbit.

Owner comments: GGH-0631–0640, 0731–0740, 0741–0750. Required check: actual Hilbert completeness and adjoint range/orthogonality; no finite spectral support assumed.

## N2 — Recurrence-to-coercivity receiver (new proposed alternate way to discharge GGH-0848)

**Hypotheses, all explicit.** Fixed native i,a; F continuous and quadratic as in N0; L_u invertible for every u∈X; for each finite M, a finite K_M bounds ||R_w|| for ||w||<=M. The midpoint identity is F(u)-F(v)=L_{(u+v)/2}(u-v). U is the actual global canonical heat-seed orbit, with the established normal-equation, residual dissipation and half-speed identities. These are G023–G030 and G072–G077 inputs, not consequences of the proposed recurrence estimate. Write R(sigma)=||r_sigma|| (distinct from inverse operator R_u), E_res=R²/2 and D=<r,C r>. Then

  E_res'=-D/(1+R),  ||U'||<=R/[2(1+R)]<=1/2,
  int_0^infty D/(1+R) d sigma <= E_res(0), R nonincreasing.

New candidate provider REC_i,a:

  exists M<infty, exists sigma_j→infty, forall j, ||U(sigma_j)||_X<=M.

Equivalently liminf_{sigma→infty} ||U(sigma)||_X<infty. This is a proposed proof strategy, not an asserted property of NSE.

**Step 1: repeated bounded windows force R→0.** Pass to times separated by at least 1. On each [sigma_j,sigma_j+1], half-speed gives ||U||<=M+1. Therefore the inverse bound and G070's directional estimate imply D>=eta_M R² on every such window, where eta_M=1/(1+K_(M+1)^2)>0. If R has positive limit ell>0, the integral of D/(1+R) over each disjoint window is at least eta_M ell²/(1+R(0)), contradicting the finite accumulated dissipation. Thus R→0 globally.

**Step 2: bounded visits converge to an exact hit without compactness.** For u_j=U(sigma_j), the midpoint lies in the same graph ball of radius M. Hence

  ||u_j-u_k|| <= K_M ||F(u_j)-F(u_k)|| <= K_M (R(sigma_j)+R(sigma_k)).

Completeness gives u_j→u_* strongly and continuity gives F(u_*)=Ea. Native uniqueness follows from G032 and graph soundness from G033. No compactness of infinite-dimensional balls is used.

**Step 3: local trapping recovers the original global uniform floor.** Choose eta_*=1/(1+K_(||u_*||+1)^2) and alpha_*=eta_* /(1+R(0)). Choose j so that ||U(sigma_j)-u_*||<1/2 and R(sigma_j)/(2alpha_*)<1/2. Up to any first exit from the unit ball around u_*, the local floor implies R(sigma)<=R(sigma_j) exp(-alpha_*(sigma-sigma_j)). The speed integral up to exit is <=R(sigma_j)/(2alpha_*)<1/2. The triangle inequality rules out a first exit. Hence all later U stay in the ball, converge to a native hit (necessarily u_*), and the entire orbit is bounded, including the compact initial certificate interval. A bounded-layer inverse bound now gives one positive eta valid for every sigma.

**Conditional equivalence.** Under the stated common native/flow hypotheses, the original uniform floor implies finite-length convergence by G078–G080 and hence REC. N2 proves the reverse. Boundedness of the entire orbit is equivalent as well. This reformulates the *same* GGH-0848 provider; it does not establish it. REC is not claimed logically weaker after these receiver lemmas are available, but its proof may require less direct uniform control. If REC is not proved, the actual route remains open. A native nonadmitted datum would force permanent graph escape along the canonical orbit; escape alone is not a proof of physical nonadmission unless the appropriate converse is separately established.

Use N2 to investigate G083/G085 in parallel with the original directional/finite/spectral providers. Owners: GGH-0804–0810, 0829–0830, 0833–0840, 0841–0850. Preserve GGH-0829's original all-time bound objective: the recurrence lemma does not silently replace it. The receiver N2 has proposed proof instructions only; the actual REC estimate is OPEN.

## N3 — Integrated-coercivity alternative to a pointwise uniform estimate

Same actual flow as N2. For nonzero residual times define eta(sigma)=D/R²∈[0,1]. When R(0)=0 the orbit is stationary. If R vanishes later, use uniqueness of the ODE and stop at the hit. On intervals with R>0,

  R'=-eta R/(1+R),
  log(R(sigma)/R(0))+R(sigma)-R(0)=-int_0^sigma eta(t)dt.

Consequently R<=R(0) exp(R(0)) exp(-int_0^sigma eta). Divergence of the integral alone makes R→0, not necessarily a target hit. From normalEquation_mass, ||U'||²<=D/(1+R)²<=-E_res'. Thus for any sigma≥0 and interval length h>0,

  int_sigma^(sigma+h) ||U'|| dt <= sqrt(h E_res(sigma)).

In particular the sum over dyadic intervals [2^j,2^(j+1)] is bounded by (1/sqrt(2)) sum_j 2^(j/2) R(2^j). If this sum converges, U has finite length, converges strongly and yields an exact hit. A sufficient condition is R(sigma)=O((1+sigma)^(-p)) for some p>1/2. For example, an independently proved lower bound

  int_0^sigma eta(t)dt >= (1/2+epsilon) log(1+sigma)-C_0

with epsilon>0 and finite C_0 gives this rate, without an assumed uniform eta. After bounded-layer response, this finite-length result also recovers the original uniform floor; it does not assert such an integrated estimate. No endpoint count added. The original exponential receiver remains unchanged.

Owners: GGH-0771–0790, 0804–0808, 0841–0848. Actual sufficient integrated estimate OPEN. A scalar countertest for the invalid inference L² speed→L¹ is speed 1/(1+sigma). Do not use any residual decay rate as a premise derived from the desired GGH conclusion.

## N4 — Forced-orbit extension of the invariant AB59 numerator

This gives a quantitative route from the existing AB59 weighted graph observable to the canonical normal flow. Assume actual safe native X and ordinary forced strong energy identity for every supplied graph path, including off-shell U_sigma, plus the Fourier product estimate used in SAFE_CONSTRUCTIONS S2. These are native obligations, not a result of uniform regularity. At each sigma write actual Stokes coordinates

  S U_sigma=(a_sigma,f_sigma), f_sigma=partial_t U_sigma+nu A U_sigma,
  S r_sigma=(a_sigma-a,g_sigma), g_sigma=f_sigma+B_raw(U_sigma,U_sigma).

The residual bound R<=R0 gives ||a_sigma-a||_{H^s}<=R0 and ||g_sigma||_{L²H^(s-1)}<=sqrt(nu) R0. Put A0=||a||_{H^s}+R0, G0²=nu R0², D0=A0²+G0². These bounds are inhomogeneous, with s> d/2+1 so L² is controlled by H^(s-1). The actual forced energy law is

  (1/2) Y'(t)+nu Z(t)=<g_sigma(t),U_sigma(t)>_{L²},
  Y=||U_sigma||²_{L²}, Z=||grad U_sigma||²_{L²}.

Use 2<g,U> <= ||g||²+Y. Scalar Gronwall gives sup Y<=M0=e^T D0, and integrating gives int Z <= M1=(1+T e^T)D0/(2nu). These constants depend on i,a,R0, not sigma. The units/convention of the auxiliary Young constant 1 is fixed in the native norm; a positive parameter may be used instead. No unforced identity was applied to the forced certificate path.

By the same inhomogeneous frequency calculation as S2, define W_s=S^-1 M_{(1+lambda)^(-(s+d/2))} S. The Stokes forcing is f_sigma=g_sigma-B_raw(U_sigma,U_sigma), not the nonlinear residual g_sigma. The identity and product bound give

  E_W(U_sigma)=||a_sigma||²_{H^(-d/2)}+nu^-1 int ||f_sigma||²_{H^(-d/2-1)},
  E_W(U_sigma) <= A0²+(2/nu)(G0²+C_{d,Omega} M0 M1)=:C_W.

Here ||B_raw(v,v)||²_{H^(-d/2-1)}<=C_{d,Omega}||v||²_{L²}||grad v||²_{L²}; calibrate physical Fourier and Leray symbols and convergent lattice/integral weight. Check this estimate on actual path representatives for a.e. physical time. It is an upper numerator bound, not a bound for ||U_sigma||_X or the critical action. Lower numerator bounds for arbitrary forced orbits do not follow from the unforced AB60 ray argument.

For U_sigma≠0 define q_cert(sigma)=E_W(U_sigma)/||U_sigma||²_X. At U_sigma=0 handle the bounded visit directly (one may set q_cert=0 there for a limsup test, not for differentiation). Then

  q_cert(sigma)>=epsilon>0 along a cofinal subsequence => ||U_sigma||²_X<=C_W/epsilon along that subsequence => REC_i,a.

By N2 this gives the original uniform coercivity provider for the corresponding instance. Conversely, under the uniform floor and native calibration, the orbit converges to u_*; if a≠0, u_*≠0 and q_cert tends to the strictly positive q(u_*) by continuity. Zero datum is stationary from the heat seed and is handled separately. Thus for nonzero a, under the stated native forced-energy, graph and flow hypotheses, the following are equivalent:

  uniform Gram floor ⇔ bounded orbit ⇔ bounded cofinal subsequence ⇔ limsup q_cert>0.

The main new candidate estimate is a **non-escape limsup bound** for the actual forced certificate observable. It is OPEN; positivity of W, residual bounds and the finite numerator do not provide this limsup. It is not AB63: q_cert varies in certificate time, whereas AB63's q_W(a) varies in datum amplitude along already admitted unforced hits. Do not mix their derivatives. Owners: GGH-0811–0829, 0841–0848, 0851–0870. This extension supplies no uniform positive constant for all contexts or data.

## N5 — Negative controls and exact type acceptance

1. F(x)=arctan x on R has invertible derivative everywhere and bounded inverse on bounded layers, yet bounded F(x_n) with x_n→infty. This is a counterexample to the *abstract implication from pointwise invertibility and bounded residual alone*; it is not a quadratic native graph or an NSE counterexample. N2 additionally uses the quadratic midpoint identity.
2. A normalized positive measure at q=1/(1+sigma) has positive first moment at each finite sigma but zero infimum. This is not a claim about a native spectral measure. It invalidates positivity-only proofs of uniform coercivity.
3. An open radial set (-infty,0) in log amplitude has one null finite endpoint and a nonempty nonadmitted remainder. It invalidates null-frontier-to-totality reasoning.
4. Weak limits of uniformly bounded graph paths must not be used in place of strong graph convergence unless nonlinear and trace identification is actually proved. N2 avoids this through midpoint inverse bounds on bounded paths.
5. Every proposed donor match must record: exact declaration and source revision; actual input/output carriers and norm; complete hypotheses including supplied witnesses; missing native adapters; proof/evidence state separately. The new interface graph is a review plan, not actual Lean imports. Original donor records and evidence remain immutable in scope.

The above calculations identify useful conditional receivers and sharper potential providers. No mathematical provider is newly declared proved, no current source is independently verified, and neither GGH-0848 nor AB63 is closed.
