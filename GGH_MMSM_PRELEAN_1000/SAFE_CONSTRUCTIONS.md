# Safe-space refinements — mathematical construction notes, not Lean proofs

These notes refine the original unforced GGH roadmap at the existing milestone IDs. They neither replace the frozen root nor establish a new proved provider. Every calculation is conditional on the actual native coordinate and Sobolev foundations identified in its prerequisites. No project conjecture is admitted.

## S1. Safe native finite-cell inverse, independent of critical fractional products

Owners: GGH-0201–0210, 0251–0260, 0271–0290, 0291–0292, 0298–0300, 0301–0310. Legacy: M4.1–4.3; B02; actual GGHOrthogonalCausalCuts and GGH_FINITE_CELL_INVERSE.

Fix (d, Omega, nu, T, s), s>d/2+1. Use the realized Stokes graph isometry S_T from X to H^s_sigma x L2_t H^(s-1)_sigma with weight nu^-1. Let C_s be a native safe Sobolev constant for ||B_raw(v,h)||_{H^(s-1)} <= C_s ||v||_{H^s} ||h||_{H^s}; this follows from H^(s-1) being an algebra and the bounded Leray projection once the physical Fourier conventions and Sobolev multiplication are calibrated. Let C_tr be the uniform trace estimate ||x||_{C_t H^s} <= C_tr ||x||_X for all x in X, obtained from the linear Stokes estimates. With the scalar inhomogeneous energy budget and its full native transport one can take C_tr=exp(nu T) in the indicated graph norm; otherwise keep the actual proved finite constant.

For Q(u,h)=S_T^-1(0,-B_sym(u,h)),

  ||Q(u,h)||_X <= nu^-1/2 C_s C_tr^2 sqrt(T) ||u||_X ||h||_X.

For fixed u let K_u h=Q(u,h)+Q(h,u). Choose 0=t_0<...<t_n=T. Define the prefix projection in Stokes coordinates: at cut 0 use the zero projection; at cut j>=1 keep the whole initial coordinate and restrict the forcing to [0,t_j]. At the final cut it is identity. Pull back these projections to X by S_T. Differences D_j between consecutive cuts are orthogonal; the initial coordinate occurs only in the first block. The forcing components of D_j are supported in the corresponding interval I_j. Because linear Stokes inversion is retarded, K_u is causal for these prefix cuts. Do not truncate velocity paths themselves by characteristic functions, which would generally introduce weak derivative jumps.

For h_j=D_j h, the block output D_j K_u h_j has zero initial trace and forcing equal to the linearized convection restricted to I_j. Therefore

  ||D_j K_u D_j h||_X <= 2 C_s C_tr^2 nu^-1/2 sqrt(|I_j|) ||u||_X ||D_j h||_X.

On the bounded layer ||u||_X<=M, set c=2 C_s C_tr^2 nu^-1/2 M. Choose n>=max(1,ceil(4*c^2*T)) equal intervals (if c=0 choose one). The diagonal perturbation has norm <=1/2, by the orthogonal norm sum. This provides an explicit finite cell count uniform on the bounded layer, with all constants depending only on the context and M. The off-diagonal past interaction is strictly advancing. Apply the existing GGHFiniteCellDecomposition receiver after proving every cut field; with D the diagonal, P=K_u-D, and H=(I-D)^-1 P, H^n=0 and

  R_u=(sum_{j=0}^{n-1} H^j)(I-D)^-1,
  ||R_u|| <= 2 sum_{j=0}^{n-1} (2||P||)^j,
  ||P|| <= 2||Q|| M + 1/2.

This produces a bounded-layer response estimate, not a bound for an arbitrary canonical orbit. The midpoint identity L_{(u+v)/2}(u-v)=F(u)-F(v) then gives Cauchy continuation for bounded witnesses whose data converge. The same safe product estimate makes ||Q||=O(sqrt(T)) on uniformly short horizons after the uniform linear trace constant is established, so local existence and fixed-horizon small-data admission use the existing contraction receiver. The critical L4 fractional product route remains a separate optional stronger analytic construction, not a prerequisite of this safe finite-cell argument.

Acceptance requirements before claiming this bridge: actual X/Y and trace isometry, native Sobolev product bound for each domain and s, precise orthogonal cut identities including initial block, causality, strict diagonal bound, both inverse laws, layer uniformity. All remain subject to source/type matching and formal proof. In particular S1 gives no uniform graph bound GGH-0829 and no uniform orbit floor GGH-0848.

## S2. Sobolev-level invariant weighted graph numerator (AB59 extension candidate)

Owners: GGH-0851–0860, 0861–0870, 0881–0890, 0921–0930. Legacy: AB59, AB60, AB61, AB63, AB64. The original AB63 is scoped to the registered critical graph; do not silently substitute the safe analogue below for that conjecture.

Use the actual native inhomogeneous Stokes norm at a level r, with the same physical Fourier eigenvalue lambda=|xi|^2 (unit torus xi=2*pi*k):

  ||u||_{X_r}²=||a||_{H^r}²+nu^-1 int_0^T ||f||_{H^(r-1)}² dt,
  a=tr_0 u, f=u_t+nu A u.

For r+d/2>0, define a self-adjoint positive graph multiplier W_{r,d} by conjugating the coordinate multiplier w_{r,d}(xi)=(1+lambda)^(-(r+d/2)) on both coordinates through S_T. Its operator norm is at most one; it has strictly positive quadratic form on nonzero paths since w>0 a.e. The exact weighted numerator is

  E_W(u)=<u,W_{r,d}u>_{X_r}
       =||a||_{H^(-d/2)}² + nu^-1 int_0^T ||f||_{H^(-d/2-1)}² dt.

Thus the right side is independent of r whenever the SAME trajectory and its actual Stokes coordinates belong to both levels. At r=d/2-1 the weight exponent is d-1, exactly the registered AB59 weight. At each safe s>d/2+1, the modified weight retains the same physical numerator, without assuming any critical-to-safe continuation theorem. This is a coordinate identity, not a claim that arbitrary solutions exist in both levels.

On an already-admitted unforced ordinary strong trajectory, f=-B_raw(u,u). Leray has norm <=1 in frequency coordinates and Fourier transformation of the L1 product gives

  abs(B_hat(u,u)(xi)) <= C_F ||u||_2 ||grad u||_2.

Since the lattice sum or Euclidean integral of (1+lambda)^(-d/2-1) is finite (decay |xi|^(-d-2) at infinity, inhomogeneous boundedness at zero),

  ||f||_{H^(-d/2-1)}² <= C_{d,Omega} ||u||_2² ||grad u||_2².

Apply the actual unforced energy equality ||u(t)||_2²+2nu int_0^t ||grad u||_2²=||a||_2² to get

  E_W(u) <= ||a||_2² + C_{d,Omega} ||a||_2^4/(2nu²).

The constant may absorb Fourier normalization and vector-component factors. On a radial segment a=lambda A, lambda in [lambda0,1], A!=0, this yields independent upper C_E and lower c_E=lambda0²||A||_{H^(-d/2)}²>0 from the initial trace. In particular for the actual safe-level quotient

  q_s(a)=E_W(u_a)/||u_a||_{X_s}² in (0,1],
  c_E/||u_a||_{X_s}² <= q_s(a) <= C_E/||u_a||_{X_s}².

This reproduces the AB60 escape-coordinate mechanism directly in the safe graph if S1, energy, native Fourier calibration and chart are supplied. By applying AB61's abstract differentiation to W_{s,d}, the new safe flux is

  Dflux_s(a)=[-Dq_s(a)[a]]_+/phi(q_s(a)).

The denominator of q_s changes with s. The critical AB63 estimate is NOT automatically an estimate for Dflux_s. To use the safe route, prove an independent locally bounded ambient K_s on all nonzero H^s_sigma (or sufficient independently finite oriented flux integral on the first radial component for each prescribed H^s datum). If this is proved and all safe native interfaces are supplied, AB64's argument applies in the safe Hilbert data space; no smooth-to-safe density upgrade is then needed. The registered critical AB63 and its scope remain unchanged. No new sufficient provider has been discharged. GGH-0888/0889 remain open.

## S3. Quantifier contract for contextwise route selection

A_floor(i,a) means existence of an eta(i,a)>0 before quantifying all certificate times of the actual orbit, with the zero residual case automatic. A direct, finite-packet or spectral donor is only a sufficient way to prove this predicate. Do not require a fixed finite library index along the whole orbit.

B_K(i,S) is the original AB63-type ambient local boundedness condition for the selected observable and data class; B_path(i,A) is independently finite oriented flux integral along the admitted initial radial component, with the actual first endpoint included as an improper integration bound. The B receiver has a separate local-admission, chart, observable, bounded-layer continuation and native-soundness contract. Both receiver theorems can be proved with their premises explicit before the corresponding provider is established.

The actual assembly gate is a proof of a quantified disjunction of covered instances (or an equivalent justified partition of contexts/data), not a checklist of 1000 completed milestones. Universal Route A registration GGH-0850 is not a premise of mixed-route assembly; a scoped proof instance may be used. Likewise the path alternative need not first prove a class-wide ambient K. No universal route is currently established.
