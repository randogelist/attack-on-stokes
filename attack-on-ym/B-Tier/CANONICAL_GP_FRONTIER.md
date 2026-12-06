# Canonical GP frontier and the remaining physical obstruction

Status: B-Tier analytical derivation; Lean receiving/scale source prepared,
not compiled. No new research axiom. No change to the parent MMSM goal.
The original native work pass at 8446ba6 does not verify this revision.

## 1. Canonical scale removal

Use the fixed obstructed datum d and the canonical Fourierman witness W
from the earlier reduction. The original NSE contract excludes the zero
datum (globalSmoothNSE_zero), so its physical L² energy is strictly
positive by Fourier uniqueness. Thus M = ||u0||_2^4/(2ν) > 0.

For a0 > 0 set e_n = sqrt(sqrt(M a0 / max(1,D_n))), a_n = a0/e_n².
The max merely makes the scale well-defined at the initial finite cutoffs,
in fixed numerical units; it is D_n on the tail. Then e_n > 0,
e_n → 0, a_n → ∞, a_n e_n² = a0, and eventually D_n e_n⁴ = M a0.
All scale selection and its decay follow from the divergence theorem.
CanonicalGPScales.lean prepares this construction using literal native data.

## 2. Remove eventual admission and strong quadratic persistence

For a fixed actual physical reversible transfer realization, write X_n
for the physical GP readout at a_n, 0 ≤ X_n ≤ 1. Define S_n =
{ X_n ≥ 1-e_n }, p_n = μ(S_n), J = the stationary joint law at fixed
physical time τ > 0, and I_n = ∫_{S_n×X}(1-X_n(y)) dJ(x,y).

The elementary inequality e_n J(S_n×S_n^c) ≤ I_n holds for any event
selected by this threshold; it needs no uniform event mass lower bound.
A positive gap Δ implies for every n with 0 < p_n < 1,

    I_n ≥ e_n p_n(1-p_n)(1-exp(-τΔ)).

Hence the only needed quantitative physical input in this version is
the following cofinal assertion: for every δ>0 and every N, some n≥N
has 0<p_n<1 and I_n < δ e_n p_n(1-p_n).

This is weaker than requiring an entire tail of O(e_n²) conditional
persistence plus p_n≤1/2. It also removes that eventual event-mass
admission requirement. GPFrontier.lean prepares the receiving theorem
NSE_YM_COFINAL_GP_GAP_COLLAPSE. The actual readout identification and the
cofinal estimate remain unproved. A measurable bounded readout does not
by itself certify a physical curvature observable.

## 3. Alternative: clipped-increment relative transfer (B-Tier)

Absolute conditional first moments can be too strong: by stationarity,
the conditional mean deficit at the later time on a lower-tail event
cannot be less than the initial conditional mean on that same event.
One can avoid this extraneous constraint by measuring relative motion
through a band of GP thresholds.

Let Z_n=1-X_n and let 0≤l<r≤1. Set C_n(x)=min(r,max(l,Z_n(x))).
For t∈[l,r], let S_t={Z_n≤t}, p(t)=μ(S_t), and
q(t)=J(S_t×S_t^c). By the scalar layer-cake identity and reversibility,

    ∫_l^r q(t) dt = (1/2) E_J |C_n(x)-C_n(y)|,
    ∫_l^r p(t)(1-p(t)) dt
       = (1/2) E_{μ⊗μ}|C_n(x)-C_n(y)|.

These follow by integrating the crossing indicator over t, then using
symmetry to replace the one-sided positive difference by half the
absolute difference. Consequently, whenever the denominator is positive,

    K_n(l,r) =
      E_J |C_n(x)-C_n(y)| / E_{μ⊗μ}|C_n(x)-C_n(y)|

is the p(t)(1-p(t))-weighted mean of normalized conductances over the
band. The spectral inequality implies

    K_n(l,r) ≥ 1-exp(-τΔ)    (every positive spectral lower bound Δ).

Thus an NSE-driven sequence of actual GP bands with liminf K_n=0
suffices for gap collapse. This avoids choosing a single distinguished
rare event and requires no fixed threshold or O(e_n²) absolute mean.
The new research route is NSE_YM_CLIPPED_INCREMENT_TRANSFER:
derive this estimate from actual quantum gauge dynamics. It is not
deduced from the classical NSE obstruction here.

## 4. Strong independence test: actual classical GP kinematics

The prior two-state test used arbitrary bounded readouts. Even exact
classical GP kinematics cannot by itself determine quantum persistence.
On a unit three-torus choose nonzero smooth divergence-free shear
u_k=(0,sin(2π k x1),0) and one fixed norm-one Abelian generator T of
su(2). Let B_k=u_k^flat T, k≥1. Its nonzero curvature is an eigenform
of the covariant Hodge Laplacian in the neutral sector, with eigenvalue
λ_k=(2π k)². Thus the exact classical readout is

    X_a(B_k)=f(a/λ_k),   f(s)=(1+3s)/(1+s)^3.

Put probability μ(B_k)=2^(-k) on the countable labelled configuration
space and use the reversible refresh transfer

    T_t=e^(-mt) I + (1-e^(-mt)) P_const,  m>0.

It has unique stationary vacuum, is positive and self-adjoint, and has
exact gap m. Its stationary joint law is
J_t=e^(-mt) diag_*(μ)+(1-e^(-mt)) μ⊗μ.

For every finite a>0 and 0<e<1 the tail event {X_a≥1-e} has positive
probability, since λ_k tends to infinity. Along any a_n→∞ and e_n→0,
X_{a_n}(B_k)→0 for each k, hence the event probabilities tend to zero.
Nevertheless every nontrivial event has normalized conductance
1-e^(-mτ), and every nonconstant clipped readout has K_n=1-e^(-mτ).
In particular conditional deficit b_n is bounded below by
(1-e^(-mτ))(1-∫X_{a_n} dμ), which tends to 1-e^(-mτ)>0.

This is an abstract reversible model of actual classical curvature
readouts, NOT a continuum Yang-Mills theory, and not a counterexample
to the Yang-Mills conjecture. It rules out a purely kinematic or
probability-theoretic deduction of physical persistence, even with exact
classical GP spectral formulas and nonempty rare events.

## 5. Compactness obstruction to the proposed route

If the actual GP observable is defined for μ-almost every configuration
by a finite curvature spectral probability measure, then X_a→0
pointwise as a→∞ by dominated convergence. Thus p_n→0. In the complete
Markov realization the unit centered indicators ψ_n are weakly null:
for any g∈L²(μ), the inner product tends to zero by absolute continuity
of the integral of |g|² on S_n and the vanishing constant component.
If T_τ is compact on the vacuum-orthogonal physical Hilbert space,
T_τ ψ_n→0 in norm, hence conductance tends to 1, not 0.
A valid rare-event route must therefore escape this compact regime,
for instance through a genuinely noncompact physical continuum/infinite
volume sector. This is conditional on the stated readout regularity,
not an assertion that the actual physical YM transfer is compact.

## 6. Status and exact target

The desired physical endpoint remains the implication from literal
NSE_B failure alone to absence of the physical Yang-Mills mass gap.
The present axiomatic interface does not specify the interacting gauge
dynamics sufficiently to prove it. In particular there is no theorem
identifying the three-torus classical occupation law with the four-
dimensional quantum vacuum joint law. A mass gap obstruction for one
identified realization also needs the appropriate universal or unique
physical identification to address the full Clay conjecture.

Do not turn either CofinalGPJointDefect or clipped-increment transfer
into an asserted research axiom. They are open mathematical targets.
The only newly authorized custom axiom remains AX_NSE_B_T3_OBSTRUCTION.
No execution, final certification, hashing, or provider-pin change.
