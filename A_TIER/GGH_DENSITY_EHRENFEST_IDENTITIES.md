# GGH representation, density, null-frontier, and Ehrenfest identity atlas

**Branch:** `main`  
**Classification:** `STATIC_STRONG_IDENTITY_ADDENDUM`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** mixed B-Tier theorem architecture and source-bound
historical support. The common M1–M6 tree, DU, EH, quantitative action
extensions, and terminal M7/M8 branches must retain their exact individual
evidence boundaries. This register is not a native work pass or final
certification.

Primary sources:

```text
endpoints/MAIN_FRONTIER.txt
endpoints/MAIN_FRONTIER.json
endpoints/EDGE_REGISTER.txt
endpoints/M6_ACTION_FRONTIER_B_TIER.md
endpoints/GGH_ENDPOINT.txt
B-Tier.txt.
```

This addendum separates four concepts frequently conflated in informal
summaries:

```text
representation of already regular data;
universal exact admission of all smooth data;
measure-null accessible frontiers;
existence of an actual obstruction endpoint.
```

Only the first is part of the common structural GGH tree. Universal admission
and actual obstruction are complementary terminal conjectures. Nullity of the
accessible frontier does not decide which branch is true.

---

# 1. Two compatible GGH levels

For one fixed calibrated context `(d, Ω, ν, T)`, let:

```text
S      = smooth solenoidal data core;
H_c    = critical data Hilbert space;
X_T    = complete Stokes graph Hilbert space;
D_T^c  = actual critical data admitted through T;
D_T    = D_T^c ∩ S;
W_T∞   = admitted representatives with smooth readout;
Qrep_T = W_T∞ modulo equality of readout.
```

The project distinguishes:

```text
GGH_rep∞ = Qrep_T
  the quotient of admitted smooth-readout representatives;

GGH_H = X_T
  the complete ambient trajectory Hilbert space.
```

The regular solution manifold is a nonlinear subset of `X_T`. It is not claimed
to be a Hilbert vector space. The raw witness readout need not be injective.

---

# 2. M1–M3: exact quotient/readout identity on admitted data

## 2.1 Surjective representation of the admitted domain

On the quotient, the readout map

```text
π̄ : Qrep_T -> D_T
```

is onto by representation completeness for already regular trajectories.

After choosing one regular fallback seed, define a total retraction

```text
P_T : S -> D_T
```

which fixes admitted data and sends nonadmitted data to the seed. Then

```text
Γ_T = π̄^(-1) ∘ P_T
```

is a total surjection from `S` onto `Qrep_T`.

This is not universal exact-data coverage. For a nonadmitted datum `a`, the
readout of `Γ_T(a)` is the fallback datum `P_T(a)`, not `a`.

## 2.2 Readout fidelity

The quotient readout is injective and has image exactly `D_T`. The exact
relations are:

```text
image(π̄) = D_T;
π̄ ∘ Γ_T = P_T;
π̄(Γ_T(a)) = a ↔ a ∈ D_T;
Γ_T restricted to D_T and π̄ are mutually inverse.
```

Thus:

```text
Qrep_T ≃ D_T
```

as the represented admitted set. This pointwise isomorphism is not an
isomorphism between `Qrep_T` and the entire ambient smooth data space unless
universal admission is separately proved.

## 2.3 Ordinary NSE soundness

Every admitted representative certifies an actual ordinary unforced NSE
trajectory through `T` with its exact initial readout. Restricting to smooth
readouts gives ordinary smooth-data regularity in the registered physical
class.

An arbitrary ambient Hilbert vector, an uncalibrated graph hit, a modified NSE
solution, or the original input to the fallback retraction does not
automatically solve the ordinary NSE.

---

# 3. M4: global graph-Hilbert identity

The ambient graph is calibrated through the Stokes isometry, heat lift `E`, and
continuous symmetric bilinear Duhamel product `Q`:

```text
F(u) = u - Q(u,u);
F(u) = E a ↔ exact NSE graph hit at datum a.
```

The linearized graph map and response are:

```text
L_u h = h - Q(u,h) - Q(h,u);
R_u   = L_u^(-1).
```

The common construction supplies finite orthogonal time cuts, causal
advancement, local diagonal smallness, and a complete graph Hilbert structure
at fixed horizon.

The identity is an ambient analytic realization. It does not assert that every
smooth datum has a graph hit.

---

# 4. M5: transported smooth Frechet Lie algebra

The smooth data core has the vector-field bracket

```text
[h,k] = (h·∇)k - (k·∇)h.
```

At an admitted datum `a`, the differential of the native solution chart is

```text
J_a = D U_T(a) = R_{u_a} E,
```

with exact trace identity

```text
trace ∘ J_a = Id.
```

On the smooth tangent fibre `g_a = J_a(S)`, transport the bracket by

```text
[J_a h, J_a k]_a = J_a [h,k].
```

Jacobi, antisymmetry, continuity in the Frechet topology, and the adjoint
representation are transported through this isomorphism.

This does not make the admitted set closed under vector addition and does not
extend the bracket continuously to the full critical Hilbert completion.

---

# 5. M6.1–M6.3: three exact density levels

## 5.1 Smooth ambient reference-path density

The calibrated Stokes-coordinate isometry transports smooth datum/forcing
pairs to a dense smooth reference-path core:

```text
closure_X(X_T∞) = X_T.
```

For the heat subspace:

```text
closure_X(E(S)) = E(H_c).
```

Since the heat image is closed, this is not a claim that `E(S)` is dense in all
of `X_T`.

## 5.2 Smooth tangent density

At an admitted datum, `J_a` extends continuously to `H_c` and is bounded below
because `trace ∘ J_a = Id`. Hence

```text
T_a^c = J_a(H_c)
```

is a closed Hilbert tangent fibre and

```text
closure_X(J_a(S)) = J_a(H_c).
```

This is density of smooth tangent directions, not continuity of the Lie bracket
in the Hilbert tangent norm.

## 5.3 Relative density of admitted smooth data

If `D_T^c` is open in `H_c`, `S` is dense in `H_c`, and the solution chart is
continuous, then:

```text
closure within D_T^c of (D_T^c ∩ S) = D_T^c.
```

The corresponding exact smooth-readout solution trajectories are dense inside
the admitted critical solution manifold.

The stronger statement

```text
closure in the ambient smooth Frechet space of D_T = S
```

is not supplied.

---

# 6. M6.4–M6.7: null accessible-frontier identity

For a unit direction `θ`, define the logarithmic radial admission set

```text
U_θ = {τ : exp(τ) θ ∈ D_T}.
```

Finite-horizon openness makes `U_θ` open in `R`. It is a disjoint countable
union of open intervals. The finite left and right endpoints form a countable
set `F_θ`.

The accessible radial frontier is:

```text
F_acc = {exp(τ) θ : τ ∈ F_θ}.
```

For every positive-dimensional finite-dimensional linear section `V`, the
B-Tier theorem architecture establishes:

```text
V ∩ F_acc is Borel;
Leb_V(V ∩ F_acc) = 0.
```

The proof uses rational anchors, semicontinuity of interval endpoints,
measurable endpoint graphs, and finite-dimensional polar or affine Fubini
coordinates.

This theorem uses openness only. It does not require:

```text
an actual singular datum;
nonemptiness of F_acc;
universal coverage;
a globally continuous total retraction;
an infinite-dimensional Lebesgue measure.
```

The set `F_acc` need not be the entire topological boundary or the entire
nonadmitted remainder. Null accessible frontier does not imply the complement
of `D_T` is null, meagre, countable, or empty.

---

# 7. Quantitative action response

The M6 action extension defines, at critical exponent `α`,

```text
A_T(u) = ∫_0^T ||u(t)||_(H^α)^4 dt;
Z_T(u) = D^4 ν^(-3) A_T(u).
```

The response inverse obeys the single-exponential estimate

```text
||R_u|| ≤ 4 exp(νT + 109 Z_T(u)).
```

This refines the finite-cell response bound. It is an a priori estimate on an
already existing inverse, not an independent solvability assumption.

---

# 8. Quantitative boundary-action identity

For admitted `a`, solution `u=U_T(a)`, and an actual missing datum `a_*`, let

```text
δ = ||a-a_*||.
```

The response lower bound and exponential upper bound yield:

```text
Z_T(u) ≥ (1/109)
  [ log(1/(8 sqrt(κ_T δ))) - νT ]_+.
```

Equivalently, distance to a missing point has an exponential lower bound in
terms of action.

This is a necessary lower bound for action near an actual missing datum. It does
not construct the missing datum and does not provide an action upper bound.

Proposed endpoint name:

```text
GGH_LOGARITHMIC_BOUNDARY_ACTION.
```

---

# 9. Action compactification identity

On the admitted domain, graph norm and critical action control one another on
bounded data. Extending the action by `+∞` off the admitted domain gives

```text
Zbar_T : ambient data -> [0,+∞].
```

The B-Tier derivation establishes:

```text
D_T = {a : Zbar_T(a) < ∞};
Zbar_T is continuous in the compactified order topology;
finite action sublevels are ambient closed;
on compact data sets, finite sublevels are compact inside D_T.
```

This is an exact topological description of admission by finite action. It is
not a compactness theorem for all infinite-dimensional action balls.

Proposed endpoint name:

```text
GGH_ACTION_COMPACTIFIED_ADMISSION.
```

---

# 10. Flat global admission gauge

On the admitted domain, define

```text
χ_T(a) = exp(-Z_T(a)^2),
```

and set `χ_T=0` off the admitted domain.

Using all-order response bounds and flatness of the scalar exponential, the
B-Tier derivation obtains a globally smooth gauge with:

```text
χ_T > 0 exactly on D_T;
all Frechet derivatives extend continuously by zero;
every derivative is globally bounded;
χ_T is flat on the complement.
```

A simpler global Lipschitz gauge is `exp(-110 Zbar_T)`.

This does not prove `D_T=S`, does not make the gauge analytic across a frontier,
and does not supply an algorithm for deciding whether `χ_T(a)>0`.

Proposed endpoint name:

```text
GGH_GLOBAL_FLAT_ADMISSION_GAUGE.
```

---

# 11. DU: constructive/obstructive duality

Assume small-data admission and openness in one calibrated context. Define:

```text
GGH_C : D_T = S;
GGH_O : F_acc is nonempty.
```

A missing nonzero datum yields a first finite endpoint along its positive ray.
Conversely every accessible endpoint is outside the open admitted set.
Therefore:

```text
GGH_C ↔ not GGH_O.
```

Across all required contexts, universal exact coverage is equivalent to the
absence of an accessible obstruction in every context.

Named support roots include:

```text
GGH_MISSING_DATUM_FIRST_OBSTRUCTION
GGH_CONSTRUCTIVE_IFF_NOT_OBSTRUCTIVE
GGH_GLOBAL_BRANCH_ASSEMBLY.
```

The equivalence chooses no branch. It does not prove universal coverage or
produce an obstruction witness.

---

# 12. EH01–EH02: exact datum-parameter Ehrenfest identity

On a nonzero admitted ray `a_τ = exp(τ) θ`, let `u(τ)` be the exact trajectory,
normalize

```text
ψ = u / ||u||_X,
```

and set

```text
G = R_u Q(u,-).
```

The normalized derivative is:

```text
ψ' = Gψ - <ψ,Gψ> ψ.
```

Decompose:

```text
S_G = (G+G*)/2;
A_G = (G-G*)/2;
P_ψ h = <ψ,h> ψ;
Acal = A_G + [S_G,P_ψ].
```

Then:

```text
Acal* = -Acal;
Acal ψ = ψ'.
```

For every bounded self-adjoint observable `W`,

```text
d/dτ <ψ,Wψ>
  = <ψ,[W,Acal]ψ>
  = <ψ,[W,A_G]ψ>
    + 2( <ψ,(WS_G+S_GW)/2 ψ>
         - <ψ,Wψ><ψ,S_Gψ> ).
```

In the complexification, `H=i Acal` is self-adjoint and

```text
ψ' = -i H ψ.
```

This is an exact Hilbert/operator commutator identity in the logarithmic datum
parameter. It is not a claim that NSE is a physical quantum system.

Named roots include:

```text
GGH_NORMALIZED_EHRENFEST_GENERATOR
GGH_EHRENFEST_EXPECTATION_IDENTITY.
```

---

# 13. EH03: arithmetic escape equivalence

Choose the positive injective weighted Fourier multiplier `W` registered in the
Ehrenfest package and set

```text
q_W = <ψ,Wψ>.
```

On bounded smooth datum paths near a nonzero ambient endpoint, the weighted
numerator is bounded above and below. Hence:

```text
q_W is comparable to ||u||_X^(-2);
q_W -> 0 ↔ ||u||_X -> ∞.
```

At a finite accessible endpoint, openness and bounded-layer closure force graph
norm escape, so `q_W` degenerates to zero.

The endpoint is not admitted, and no bounded sequence of exact witnesses can
approach it.

---

# 14. EH04–EH05: Osgood flux divergence

Let `φ>0` be a fixed Osgood weight satisfying

```text
∫_0^1 ds/φ(s) = ∞,
```

and define

```text
Θ(q) = ∫_q^1 ds/φ(s).
```

Along an admitted interval,

```text
d/dτ Θ(q_W)
  = -<ψ,[W,Acal]ψ> / φ(q_W).
```

Approaching a finite right endpoint `τ_*`, the oriented improper integral
satisfies:

```text
lim_{b -> τ_*^-}
  ∫_{τ0}^b -<ψ,[W,Acal]ψ>/φ(q_W) dτ
  = +∞.
```

The positive-part flux also diverges. At a left endpoint, reverse orientation
and generator sign.

This is a necessary obstruction law. It does not prove that an actual endpoint
exists and does not show the flux finite under universal admission.

---

# 15. M7: constructive branch

The constructive conjecture is:

```text
for every required context, D_T = S.
```

Equivalently every smooth datum has an exact ordinary NSE GGH witness with its
own readout.

In terms of the fallback surjection:

```text
π̄ ∘ Γ_T = Id_S,
```

not merely `π̄ ∘ Γ_T=P_T`.

The AB63/AB64 formulation uses a locally bounded ambient majorant of the
positive normalized Ehrenfest flux. Under native calibration, the Osgood
argument excludes a first endpoint.

A finite interval alone does not bound the flux. Failure of one proposed upper
bound is not an obstruction witness.

---

# 16. M8: obstruction branch

The obstruction conjecture asks for one actual accessible radial endpoint in at
least one required calibrated context:

```text
F_acc is nonempty.
```

Along its admitted side:

```text
||u||_X -> ∞;
q_W -> 0;
the oriented Osgood-renormalized Ehrenfest flux diverges.
```

M6 independently gives finite-dimensional nullity of the accessible frontier.
Thus a genuine obstruction may be nonempty while remaining null in every
finite-dimensional section.

M8 is the negation of universal constructive coverage under DU. The EH law is a
necessary signature of an actual obstruction, not evidence that one exists.

---

# 17. QFB globalization boundary

In the selected periodic three-dimensional normalization:

```text
T_Q(a,ν) = ||a||_2^4 / (4π^2 ν^5) = 2 τ_Q(a,ν).
```

Where an independently proved matching QFB tail and overlap apply, the target
datum's fixed QFB horizon may be used. The horizon must not be varied inside a
differentiation as though fixed.

In contexts without such a tail, use all finite horizons and glue by native
uniqueness. A countable union of fixed-horizon accessible frontiers remains
null in finite-dimensional sections, but need not equal the entire global
nonregular set.

---

# 18. Small critical-data inclusion

The characterization endpoint

```text
GGH_H12_SIGMA_ZERO_SMALL_INCLUSION
```

asks that every real divergence-free mean-zero periodic datum satisfying the
original strict critical smallness condition

```text
C_NL ||a||_(Ḣ^(1/2)) < ν
```

have a global ordinary NSE solution and, on each finite horizon, an actual
strict critical GGH representative with exact readout `a`.

The underlying small-data solution theorem has historical source evidence. The
current GGH adapter and exact representative construction remain separate
obligations.

---

# 19. Forced extensions remain separate

The forced additions are:

```text
M9  FDSN_ALL_DIMENSIONAL_EXTENSION;
M10 FORCED_ANALYTICAL_CRITICAL_COMPENSATION;
M11 PC_D_Q_CRITICAL_THRESHOLD_LINK, optional.
```

M9/M10 do not depend on either unforced terminal branch. The unresolved pure
`R^d`, `d>3` singular lift remains distinct from the exact all-dimensional
forced graph algebra and regular witnesses.

M11 is a structural comparison and is not required by the unforced or forced
main package.

---

# 20. Non-implications and evidence rules

1. `Qrep_T ≃ D_T` does not prove `D_T=S`.
2. A total fallback surjection `S -> Qrep_T` does not preserve the original
   datum outside `D_T`.
3. Smooth reference-path density is not density of regular solutions in all
   smooth data.
4. Relative density inside the admitted manifold is not ambient density of
   admission.
5. Null accessible frontier does not imply empty frontier or null nonadmitted
   remainder.
6. The constructive/obstructive equivalence chooses no branch.
7. The Ehrenfest commutator identity is not a quantum interpretation of NSE.
8. Flux divergence is necessary at an actual endpoint; it does not construct an
   endpoint.
9. A flat admission gauge is not an algorithm deciding regularity.
10. Historical common-tree work passes do not certify new M6 action extensions,
    DU/EH subedges, or terminal branch claims without exact source-bound audits.