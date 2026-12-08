# NSE smallness, decomposition, and 2D3C identity atlas

**Branch:** `main`  
**Classification:** `STATIC_PDE_STRONG_IDENTITY_ADDENDUM`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** mixed and explicitly itemized. The zero-datum endpoint is
an actual Lean theorem; the smooth critical and 2D3C roots have conditional
Lean receivers and B-Tier mathematical derivations; `NSE_NOH` itself is a
frozen goal proposition, not an unconditional theorem.

Primary sources:

```text
LeanCutout/Library/C_INF_SIGMA_ZERO_SMALL_433_v0_2_1_ZERO_FIX1/
LeanCutout/Library/NSE_NOH_CACHED_FIX16/
LeanCutout/Library/NSE_NOH_N02_A_TIER_CANDIDATE_v0_1_1_FASTCACHE/
```

This register separates three distinct regularity mechanisms:

```text
critical homogeneous H^(1/2) smallness;
large 2D3C base plus small anisotropic remainder;
exact coordinate-invariant L2 reduction to 2D NSE plus a passive scalar.
```

They overlap but are not interchangeable.

---

## 1. Endpoint-independent zero datum

Source:

```text
CInfSmall/ZeroUniqueness.lean
```

The exact theorem is:

```lean
CInfSmall.ZeroMilestone.ZERO_DATUM_GLOBAL_REGULARITY
  {nu : Real} (hnu : 0 < nu) :
  GlobalConclusion nu 0.
```

No `AnalyticEndpoints` package is an argument. The selected velocity and
pressure are zero. The unrestricted Leray-Hopf uniqueness proof uses the
zero-start energy inequality and nonnegative dissipation to force the energy to
vanish.

The related calibration theorem gives one explicit datum in every positive
viscosity/smallness context:

```lean
ZERO_SMALL_DATUM_CALIBRATION.
```

Strength class:

```text
exact theorem for the singleton datum {0};
not a nonzero small-data class;
not a proof of the complete critical root.
```

---

## 2. Smooth critical smallness class

On the normalized unit three-torus, with

```text
Lambda = (-Delta)^(1/2),
lambda_k = 2*pi*|k|,
```

define

```text
K_nu = {u0 in C-infinity_(sigma,0) :
          ||u0||_(dot H^(1/2)) < nu/(8*C3^3)}.
```

The B-Tier target is:

```text
u > 0 and u0 in K_nu
  -> one actual global smooth unforced NSE solution;
  -> strong H^m initial trace for every finite m;
  -> uniqueness against every Leray-Hopf competitor.
```

The critical energy identity is

```text
1/2 d/dt ||u||_(dot H^(1/2))^2
  + nu ||u||_(dot H^(3/2))^2
  = - integral ((u dot grad)u) dot Lambda u.
```

The physical trilinear estimate is

```text
|integral ((u dot grad)u) dot Lambda u|
  <= C3^3 ||u||_(dot H^(1/2))
           ||u||_(dot H^(3/2))^2.
```

A first-exit argument preserves critical smallness and gives:

```text
E(t)^2 + (3nu/2) integral_0^t D(s)^2 ds <= E(0)^2;
E(t)^2 <= exp(-6*pi^2*nu*t) E(0)^2.
```

Fourier interpolation then yields the Serrin control

```text
integral_0^infinity ||u(t)||_6^4 dt
  <= (2*C6^4/(3nu)) E(0)^4.
```

This is established before continuation. The ordinary H1 differential
inequality and Gronwall then exclude finite maximal lifespan. The same Serrin
coefficient gives unrestricted Leray-Hopf uniqueness by relative energy.

The mathematical chain is:

```text
periodic H^(1/2)->L3 and H1->L6
+ local H1 existence and persistence
+ actual critical PDE pairing
+ first-exit absorption
+ L4_t L6_x Serrin control
+ H1 continuation
+ relative-energy uniqueness
--------------------------------
global smooth critical-small conclusion.
```

---

## 3. Conditional Lean root for critical smallness

Prepared source:

```lean
CInfSmall.C_INF_SIGMA_ZERO_SMALL_GLOBAL_REGULARITY_OF_ENDPOINTS
```

has type:

```text
AnalyticEndpoints C3 C6
+ nu > 0
+ SmallDatum nu C3 u0
--------------------------------
GlobalConclusion nu u0.
```

The theorem assembles:

```text
local existence;
physical realization;
Sobolev data;
finite Serrin control;
continuation;
smooth trace;
weak-strong uniqueness.
```

The full `AnalyticEndpoints` inhabitant is not constructed in this package.
Therefore:

```text
conditional Lean receiver = present;
B-Tier mathematical derivation = present;
unconditional current Lean root = not established.
```

The accompanying A-Tier status file also records a smoothness-order correction:
`ContDiff Real infty` is the intended C-infinity order, whereas `top` denotes
the stronger analytic order in that environment. Historical verification of
the earlier analytic definitions does not certify the corrected C-infinity
formulation.

---

## 4. Frozen decomposition admission

For coordinate `j`, let `Pi_j` average in the `x_j` direction and write

```text
a_j = Pi_j u0;
r_j = (I-Pi_j)u0;
D_j = ||partial_j u0||_2;
G0  = ||grad u0||_2;
B_j = ||a_j||_2.
```

The preserved smooth decomposition criterion is:

```text
there exist fixed c,Cd > 0 such that
for every nu > 0 and smooth solenoidal mean-zero u0,

  [there exists j,
   sqrt(D_j*G0) * exp(Cd*B_j^2/nu^2) < c*nu]

  -> Global_nu(u0).
```

This is the project statement `NSE_DECOMP_SMOOTH_SMALL`.

The elementary admission reduction is exact:

```text
||r_j||_2 <= (2*pi)^(-1) D_j;
||grad r_j||_2 <= G0;
||r_j||_(dot H^(1/2))
  <= (2*pi)^(-1/2) sqrt(D_j*G0).
```

The same remainder is controlled in the anisotropic
`H_j^(1/3,1/6)` norm by a fixed geometric multiple of the critical norm.

---

## 5. Independent 2D3C base, not instantaneous projection

The large base is an **independent** global 2D3C evolution `V` with initial
value `a_j`, not the instantaneous projection `Pi_j u(t)` of the unknown 3D
solution.

For `j=3`, the horizontal components solve two-dimensional NSE and the third
component solves passive advection-diffusion. The remainder `z=u-V` solves the
perturbed 3D equation.

Under the anisotropic exponential smallness criterion, the remainder belongs
to the stability class

```text
L4_t H_j^(2/3,1/3)
intersection
L-infinity_t H_j^(1/3,1/6).
```

The anisotropic embedding

```text
H_j^(2/3,1/3)(T3) -> L6(T3)
```

puts `z` in `L4_t L6_x`, while the 2D3C base has the same local-in-time Serrin
control. Therefore `u=V+z` lies in `L4(0,T;L6)` on every finite interval, which
feeds the H1 continuation and unrestricted uniqueness argument.

The corrected projected equation is:

```text
v = Pi_j u,
w = (I-Pi_j)u,

partial_t v - nu Delta_h v + P(v dot grad v)
  = -P Pi_j(w dot grad w).
```

The forcing on the right generally does not vanish. Thus:

```text
Pi_j u(t) is not asserted to be autonomous;
Pi_j z(0)=0 does not imply Pi_j z(t)=0.
```

This correction preserves the theorem statement while removing a false
shortcut.

---

## 6. The critical-small and decomposition classes are incomparable

Let `D_nu` be the smooth derivative/decomposition class and `K_nu` the critical
smallness class.

The B-Tier register proves:

```text
K_nu subset REGULAR;
D_nu subset REGULAR;
K_nu union D_nu subset REGULAR.
```

It also gives explicit noninclusions.

### `K_nu` is not contained in `D_nu`

A high-frequency family can keep the critical norm uniformly small while every
directional derivative admission grows like `sqrt(n)`.

### `D_nu` is not contained in `K_nu`

The shear

```text
u_A = (A sin(2*pi*x2), 0, 0)
```

has `partial_3 u_A = 0`, so the directional factor vanishes for `j=3`, while
its critical norm grows without bound as `|A|` grows.

### Genuinely three-dimensional members

For each fixed large 2D amplitude `A`, data of the form

```text
(A sin(2*pi*x2),
 epsilon sin(2*pi*x3),
 epsilon sin(2*pi*x1))
```

belong to the decomposition class for sufficiently small nonzero `epsilon`.
Thus the class is not merely the exactly coordinate-independent subspace.

---

## 7. Exact coordinate-invariant L2 target `NSE_NOH`

The frozen target is:

```lean
def NSE_NOH : Prop :=
  forall nu > 0,
  forall a : L2Vector 3,
    WeakDivergenceFree 3 a ->
    WeakX1Invariant a ->
    Nonempty (NOHSolution nu a).
```

`WeakX1Invariant` is the vector-valued distributional condition
`partial_(x1) a = 0`. The desired solution has:

```text
continuous L2 trace to the initial datum;
positive-time smooth velocity and pressure;
actual unforced three-dimensional NSE equations;
energy equality;
preserved x1 invariance.
```

The source explicitly labels `NSE_NOH` as a proposition defining a goal, not an
established theorem.

---

## 8. Conditional 2D3C assembly for `NSE_NOH`

The source defines `AnalyticPorts` with four independent providers:

```text
invariantSplit:
  distributional x1-invariant L2 datum
  -> scalar plus planar-vector SplitData;

planarGlobalSmooth:
  global two-dimensional L2 NSE flow;

passiveGlobalSmooth:
  global passive scalar transported by the actual planar velocity;

reconstruct3D:
  exact three-dimensional lift, trace, invariance, PDE, and energy identity.
```

The theorem

```lean
NSE_NOH.from_analytic_ports (P : AnalyticPorts) : NSE_NOH
```

is a genuine term-level conditional assembly:

```text
SplitData
+ global planar flow
+ global passive scalar
+ exact lift
-----------------------
NOHSolution.
```

It does not construct any of the four ports.

---

## 9. Spectral split subspine

The N02 spectral modules establish, at the coefficient level:

```text
zero-first-coordinate Fourier support;
extract/lift mutual inverses;
uniqueness of scalar and planar-vector components;
full Fourier divergence-free iff planar-vector divergence-free;
exact finite-window energy splitting.
```

The recorded earlier module had a native Lean 4.33.0 conditional work pass with
standard-only axiom reports for its exact declarations. The later split module's
status file explicitly retained these unresolved physical bridges:

```text
WeakX1Invariant -> Fourier support;
Fourier coefficients and Parseval for physical L2Vector 3;
coefficient split -> physical SplitData with AE equality and mass identity;
global planar L2 NSE;
global passive scalar;
three-dimensional physical reconstruction.
```

Therefore coefficient-level splitting is not yet the physical `invariantSplit`
field, and no unconditional `NSE_NOH` theorem follows.

---

## 10. Relation between the three mechanisms

```text
zero datum:
  exact singleton theorem;

critical-small smooth data:
  perturbative three-dimensional absorption around zero;

smooth decomposition data:
  large independent 2D3C base plus a small anisotropic remainder;

NSE_NOH:
  exact coordinate-invariant rough L2 data, reduced completely to 2D NSE
  and a passive scalar after physical split/reconstruction ports.
```

Exactly coordinate-independent smooth data have `D_j=0` and enter the smooth
decomposition class automatically. This does not identify the smooth
decomposition theorem with the full rough `NSE_NOH` theorem:

```text
smooth versus L2 initial data;
approximate versus exact invariance;
anisotropic perturbation versus exact reduction;
Serrin continuation versus full physical L2 split and trace reconstruction.
```

---

## 11. Strength and evidence classification

| Item | Strength class | Current boundary |
|---|---|---|
| `ZERO_DATUM_GLOBAL_REGULARITY` | exact theorem | Singleton datum only. |
| Critical energy/Serrin derivation | B-Tier analytical theorem | Current Lean root retains `AnalyticEndpoints`. |
| `C_INF..._OF_ENDPOINTS` | receiver | Does not construct the endpoints. |
| `NSE_DECOMP_SMOOTH_SMALL` | B-Tier regularity theorem | No current complete Lean formal closure. |
| Critical-small/decomposition noninclusions | exact B-Tier examples | Class geometry only. |
| `NSE_NOH` | frozen target proposition | Not an unconditional theorem. |
| `from_analytic_ports` | receiver | Four physical ports remain explicit. |
| N02 coefficient split | exact spectral algebra | Physical Fourier/Parseval/split bridges remain open. |

---

## 12. Anti-overstatement rules

Do not infer:

```text
smooth critical B-Tier derivation -> current unconditional Lean root;
zero-datum theorem -> nonzero small-data theorem;
coefficient split -> physical L2 SplitData;
Pi_j z(0)=0 -> Pi_j z(t)=0;
large 2D3C admission -> all smooth data;
NSE_NOH proposition -> theorem;
conditional native work pass -> final certification.
```

No assistant-local Lean, Lake, kernel audit, hashing, worker assignment, or
native request was performed for this atlas.
