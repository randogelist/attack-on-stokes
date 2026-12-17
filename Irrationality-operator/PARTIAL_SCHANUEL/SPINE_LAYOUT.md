# PARTIAL_SCHANUEL — rearranged dependency spine

Branch: main  
Target: PARTIAL_SCHANUEL  
Mode: source architecture / PRELEAN  
Parent input: FDSP2_HYPERTRANSCENDENCE_GERMS  
Evidence status: no promotion; no new native submission

## 1. Frozen endpoint

Fix admissible FDSP₂ data with b >= 2, rho > 0 and lambda > 0. For the branch family f_k on the common connected half-plane D_rho, and a specialization point s₀ in D_rho, put z_k=f_k(s₀).

The frozen target remains the conjunction:

1. (z_k) is Q-linearly independent;
2. for every nonempty finite I subset N,
   trdeg_Q Q(z_k, exp(z_k) : k in I) >= |I|+1;
3. trdeg_Q Q(z_k, exp(z_k) : k in N) = aleph_0.

This is a restricted FDSP₂-generated endpoint, not the universal Schanuel conjecture.

## 2. Revised architecture: two lanes, one root

The former linear spine incorrectly made the differential-Ax route look like a prerequisite for the entire endpoint. It is not. Split the proof into an Ax-free value lane and an optional/parallel mixed-observation lane.

### Lane V — Ax-free universal value independence

`Core_uncompiled.branchGerms_independent` already supplies algebraic independence over C of the full analytic-germ sequence (f_k)_k. Use this directly.

V1. Common-domain analyticity:
- identify the connected open domain D_rho;
- prove every f_k is analytic on D_rho;
- retain the exact rightHalf-germ to D_rho identity transfer.

V2. Nonzero polynomial tests:
- index all finite supports I subset N and all nonzero rational multivariate polynomials P in variables indexed by I;
- define g_{I,P}(s)=P((f_k(s))_{k in I});
- germ algebraic independence over C implies g_{I,P} is not identically zero on D_rho.

V3. Countable zero sets:
- prove each zero set {s in D_rho | g_{I,P}(s)=0} is countable using isolated zeros/discreteness and second countability of C.

V4. One common exceptional set:
- the index family (I,P) is countable;
- take E_V as the union of all these zero sets;
- prove E_V is countable and contained in D_rho.

V5. Numerical conclusion:
- for every s₀ in D_rho  E_V, no nonzero rational polynomial in any finite set of z_k vanishes;
- therefore (z_k)_k is algebraically independent over Q;
- rational linear independence follows as a special case.

This lane proves endpoint item 1 and supplies the strong lower bound needed for item 3. It does not use Ax, PS09, PS10, PS11, or the meromorphic differential field.

### Lane M — finite mixed value/exponential rank

This lane retains the one-derivation Ax construction.

M1. Actual meromorphic differential field on D_rho; descended derivation and exponential compatibility (PS04/PS05/PS09).
M2. Constant field C and branch-value independence modulo constants (PS10 plus PS01/germ transfer).
M3. Authenticated one-derivation Ax theorem and finite observation extraction (PS11).
M4. Convert the selected |I|+1 mixed germs into analytic polynomial tests and specialize them outside a countable exceptional set.

Output: for each nonempty finite I, at least |I|+1 algebraically independent members selected from {z_k, exp(z_k) : k in I}; hence endpoint item 2.

Lane M is independent of the proof of Lane V. It must not be made a prerequisite for V or for the infinite lower bound in item 3.

### Lane C — exact countable transcendence degree

C1. Define L=IntermediateField.adjoin Q (Set.range obs), where obs : Nat ⊕ Nat -> C enumerates z_k and exp(z_k).
C2. Upper bound: the generating set is countable, so trdeg_Q L <= aleph_0 via the pinned countable-generation/algebraicity theorem.
C3. Lower bound: Lane V gives algebraic independence of the sequence (z_k)_k. Lift it through the inclusion of the value observations into L, obtaining aleph_0 <= trdeg_Q L.
C4. Conclude trdeg_Q L=aleph_0.

Lane C uses Lane V and countable generation only. It does not depend on Ax or Lane M.

## 3. Root assembly

The frozen endpoint is assembled as follows:

- Item 1: Lane V.
- Item 2: Lane M.
- Item 3: Lane V + Lane C.

Thus the complete conjunction still requires Lane M for its finite mixed-rank clause, but the infinite transcendence-degree capstone is independently provable without Ax. Do not block or delay Lane V/C while Lane M remains open.

## 4. Active dependency graph

```text
FDSP2 family_independent
        |
        v
branchGerms_independent
        |
        v
common-domain analytic transfer
        |
        v
all finite nonzero Q-polynomial tests
        |
        v
discrete/countable zero sets
        |
        v
single countable E_V
        |
        +--------------------------+
        |                          |
        v                          v
AlgInd_Q {z_k : k in N}      rational linear independence
        |
        v
aleph0 lower bound for trdeg_Q L
        |
countable generation of L
        |
        v
trdeg_Q L = aleph0


PS09 + PS10 + authenticated Ax
        |
        v
finite mixed |I|+1 selection
        |
        v
mixed analytic polynomial tests
        |
        v
finite mixed numerical rank (item 2)
```

## 5. Work order

1. Implement and statically audit V1–V4 in the existing PS-B2.1/PS-B2.2 modules.
2. Implement V5 and the Lane C lower/upper bounds in PS-B3.
3. Keep the existing Ax work isolated under PS09–PS11; finish it only for item 2.
4. Integrate both lanes at the root after their individual interfaces are checked.
5. Native worker compilation is a separate authorized step; this rearrangement itself is not a compilation assignment.

## 6. Evidence boundary

- `branchGerms_independent`: source declaration present in Core_uncompiled; its historical native evidence must be tied to the exact source revision before relying on it as current evidence.
- Countable specialization lane: PRELEAN derivation/source work; not native-verified by this rearrangement.
- Ax lane: conditional interface and PRELEAN work only; Ax theorem is not authenticated or discharged.
- Lane C: mathematical reduction identified; Lean implementation and native verification outstanding.
- No bridge closure signal, conditional-formal-closure signal, final certification, or A-Tier promotion is issued here.

Historical PS01–PS14 records and immutable worker requests remain unchanged. This document supersedes the earlier linear dependency presentation, not their historical evidence records.
