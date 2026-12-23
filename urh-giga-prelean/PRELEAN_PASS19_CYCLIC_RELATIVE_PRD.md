# O02 PreLean pass 19 — cyclic relative reduction and the single remaining prime deficit

## Target

Prove `GALOIS_DEDEKIND_RH` from `CX_GIGA_GP Wstar` alone, using the
existing O02 receiver and without an additional RH/GRH premise.

## 1. Reuse the paper reduction BX-61

`DAI/AHVRPNT_POLYNOMIAL_ROOT_DISCREPANCY_B-TIER.txt`, Section 94, proves
that the universal relative Dedekind divisor statement is equivalent to
the following condition:

    For every cyclic L/E of prime degree ell,
    zeta_L(s)/zeta_E(s) has order zero at every rho with Re rho > 1/2.

The converse reconstructs a general finite extension K/Q from a Galois
closure F/Q. For G=Gal(F/Q), H=Gal(F/K), it uses the permutation
character pi=pi_H-1 and the finite identity

    |G| pi = Σ_{C cyclic ≤ G} b_C Σ_{D ≤ C} μ([C:D]) |D| pi_D.

Taking Euler logarithms identifies the relative zeta quotient with a
finite product of intermediate Dedekind zeta functions, up to finitely
many bad Euler factors that are units in Re(s)>0. Orders then telescope.
No nonabelian Artin holomorphy assumption is introduced.

## 2. Reuse the class-group prime row BX-63/64

For each fixed totally imaginary T containing μ_ell, let A=Cl(T),
A^ell={x^ell:x∈A}, h=|A/A^ell|, and H/T the corresponding Hilbert
class-field subextension.

At each rational prime p define:

    r_T(p) = #{ prime ideals P of T : Norm(P)=p },
    r_0(p) = #{ such P : [P] ∈ A^ell },
    c(p) = h*r_0(p) - r_T(p).

The existing paper identity BX-63 is:

    c(p) = r_H(p)-r_T(p)
         = Σ_{χ^ell=1, χ≠1} ClassTest.coefficient(χ,p).

The relative Euler product is:

    ζ_H(s)/ζ_T(s) = Π_{χ^ell=1, χ≠1} L_T(s,χ).

Thus the required prime statistic is a sum of all nontrivial order-ell
class characters, not one quadratic character.

## 3. Exact remaining arithmetic input BX-64

Define the first Riesz deficit:

    S(X) = Σ_{p<X} (1-p/X) c(p) log p.

The existing paper equivalence BX-64 says that, for each fixed T,ell,
the relative zero-exclusion condition is equivalent to

    ∀ η>0,  Σ_{2≤m≤M} max(0,-S(m^4))
             = O_{T,ell,η}(M^(3+η)).

This is the single arithmetic estimate that remains on this route,
after the abelian cases supplied by the existing Dirichlet input are
removed. The difficult cases are those with H/Q nonabelian or not Galois.

The conversion is already worked out in Section 97:
- the relative logarithmic Euler row has coefficients v(n);
- the one-pole terms cancel before taking negative parts;
- prime powers contribute O_{T,ell}(sqrt(N) log(2N));
- the fourth-power sampling and W18 Polar.line give zero exclusion.

Do not replace this estimate by a qualitative o(X) prime ideal theorem:
the exponent 3+η, equivalently the weighted summability in Section 97,
is essential.

## 4. Exact mismatch with the current GIGA readout

The current GIGA `Data` has one quadratic character `chiK(d,·)` and
the readout `lambdaClass(d,1,n)=Λ(n)(1-chiK(d,n))`.
`gpJet-dirCost` and `primeSum_eq_sum_localAsk` therefore control one
quadratic anti-invariant prime-power sequence.

The BX-63 statistic is instead

    c(p) = Σ_{χ^ell=1, χ≠1} ClassTest.coefficient(χ,p),

for an arbitrary number field T and every prime ell. The class characters
are unramified characters of Cl(T), and their number/order depend on T.

Consequently the current quadratic GIGA instance does not supply c(p)
for general T,ell. In particular:
- the single character does not span the nontrivial character group;
- a quadratic character cannot encode arbitrary odd ell;
- one quadratic quotient does not determine the nonabelian relative
  permutation character;
- a bound for one component cannot be summed over all class characters
  without uniformity in T,ell and the correct negative-part sign.

## 5. Shortest honest GIGA generalization target

Generalize the GIGA local arithmetic from one quadratic character to
the finite class-character packet:

    Xi(T,ell) = {χ ∈ Hom(Cl(T), μ_ell) : χ ≠ 1}.

The generalized fixed-scalar certificate would need to control the
aggregate prime-power readout

    A_{T,ell}(n) = Σ_{χ∈Xi(T,ell)} ClassTest.coefficient(χ,n),

with a signed fourth-power estimate strong enough to imply

    Σ_{m≤M} max(0,-Σ_{p<m^4}(1-p/m^4) A_{T,ell}(p) log p)
      = O_{T,ell,η}(M^(3+η)).

Then the existing chain is reusable:

    GIGA-class-packet bound
      -> BX-64 weighted deficit
      -> W18 Polar.line for ζ_H/ζ_T
      -> BX-61 cyclic descent
      -> universal relative Dedekind RH
      -> O02 / GALOIS_DEDEKIND_RH.

This is a construction target, not a theorem already implied by the
quadratic `CX_GIGA_GP` endpoint. To keep the requested premise unchanged,
the generalized packet estimate must be proved from the existing
`CX_GIGA_GP Wstar`, not added as a new CX assumption.

## 6. Important alternative: polynomial pair formulation

Sections 95–96 show that it is enough to test selected pairs
`g=f(X^ell)` and `f`, with the local root discrepancy

    d_{f,ell}(p) = r_g(p)-r_f(p),

supported on p≡1 mod ell and given by the exact power-residue formula
95.3. The restricted pairs can be chosen to realize the cyclic
prime-degree extensions after Kummer base change.

This may be a more direct GIGA interface than explicit class-group
characters: generalize the GIGA prime readout to the root-count
difference `r_{f(X^ell)}(p)-r_f(p)` for the required fixed polynomial
pairs. The same fourth-power deficit estimate is still required.

## Status

- BX-61 cyclic relative reduction: paper result recorded; not Lean-verified here.
- BX-63 class-group character formula: paper identity recorded.
- BX-64 fourth-power negative-deficit criterion: paper equivalence recorded.
- A08/A09 quadratic primeError: existing source endpoint, independent of CX_GIGA_GP.
- Current GIGA quadratic readout -> arbitrary T,ell class packet: WX/O02.
- General polynomial-pair readout from CX_GIGA_GP: WX/O02.
- No new Lean build, worker result, or kernel verification.
- No O02 or URH closure claimed.