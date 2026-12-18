# RH input minimization for FDSN_OZDI_TRANSFER

Target: FDSN_OZDI_TRANSFER.  
Branch: main.  
Mode: B-Tier.  
Decision: keep only classical RH as the active analytic test input.
All other RH-family endpoints are dormant optional extensions until an
explicit coefficient adapter uses them.

## 1. What the current P-functional actually contains

The fixed-gradient coefficients are

  b_P(n)=Σ_(k,m) a_(k,m)(-log n)^m/n^(2k+3),

with finite support in (k,m). Their Euler coordinates are ordinary
rational-prime powers and the ordinary von Mangoldt function Λ(n)
through derivatives of ζ_Q.

The active functions are:
- ζ(s) and its derivatives;
- the completed Riemann xi function ξ(s);
- rational-prime sums;
- the FDSN prime-coordinate rows q_(k,m).

There are currently no:
- Dirichlet-character twists;
- arithmetic-progression selectors;
- nontrivial number-field ideal coefficients;
- Hecke characters or Hecke L-functions;
- automorphic L-functions or automorphic coefficients;
- pair-correlation statistics;
- zero-density averages over a family of L-functions.

Therefore these extra RH types have no active mathematical input
position in the present chain.

## 2. Minimal RH selection

**Active RH test input: classical Riemann Hypothesis only.**

Its formal endpoint in the library is

  TheEndOfRH.CLASSICAL_RH := _root_.RiemannHypothesis.

This is the exact RH statement for ζ_Q, which is the only L-function
appearing in the current P-functional construction.

Use it only for the first explicit-formula/Hadamard investigation.
The functional equation and completed-zeta identities are
unconditional; RH contributes the location Re(ρ)=1/2 of the
nontrivial zeros.

No theorem has yet been proved from classical RH to the
single-prime P-functional receiver. Thus classical RH is the
minimal matched CX candidate, not a successful closure input yet.

## 3. How to source classical RH from the existing RH library

The library has the opt-in Dedekind research premise

  TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH :
    TheEndOfRH.ALL_FIELD_DEDEKIND_RH.

Its source-level downward theorem is

  TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH_TO_CLASSICAL_RH :
    TheEndOfRH.CLASSICAL_RH.

The derivation passes through:
- restriction from all number fields to Galois and abelian fields;
- RHAX06_CYCLOTOMIC_FACTORIZATION;
- abelian Dedekind RH to primitive Dirichlet GRH;
- Dirichlet GRH to classical RH.

Thus extracting classical RH from this library uses the admitted
Dedekind RH CX plus the separate arithmetic provider RHAX06. It is
not an unconditional RH proof. The Dedekind research root's native
work pass at source 58ec124... certifies axiom-relative compilation
of that root, not truth of either premise.

For the mathematically leanest conditional theorem, one may instead
take CLASSICAL_RH directly as the sole RH CX, avoiding the stronger
all-field Dedekind premise and RHAX06. The library extraction route
is useful for provenance/reuse, not logically minimal assumptions.

## 4. Explicitly dormant RH types

Do not include these in the active CX bundle at present:

| RH type | Why unused now | Activation condition |
|---|---|---|
| Dirichlet GRH | No character-twisted b_P coefficients | Prove a character/progression decomposition of the relation-derived sums |
| Dedekind RH beyond K=Q | No nontrivial number-field ideal coefficients | Construct a number-field lift and trace/norm recovery to b_P |
| Hecke GRH | No Hecke characters or Hecke L-functions | Construct a Hecke-character coefficient adapter |
| Automorphic GRH | No automorphic L-function or coefficient system | Derive an automorphic realization of the coefficient transform |
| Zero-density hypotheses | No family-averaged zero sum occurs | Derive a family average where zero-density bounds control a required term |
| Pair-correlation hypotheses | No pair statistic enters the current identity | Derive a two-zero correlation term in the P-functional transform |
| Function-field RH | Different characteristic and no transfer map | Prove a specialization/transfer theorem to the present characteristic-zero values |

Dedekind RH remains available as an umbrella CX in the RH library,
but only its K=Q/classical consequence is presently relevant. Do not
import the whole DedekindRHResearch closure into the active OZDI
target merely to obtain classical RH if the direct CLASSICAL_RH
interface can be imported with fewer dependencies.

## 5. Minimal active conditional architecture

The minimal proposed RH package is

  CX_RH_MIN := CLASSICAL_RH.

The arithmetic provider remains FDSN prime-coordinate separation;
it is not an RH input.

The intended conditional target is

  CLASSICAL_RH
    ∧ FDSN_prime_separation
    ∧ [new relation-sensitive analytic adapter]
    -> OZDI.

The new adapter must use the hypothetical relation P(ζ-jet)=0
to derive an identity contradicting the nonzero FDSN gradient
coefficient. The completed-zeta functional equation and Hadamard
representation are unconditional tools; RH supplies critical-line
zero locations. The adapter is still open.

Do not state

  CLASSICAL_RH -> H_P(p²+iy)=O(1)

as an ordinary estimate: by the exact boundary limit, that
boundedness forces b_P(p-1)=0 and is already the decisive
relation-sensitive conclusion.

## 6. Dependency policy

1. Keep CLASSICAL_RH as the only active RH-type CX.
2. Keep RE_DEDEKIND_RH as an optional provenance route, not a
   required dependency of FDSN_OZDI_TRANSFER.
3. Do not import Dirichlet, Hecke, automorphic, pair-correlation,
   zero-density, or function-field RH modules until a named adapter
   uses their specific coefficients/statistics.
4. Keep all existing RH library endpoints intact; this is a target
   dependency reduction, not deletion or alteration of the RH project.
5. The final RH-to-gradient adapter remains WX.

Remaining WX endpoints: 1
