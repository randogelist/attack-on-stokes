# Attaching unconditional inputs at the URH receiver

Package `rh-red/urh-receiver`, opt-in target `+RHRedURH.Attachments:leanArts`.
The default receiver and the eight-proof measurement target stay unchanged.
A source declaration is a proposed proof until a native check on its exact revision succeeds.

## Which hypotheses have a supplier?

| Input | Construction in this target | Scope |
|---|---|---|
| `PrincipalFourth.CX_PNT_Q_FOURTH` | [principalCX](RHRedURH/PrincipalCX.lean) | The existing `RHRed.primeSquareLower` pays for the principal row. The passage through Chebyshev removes higher powers. No tower argument is needed. |
| O01 Artin holomorphy | [dirichletArtinCX and cyclotomicEntire](RHRedURH/ArtinCX.lean) | Nonprincipal characters give entire factors. For a subfield of a cyclotomic field the complementary characters supply the relative product. Other factors retain `ResidualArtin`. |
| O02 fourth-power estimate | [rationalFourth and splitCX_of_gap](RHRedURH/SplitCX.lean) | Every degree-one field is covered. For the full tower a signed discrepancy remains at unbounded levels. |
| O03 Grand | [translatedProduct and attachedGrand](RHRedURH/CharacterCX.lean) | Translated primitive factors have actual completions. Mixed rows can use the radial xi proof. Other factors need their completion, strip support and a fixed product identity. |
| O04, O05, O06 | [attachedSector](RHRedURH/CharacterCX.lean) | The same rule handles all three sectors. R03 takes recognized products. Each remaining function needs a divisor identity or one of the existing arithmetic strip tests. |

## Principal comparison

For N = n² the weighted von Mangoldt sum divided by N is at least N/2 − K√N.
The contribution from higher powers has weights between zero and one and
is at most ψ(N) − θ(N) ≤ c√N. Thus the ordinary prime product has normalized
logarithm at least N/2 − (K + |c|)√N. Take n = m² and increase the exponent
from 1/2 to a > 1/2. The endpoint `principalCX_RH` checks the connection
back to ordinary RH. It reuses compact arithmetic and makes no ERC claim.

For K at level j, the receiver counts each completely split rational prime
with weight [K : ℚ] log p. Write Rₖ for its first Riesz mean and Rℚ for the
ordinary prime mean. A sufficient remaining estimate at N = m⁴ is
Rℚ(N) − Rₖ(N) ≤ D N^(1/2+1/j). The constant and cutoff may depend on j.
The principal lower bound does not give this signed estimate.

## Two applications on the original labels

[Attachments.lean](RHRedURH/Attachments.lean) uses `UpperRows selectedFamilies`
in both applications. No theorem assumes that the two selected Hecke
remainders are empty. A divisor witness fixes a finite list of translates
before the evaluation point and requires ∏ Lᵢ = q F on the strip with q
holomorphic. A zero of F therefore forces a zero of a listed factor.
An arbitrary translate chosen after seeing each zero would only restate the
desired line law.

* `attachedSix` uses the same tower for its background and `SplitGap`.
* `attachedCofinal` uses relative factors on a tail and fixed divisors for
  actual Dedekind continuations on cofinal levels. It implies no prime count.
* The Artin variants spell out the remaining tail identities, holomorphy
  outside the recognized products and, on the split route, upper completions.

The selected conclusions still use `RHAX00_FAMILY_DATA`. The concrete
degree-one result `R03.translated_grand` concerns its stated universe only.
The displayed arguments remain mathematical obligations even when they
are absent from an axiom print. No general Artin holomorphy, effective
Chebotarev, higher-degree Grand RH or unconditional selected URH is claimed.
