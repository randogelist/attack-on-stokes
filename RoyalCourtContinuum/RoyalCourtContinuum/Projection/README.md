# Universal projections and the continuum

**PreLean r1 · 28 December 2026 · Awaiting native review**

Import `RoyalCourtContinuum.Projection.main`. The 13 new public endpoints
are in `RoyalCourtContinuum`. Auxiliary definitions and lemmas are in
`RoyalCourtContinuum.Projection`. The explicit review target is
`+RoyalCourtContinuum.Projection.Review:leanArts`. Its source includes 12
examples and requests 46 axiom reports. No report has been obtained for r1.

The surrounding project is the unmodified RoyalCourtContinuum r2 source at
[1f978ea](https://github.com/randogelist/attack-on-stokes/tree/1f978ea8fb89399b48d3ef2711903cf9233c8daa/RoyalCourtContinuum).
Its [native work result](https://github.com/randogelist/test/actions/runs/52330226864/job/161847323244)
covers the base only. The original project README describes that earlier
submission. All additions live in this directory.

## The two thresholds

Fix infinite sets X and I with κ = |X| and λ = |I|. A projection uses
one ultrafilter V on I and maps qᵢ from Ult(X) to X. For every target U,
pushing V along i ↦ qᵢ(U) must give U. Thus the set of good indices for a
test A ⊆ X can depend on both A and U. This is equivalent by choice to
selecting a map fᵤ separately for each U after V has been fixed.

| Requirement for existence | Exact cardinal condition |
| --- | --- |
| Ordinary projection, κ ≤ λ | 2^(2^κ) ≤ 2^λ |
| Each qᵢ has finite range, κ ≤ λ | 2^(2^κ) ≤ 2^λ |
| Each qᵢ reads only finitely many membership answers from U | 2^κ ≤ λ |
| Each qᵢ has finite range and for every A one V-large set of indices answers A correctly for all U | 2^κ ≤ λ |
| A family (fᵢ) of finite-range self-maps of X fixes every subset by preimage for at least one i | 2^κ ≤ λ |
| Every lower cone in Court X has cardinality at most λ | 2^κ ≤ λ |
| Court X admits no order embedding of type λ⁺ + 1 | 2^κ ≤ λ |

The ordinals displayed as cardinals are initial ordinals. All order results
here concern the whole poset of symmetry classes. No claim concerns the
range of a particular history. The hypotheses allow singular cardinals.

## Ordinary projection at successive cardinals

Write Bκ for ordinary projection from κ⁺ to κ. The coordinate embedding of
Court X inside Court I has a common upper bound precisely when such a V
exists. Composing with an inclusion proves one implication. Composing with
a retraction proves the converse. The embedded set has size 2^(2^κ), and
the boundedness threshold in Court I is 2^λ. For λ = κ⁺ the reverse cardinal
inequality is automatic by Cantor and monotonicity.

**Bκ ⇔ 2^(2^κ) = 2^(κ⁺).**

If Bκ holds, Cantor gives 2^κ < 2^(κ⁺). If 2^κ exceeds κ⁺ then
κ⁺⁺ ≤ 2^κ, so 2^(κ⁺⁺) ≤ 2^(2^κ) = 2^(κ⁺). Monotonicity forces equality,
contradicting B at κ⁺. Hence two adjacent instances force 2^κ = κ⁺.
Conversely this local equality gives Bκ immediately. Quantifying over all
infinite cardinals of the universe proves
`ROYAL_COURT_UNIVERSAL_PROJECTION_IFF_GCH`.

The obstruction also has an order formulation. Under Bκ, a chain of type
κ⁺⁺ + 1 in Court X forces a plateau at κ⁺ and κ⁺⁺. Ordinary projection fails
at the next step. At the current step finite-range pointwise projection
still exists and finite-test projection fails. This implication makes no
claim that its joint hypotheses are realized in a particular model.

Every universal source on κ⁺ is uniform. A support of size at most κ would
put its class inside the embedded lower suborder, giving that suborder a
greatest element, contrary to its boundedness threshold. Once a universal
source exists, one can choose its class strictly above any given family
of at most 2^λ classes by adjoining that family to the embedded copy.

## Why the conditions differ

**Finite range.** Given a projection fᵤ, add a second index s ranging over
finite subsets of X. Take the iterated ultrafilter with outer V and inner
ultrafilter extending the tails of finite subsets. Output fᵤ(i) when it
belongs to s, and a fixed default otherwise. For each fixed i and U this
agrees with fᵤ(i) on an inner large set. The new row has finite range and
|I × Finset X| = λ when κ ≤ λ. The new source ultrafilter may differ from V.

**Finite tests.** Each row consults a finite collection of subsets tᵢ.
Together they must separate ultrafilters since two indistinguishable
targets would have identical projections. For a finite set s of indices
choose a representative point of every nonempty cell cut out by their
combined tests. Let fₛ send each point to the representative of its cell.
If some A is fixed by none of these maps, choose xₛ and yₛ = fₛ(xₛ) on
opposite sides of A. Along an ultrafilter extending the tails of s, their
two images agree on every listed test and disagree on A. This contradicts
separation. Therefore the family of fₛ fixes all subsets and |Finset I| = λ.

**Counting and the converse.** A subset A satisfying f⁻¹(A) = A is determined
by A ∩ range(f). Each finite-range f fixes finitely many subsets. A family
of λ such maps can therefore fix at most λ subsets. Conversely if 2^κ ≤ λ,
index all finite collections of tests using I. On each collection an
ultrafilter U selects a unique nonempty cell. Return its chosen representative.
An ultrafilter extending the tails of collections makes the answer to every
fixed test correct simultaneously for all U. Restriction to principal U
gives the self-maps. These arguments identify the same minimum λ as the
maximum size of a lower cone, using the r2 recovery theorem.

**Fixed source.** For a specified V, simultaneous sampling is equivalent to
finite-range self-maps fixing each subset on a V-large set of indices. It
is also equivalent to assigning finite test lists tᵢ so that each subset
occurs on a V-large set. The lists of all fixed subsets prove necessity.
Cell representatives prove sufficiency. Other existence equivalences above
do not require preservation of the chosen V.

## Countable consequence

CH is equivalent to the existence of an ℵ₁-indexed family of finite-range
maps ℕ → ℕ such that every binary coloring c satisfies c ∘ f = c for some
map f in the family. Take A = c⁻¹({1}). This is equivalent to the absence of
a chain of order type ω₂ + 1 in Court ℕ. The order type ω₂ itself always
embeds. These equivalences do not decide CH.
