# Two-input frontier — complete internal source candidate

This source update leaves the earlier three- and four-input receiving
theorems unchanged. The two-input B-Tier derivation now has source
proof bodies for all internal sieve obligations, but no matching
native compiler result or axiom audit.

For q=2^t, Y=X/q, q^2<=X and X>=2, we have q<=Y and Y>1.
Write L=log Y and L2=log(2X). Then L2<=4L. Choose
z=floor(Y^(1/8))>=1, G=G_z and s=sqrt Y.

The exact finite square bound, CRT error and harmonic denominator
give
  pi(X;q,r) <= z+Y/G+z^4,
  G>=log(z+1)/4>=L/32,
  z<=z^4<=s.
Since L=2 log s<=2s, we obtain
  Y/G<=32Y/L,
  z+z^4<=2s<=4Y/L,
  pi(X;q,r)<=36Y/L<=144Y/L2.

This works for all residues r<q, including q=1 and even residues.
Dividing the sum over a residue cover by the exact prime-count lower
bound supplies PrimeResidueUpper. No external Brun–Titchmarsh
premise is needed in the new receiving theorem.

## Exact source endpoints

- SieveScalar.dyadicClassCount_uniform_bound (namespace AttackOnCollatz)
- AttackOnCollatz.native_dyadicClassUpper
- AttackOnCollatz.native_primeResidueUpper
- AttackOnCollatz.AHVRPNT_COLLATZ_TOTAL_VARIATION_two_inputs

The last theorem takes only BalancedCoalescenceEstimate and
FixedWindowVarianceRate. The Selberg variant takes the existing
ShortIntervalMeanSquare instead of FixedWindowVarianceRate. The RH
wrapper retains the explicit SelbergFromRH implication. The exact
2026 arXiv coalescence specialization remains unverified as a
literature provider, and AHVRPNT alone is not identified with RH.

The earlier E04 R5 request is bound to the energy-only source
17132045c673e7ac3d129ffc78d0ac38832a5549. Its result has not been
observed. The new SieveScalar target permits an isolated full sieve
work check; TwoInputFrontier checks the complete conditional chain.
Both are uncompiled candidates. No new global axiom, sorry, admit,
local Lean/Lake/kernel run, CI polling or certification in this batch.
