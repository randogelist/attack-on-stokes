# O02 PreLean pass 21 — explicit irreducible Kummer pair and disjoint GIGA support

## 1. A concrete admissible polynomial pair

Fix an odd prime ell and a prime d ≡ 3 (mod 4). Let

    f(X) = X^2 + d,
    g(X) = f(X^ell) = X^(2*ell) + d.

Both are monic irreducible over Q. For g, write
`g=X^(2ell)-(-d)` and apply the binomial irreducibility criterion:

- `-d` is not a square in Q because it is negative;
- `-d` is not an ell-th power in Q because its d-adic valuation is 1;
- `4` does not divide `2ell` since ell is odd.

So this pair belongs to the irreducible polynomial-pair family used in
BX-62/Section 95, not merely to the unrestricted local root formula.

## 2. Exact root discrepancy

For p not dividing 2d, quadratic reciprocity and d ≡ 3 mod 4 give

    chiK(d,p) = (p/d) = (-d/p).

If ell does not divide p-1, the power map x -> x^ell on F_p* is
bijective, hence

    r_g(p)-r_f(p)=0.

Now suppose ell divides p-1. Since ell is odd, -1 is an ell-th power
in F_p*. Therefore the two roots x,-x of f, when they exist, are
simultaneously ell-th powers or simultaneously non-ell-th-powers.

- If chiK(d,p)=-1, f has no roots, so both root counts are zero.
- If chiK(d,p)=1, f has two roots. If they are ell-th powers, each
  has ell preimages under x -> x^ell, so g has 2ell roots and the
  discrepancy is `2ell-2`.
- If chiK(d,p)=1 and they are not ell-th powers, g has no roots and
  the discrepancy is `-2`.

Thus, for p not dividing 2d,

    d_{f,ell}(p) = 0                              if ell ∤ p-1,
    d_{f,ell}(p) = 0                              if chiK(d,p)=-1,
    d_{f,ell}(p) ∈ {2ell-2,-2}                   if chiK(d,p)=1
                                                   and ell | p-1.

The sign is determined by the order-ell power-residue condition
of a root of `X^2+d`, equivalently by whether `-d` is a `2ell`-th
power in F_p when the roots exist.

## 3. Exact support mismatch with the current GIGA readout

For M=1, the GIGA quadratic coefficient at a prime is

    lambdaClass(d,1,p) = log(p) * (1-chiK(d,p)).

It is supported on `chiK(d,p)=-1` and vanishes when `chiK(d,p)=1`.
But the Kummer polynomial discrepancy above vanishes on the
`chiK=-1` set and can be nonzero only on the `chiK=1`,
`p ≡ 1 (mod ell)` set.

Therefore the current same-discriminant quadratic GIGA prime readout
and this valid irreducible Kummer polynomial discrepancy have disjoint
prime support (outside the finite ramified set).

This is stronger than the abstract observation that quadratic characters
do not detect odd cyclic groups: it is an explicit test pair inside the
polynomial family of BX-62.

## 4. Consequence for the proposed O02 attachment

The existing `primeSum_eq_sum_localAsk`, `gpJet-dirCost`, and
`gp_forced_arch` control the anti-invariant quadratic component
`Λ(n)(1-chiK(d,n))`.
They cannot, by a same-field positive domination or scalar identity,
control `d_{f,ell}(p)` for the pair above, because the latter is supported
where that GIGA coefficient is identically zero.

Changing the modulus M does not fix this support mismatch: it only
restricts the GIGA coefficient further to p ≡ 1 (mod M).

Varying the quadratic discriminant d may give additional information,
but a proof would need an explicit cross-discriminant identity and a
uniform estimate. No such identity is currently present.

## 5. Corrected construction target

For each odd ell, the GIGA readout must include the Kummer power-residue
packet on the split set:

    1_{chiK(d,p)=1} *
      (ell*1_{-d is a 2ell-th power mod p} - 1),

with the exact root multiplicities above. It must then yield the
BX-62 common-scale small-reading criterion or the equivalent BX-64
negative fourth-power deficit estimate.

Equivalently, generalize the fixed-scalar local arithmetic from the
quadratic anti-invariant factor `(1-chiK)` to the order-ell Kummer
character packet on the quadratic-split primes.

This is a genuine representation-valued extension of the current
GIGA readout, not a consequence of the present single quadratic
primeSum identity alone.

## 6. Status

- `f=X^2+d`, `g=X^(2ell)+d`: irreducible pair for odd prime ell and
  prime d ≡ 3 mod 4, by binomial irreducibility.
- Local root discrepancy: exact formula derived from Section 95.1.
- Same-field GIGA coefficient support: disjoint from the discrepancy
  support outside p|2d.
- Direct scalar domination from the existing quadratic primeSum:
  ruled out for this pair.
- Cross-discriminant reconstruction or Kummer-packet GIGA extension:
  WX/O02, open.
- BX-62/BX-64 paper reductions remain paper-level; no new Lean check.
- No O02 or URH closure claimed.