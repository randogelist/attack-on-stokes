# O02 PreLean pass 20 — exact polynomial character packet and the odd-degree obstruction

## 1. Exact local polynomial discrepancy

For prime ell and monic irreducible f, put g(X)=f(X^ell) and

    d_{f,ell}(p) = r_g(p)-r_f(p),

where distinct roots in F_p are counted. The existing Section 95.1 identity
is exact:

    d_{f,ell}(p)=0                         if ell ∤ p-1,
    d_{f,ell}(p)=Σ_{x∈F_p*, f(x)=0}
                   (ell*1_{x^((p-1)/ell)=1}-1) otherwise.

For p≡1 mod ell, choose a multiplicative character ψ_p of exact order
ell on F_p*. Character orthogonality gives

    ell*1_{x^((p-1)/ell)=1}-1
      = Σ_{j=1}^{ell-1} ψ_p(x)^j.

Thus

    d_{f,ell}(p)
      = Σ_{x:f(x)=0} Σ_{j=1}^{ell-1} ψ_p(x)^j.

This is the exact local packet that the polynomial route must control.
It is not generally a single quadratic character of p: ψ_p depends on
the residue class of each root x, and the sum is a Frobenius trace in
the Kummer splitting representation.

## 2. Exact scope of the existing GIGA readout

The current GIGA `Data` is built from a quadratic character
`chiK(d,·)`. Its prime-power coefficient is

    lambdaClass(d,1,p^e) = log(p)*(1-chiK(d,p)^e),

and `primeSum_eq_sum_localAsk` expresses its smoothed prime sum as
the sum of this one quadratic anti-invariant readout.

This can represent order-two character data. It does not provide the
order-ell packet above for arbitrary odd prime ell.

## 3. Formal group-theoretic obstruction

Let C_ell be cyclic of odd prime order. Every homomorphism

    C_ell -> {±1}

is trivial: the image order divides both ell and 2, hence is 1.

Therefore every quadratic character restricts trivially to the
nontrivial cyclic degree-ell relative Galois group. Its values cannot
distinguish the identity Frobenius class from a nonidentity class in
C_ell. The relative Euler quotient ζ_L/ζ_E, however, has nontrivial
order-ell character factors and its prime discrepancy is precisely
what BX-61/64 needs to control.

This proves that simply reusing the existing quadratic `chiK` readout
cannot establish the odd-ell cases. It is not merely a missing estimate;
the representation carried by the current readout is too small.

## 4. What remains available from GIGA

The universal fixed-scalar premise `CX_GIGA_GP Wstar` still supplies
certificates for every admissible quadratic GIGA datum. Varying d gives
a family of quadratic characters, but for a fixed cyclic extension
L/E of odd prime degree, no individual quadratic character restricts
nontrivially to Gal(L/E). A linear combination of such trivial
restrictions remains trivial.

Thus a proof from the existing CX must use additional structure already
encoded in the scalar family beyond the current `lambdaClass` coefficient,
or establish a genuinely new representation-theoretic identity. Merely
summing over more quadratic d values does not fix the restriction issue.

## 5. Exact next bridge options

A. **Generalized class-character GIGA readout.** For each fixed T,ell,
construct a finite packet indexed by all nontrivial characters
`Cl(T) -> μ_ell`, with a common scalar/norm budget and the aggregate
coefficient c(p). Prove the BX-64 negative fourth-power deficit bound.

B. **Kummer polynomial readout.** For each fixed pair (f,ell), construct
a GIGA-compatible scalar whose prime coefficient is exactly
`r_{f(X^ell)}(p)-r_f(p)`, then prove the common-scale small-reading
criterion of BX-62.

C. **Representation-valued extension of GIGA.** Replace the single
quadratic character in the local data by the permutation/Kummer
representation and prove the same fixed-scalar admission for its
character-valued Euler row.

Options A and B are equivalent targets at the B-Tier level through
BX-62/63. Option C is the general construction behind them.

## 6. Consequence for O02

The existing paper chain is:

    BX-64 deficit estimate for each (T,ell)
      -> relative zero exclusion for cyclic prime-degree L/E
      -> BX-61 finite subgroup-lattice descent
      -> universal relative Dedekind zero exclusion
      -> GALOIS_DEDEKIND_RH
      -> frozen O02 receiver.

The only missing arithmetic input on this route is the uniform-in-M
fourth-power negative-deficit estimate for every fixed (T,ell).
The current quadratic GIGA readout covers at most its order-two slice.

## Status

- Polynomial local formula (95.3): existing paper identity.
- Character-orthogonality form: exact finite-group identity.
- Quadratic-character restriction to odd C_ell: elementary group theorem.
- Existing GIGA readout for odd-ell class-character packet: not available.
- BX-64 estimate from CX_GIGA_GP: WX/O02, open.
- BX-61/BX-64 paper deductions: not Lean-verified in this attachment.
- No new Lean build, worker result, or kernel verification.
- No O02 or URH closure claimed.