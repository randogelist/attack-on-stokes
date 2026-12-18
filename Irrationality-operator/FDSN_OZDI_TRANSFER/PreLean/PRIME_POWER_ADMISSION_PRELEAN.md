# Cofinal QQRH prime-power admission — PreLean

Target:
\[(\mathrm{RH}\land\mathrm{CofinalQQRH})\Longrightarrow\mathrm{PFA}\Longrightarrow\mathrm{OZDI}.\]

## 1. New Lean spine

- `Spine/PrimePowerAdmission.lean`: splits the previous opaque RH/cofinal-QQRH-to-PFA provider into two explicit interfaces.
- `RH_CofinalQQRH_To_OZDI.lean`: consumes those interfaces and applies the passed PFA/OZDI receiver.
- `BKQRH_OZI/lakefile.toml`: registers the new module in the opt-in PreLean library; default target remains unchanged.

## 2. Arithmetic output of cofinal QQRH

For the P-gradient coefficient
\[b_P(n)=\sum_{(k,r)\in\operatorname{vars}(P)}a_{k,r}(P)\frac{(-\log(n+1))^r}{(n+1)^{2k+3}},\]
the new interface asks the cofinal angular-scale branch to establish
\[P(X)=0\Longrightarrow b_P(q-1)=0\quad\text{for every prime }q.\]

Lean name: `CofinalQQRHPrimePowerControl`.

This is the arithmetic endpoint, not a restatement of RH. Its intended analytical derivation is through the principal prime-power moments
\[M_r(s)=\sum_{n\ge2}\frac{\Lambda(n)(\log n)^r}{n^s}=(-1)^r\partial_s^r\left(-\frac{\zeta'}{\zeta}(s)\right),\]
and the finite combination
\[G_P(s)=\sum_{(k,r)\in\operatorname{vars}(P)}a_{k,r}(P)(-1)^rM_r(s+2k+3).\]

The required chain is
\[\text{cofinal QQRH scales}\to\text{uniform explicit-formula control}\to G_P\equiv0\to\text{prime Dirichlet-coefficient recovery}\to b_P(q-1)=0.\]

The middle estimates and recovery theorem are not yet proved. A zero-free wedge alone does not give a uniform bound for 1/\zeta on the contours; growth and truncation estimates must be supplied.

## 3. P-functional propagation

The second explicit interface is `PrimeCoefficientSeparation`:
\[\left(\forall q\text{ prime},\ b_P(q-1)=0\right)\Longrightarrow\left(\forall z\in\mathbb C,\ H_P(z)=0\right).\]

This is the finite-support arithmetic separation lemma. Its intended proof selects the least exponent k and, within that fiber, the greatest logarithmic degree r; after normalization, all other terms tend to zero along unbounded primes. Once the evaluated gradient vanishes, every natural-index coefficient vanishes, and the P-functional is identically zero. The separation lemma remains open in Lean and is not postulated as an axiom.

Given both interfaces, Lean derives `FunctionalAnnihilation` and then applies the existing passed theorem \(\mathrm{OZDI}\iff\mathrm{PFA}\).

## 4. What is actually proved in the new module

The composition theorem `pfa_of_cofinal_prime_power_control` is proved from its two explicit bridge arguments. The OZDI capstone is likewise a composition through the passed P-functional receiver.

The two bridge arguments are not proofs and are not installed as axioms. They remain explicit parameters, visible to `#print axioms`.

## 5. Evidence status

- Historical passed: structural `OZDI ↔ PFA`, on its exact prior source revision and native work-pass receipt.
- Prepared: new prime-power admission module and updated capstone.
- Unverified: new module compilation and axiom audit.
- Open WX-1: cofinal QQRH to prime-power coefficient control and finite-support prime coefficient separation.
- Not established: `(RH ∧ CofinalQQRH) → OZDI` without those two bridges.

Remaining WX endpoints: 1