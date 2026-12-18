# Cofinal QQRH prime-power admission — PreLean

Target:
\[(\mathrm{RH}\land\mathrm{CofinalQQRH})\Longrightarrow\mathrm{PFA}\Longrightarrow\mathrm{OZDI}.\]

## 1. Module spine

- `Spine/PrimePowerMoments.lean`: defines the finite P-gradient transform of a principal logarithmic prime-power moment family and separates cofinal moment annihilation from coefficient recovery.
- `Spine/PrimePowerAdmission.lean`: separates prime coefficient recovery from finite-support prime separation, then proves gradient-zero implies P-functional annihilation.
- `RH_CofinalQQRH_To_OZDI.lean`: applies the passed PFA/OZDI receiver.
- `BKQRH_OZI/lakefile.toml`: registers both new modules in the opt-in PreLean library; default target unchanged.

## 2. Principal prime-power moment transform

An abstract moment family is represented by `PrincipalMomentFamily := ℕ → ℂ → ℂ`. The intended canonical instance is
\[M_r(s)=\sum_{n\ge2}\frac{\Lambda(n)(\log n)^r}{n^s}=(-1)^r\partial_s^r\left(-\frac{\zeta'}{\zeta}(s)\right),\]
initially in its absolute-convergence region and continued through the principal completed-zeta/AHVR response.

For a finite polynomial P, Lean defines
\[G_P(s)=\sum_{(k,r)\in\operatorname{vars}(P)}a_{k,r}(P)(-1)^rM_r(s+2k+3).\]

The first open interface is `CofinalQQRHToMomentAnnihilation`: RH, cofinal QQRH and finite arithmetic AX imply G_P(s)=0 for every s whenever P(X)=0.

The second open interface is `MomentAnnihilationToPrimeCoefficients`: the exact principal Euler/prime-power identity and Dirichlet coefficient uniqueness recover b_P(q-1)=0 for every prime q.

These are explicit propositions, not axioms and not proved theorems. In particular, the abstract family is not yet instantiated by the actual AHVR prime-power moments; that donor attachment and the uniform scale-dependent contour/truncation estimates remain necessary.

## 3. Prime coefficient separation and P-functional

`PrimeCoefficientSeparation` states that for a finite-support polynomial gradient,
\[b_P(q-1)=0\quad\forall q\text{ prime}\Longrightarrow\nabla P(X)=0.\]

The intended proof chooses the least exponent k with a nonzero gradient coordinate and, within that fiber, the greatest logarithmic degree r. After normalization at an unbounded sequence of primes, the leading term is constant while all other terms tend to zero.

Once the gradient vanishes, two reductions are proved in source:
- `coefficient_zero_of_gradient_zero`: every natural-index coefficient is zero;
- `pfunctional_zero_of_gradient_zero`: the full P-functional series is zero.

`pfa_of_cofinal_prime_power_control` composes the explicit moment interfaces, prime separation and these reductions to obtain P-functional annihilation. `ozdi_of_rh_cofinal_qqrh` then uses the existing structural theorem OZDI ↔ PFA.

## 4. Exact remaining mathematical obligations

1. Instantiate `PrincipalMomentFamily` with the actual principal von-Mangoldt logarithmic moments and prove their AHVR/Euler identities.
2. Prove `CofinalQQRHToMomentAnnihilation` with estimates uniform along the selected unbounded slopes. Zero-freeness alone does not bound 1/ζ on the required contours.
3. Prove `MomentAnnihilationToPrimeCoefficients` from the exact Euler/Dirichlet series and uniqueness.
4. Prove `PrimeCoefficientSeparation` from finite support and unbounded primes.

Only after these are discharged does the requested implication follow without extra bridge assumptions.

## 5. Evidence boundary

- Historical native pass: structural OZDI ↔ PFA only, at its exact prior source commit.
- Prepared: PrimePowerMoments, PrimePowerAdmission, updated capstone and Lake globs.
- Unverified: new Lean modules and axiom reports.
- Open WX: the four obligations in Section 4 (some are sublemmas of the single arithmetic-admission bridge).
- Not established: (RH ∧ cofinal QQRH) → OZDI unconditionally under only those two inputs.

Remaining WX endpoints: UNKNOWN
## Correction: the moment-annihilation implication is not a free AHVRPNT consequence

The abstract interface CofinalQQRHToMomentAnnihilation in the earlier PreLean moment experiment asks for Relation(P) -> gradientMomentTransform(P,s)=0 for every s.

That is already a relation-sensitive, OZDI-strength admission statement once combined with moment coefficient recovery and prime separation. It is not supplied merely by the AHVRPNT zero-counting-measure convergence, and it must not be presented as a routine consequence of RH/QQRH.

The correct use of AHVRPNT at this stage is narrower:
- its principal theorem gives weak convergence of the actual weighted prime-moment response against compactly supported test functions;
- its Euler-germ identity identifies logarithm-weighted von-Mangoldt moments with derivatives of the corrected Euler response in Re(s)>1;
- an additional P-gradient-specific test-function/transform identity is required before these statements can control the P-functional near p².

No implication Relation(P) -> G_P≡0 is assumed in the new OZDI_ANALYTICAL_ARITHMETIC_CLOSURE parent. The parent target remains the P-dependent boundary receiver, and its derivation is the open synthesis problem.