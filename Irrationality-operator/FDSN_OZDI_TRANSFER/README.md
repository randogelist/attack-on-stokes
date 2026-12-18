# FDSN_OZDI_TRANSFER — prime-witness transfer to numerical odd-zeta independence

Status: B-Tier research target; open.  
Branch: main.  
Parent nodes: FDSP2_HYPERTRANSCENDENCE and FDSN_ARITHMETICS.  
Terminal consumer: OZDI.Statement.  
Conjectural premises: none permitted; CX_01 is explicitly excluded.

## 0. Frozen objective

Develop a proof of

  AlgebraicIndependent ℚ
    (fun (k,m) : ℕ × ℕ => iteratedDeriv m riemannZeta (2*k+3))

from the FDSP2/FDSN arithmetic foundation, with no CX_01 premise.

The index k starts at 0, so the odd arguments are 3,5,7,... . This is
equivalent by reindexing to the conventional k>=1 notation ζ^(m)(2k+1).

This target is an intermediate proof program, not a declaration that OZDI
has been proved.

## 1. Arithmetic-function encoding

For k,m >= 0 define the arithmetic function

  a_(k,m)(n) = (-log n)^m / n^(2*k+3),   n >= 1,

with the usual convention for the zeroth power. Its Dirichlet series is

  L_(k,m)(s)
    = sum_(n>=1) a_(k,m)(n) n^(-s)
    = ζ^(m)(2*k+3+s)

in the half-plane of absolute convergence, on the half-plane of absolute convergence. In fact, for every k>=0 and
m>=0 the series already converges absolutely at s=0, so no analytic
continuation is needed to identify the target value. In particular,

  L_(k,m)(0) = ζ^(m)(2*k+3).

Dirichlet convolution corresponds to multiplication of Dirichlet series.
The coefficient sequence of a product is the convolution of the sequences.

## 2. Prime-coordinate witness lemma

For every finite set F of distinct pairs (k,m), the vectors

  p ↦ a_(k,m)(p)
    = (-log p)^m / p^(2*k+3)

are linearly independent over C.

Proof: suppose a nontrivial finite linear combination vanishes at every
prime. Choose the smallest k_0 occurring with a nonzero coefficient, and
within that k_0 choose the largest m_0 with nonzero coefficient. Multiply
the identity by p^(2*k_0+3). The terms with k=k_0 form a nonzero polynomial
Q(log p), whose degree is m_0. All terms with k>k_0 are
O((log p)^M/p^2) for some finite M. Thus

  Q(log p) = O((log p)^M/p^2)

along all primes. Since primes are unbounded, the right side tends to zero,
while a nonzero polynomial evaluated at log p cannot tend to zero. This is
a contradiction.

Consequently, the FDSN prime-coefficient criterion applies to every finite
subfamily and yields algebraic independence of the arithmetic functions
a_(k,m) as elements of the Dirichlet-convolution algebra.


Detailed derivation: [Spine/PRIME_TO_DIRICHLET_GERMS.md](Spine/PRIME_TO_DIRICHLET_GERMS.md). This proves the finite prime-vector independence and the germ-level Dirichlet-series transfer, while explicitly preserving the point-evaluation gap.

## 3. What transfers immediately, and what does not

The Dirichlet-series transform

  D : arithmetic functions -> Dirichlet-series germs,
  f ↦ sum_n f(n)n^(-s),

is multiplicative for Dirichlet convolution. On a suitable right
half-plane it is injective by uniqueness of Dirichlet-series coefficients.

Therefore the arithmetic-function algebraic independence gives algebraic
independence of the corresponding Dirichlet-series germs:

  AlgebraicIndependent_C { L_(k,m)(s) : k,m >= 0 }

as functions/germs of s, subject to the common-domain and coefficient
uniqueness details.

**It does not by itself give algebraic independence of their values at
s=0.** A nonzero analytic function can vanish at one point. In particular,
a polynomial P can satisfy

  P(L_(k,m)(0)) = 0

while the analytic function

  s ↦ P(L_(k,m)(s))

is nonzero and merely has a zero at s=0.

This is the central evaluation gap. Generic nonvanishing, germ independence,
prime-coordinate independence, and injectivity of the Dirichlet-series
transform do not automatically imply injectivity of the single numerical
evaluation character at s=0.

## 4. Singular endpoint

The singular endpoint is:

  FDSN_OZDI_EVALUATION_FAITHFULNESS

For every finite set F of odd-zeta derivative indices and every nonzero
polynomial P over Q,

  P( {L_i(0)}_(i in F) ) != 0.

The endpoint must be proved from the FDSP2/FDSN structure and analytic
arithmetic estimates, not assumed as an axiom. Its statement is exactly
the finite-subfamily form of OZDI, so the proof must expose a genuine
additional mechanism rather than rename the target.

The intended witness formulation is:

  if P({L_i(0)}) = 0 and P != 0,
  construct a nonzero finite gradient vector (∂_i P({L_j(0)})),
  form its Dirichlet-gradient coefficient sequence
      b_P(n) = sum_i (∂_i P({L_j(0)})) a_i(n),
  and prove that the numerical relation forces b_P(n)=0 for every n.

The prime-coordinate lemma then gives a prime p with b_P(p) != 0 whenever
the gradient is nonzero. The missing argument is the evaluation/analytic
receiver that forces all b_P(n) to vanish from the assumed numerical
relation, using only the FDSP2/FDSN foundation and explicit analytic facts.

## 5. Evaluation character and non-circularity test

For Re(s) sufficiently large define the character

  χ_s(f) = sum_n f(n)n^(-s).

It satisfies χ_s(f*g)=χ_s(f)χ_s(g). The numerical target uses χ_0 after
analytic continuation.

A proposed transfer must address all of the following:

1. Define the common analytic continuation domain for the finite family
   involved in a polynomial relation.
2. Prove the relevant derivation/gradient identity for χ_s, including
   every sum interchange and convergence condition.
3. Explain why a zero at s=0 forces the coefficient witness to vanish,
   rather than merely giving a zero of finite order.
4. Identify the exact FDSP2/FDSN theorem that supplies this rigidity.
5. Avoid assuming that χ_0 is injective on the generated algebra: that
   assertion is the desired OZDI conclusion in another form.

The prime derivations D_p on the convolution algebra are not automatically
derivations of the scalar field C after applying χ_0. No descent of D_p
through the evaluation character is asserted.


Integrated reduction: [Spine/INTEGRATED_P_FUNCTIONAL_FDSN_DEDEKIND.md](Spine/INTEGRATED_P_FUNCTIONAL_FDSN_DEDEKIND.md). This combines the canonical P-functional, its rigidity-to-annihilation reduction, the FDSN prime witness, and the exact Dedekind-RH entrypoints.

Pulled-source reduction: [Spine/PULLED_SOURCE_REDUCTION.md](Spine/PULLED_SOURCE_REDUCTION.md). This reconciles the actual OZDI S00–S04d/R05–RR16 sources with the FDSN and Dedekind RH packages, and corrects the FDSN native-evidence status to UNKNOWN for the current source revision.

Reduced receiver: [Spine/REDUCED_P_FUNCTIONAL_RECEIVER.md](Spine/REDUCED_P_FUNCTIONAL_RECEIVER.md). This is the current compact spine: FDSN supplies a nonzero square-pole residue; Dedekind RH may enter only through a proved analytic adapter yielding P-functional boundary boundedness.

Exact entrypoint reconciliation: [Spine/P_FUNCTIONAL_FDSN_DEDEKIND_ENTRYPOINTS.md](Spine/P_FUNCTIONAL_FDSN_DEDEKIND_ENTRYPOINTS.md). This records the actual P-functional zero criterion, the FDSN arithmetic-family specialization required for prime witnesses, and the opt-in Dedekind RH research axiom and its limits.

Further structural audit: [Spine/EVALUATION_CHARACTER_OBSTRUCTION.md](Spine/EVALUATION_CHARACTER_OBSTRUCTION.md). The possible connection to Dedekind RH is assessed in [Spine/DEDEKIND_RH_BRIDGE_AUDIT.md](Spine/DEDEKIND_RH_BRIDGE_AUDIT.md): it identifies the Euler-product/explicit-formula route and explains why no direct implication to evaluation faithfulness is currently available. The central contradiction receiver is now specified in [Spine/P_FUNCTIONAL_RECEIVER.md](Spine/P_FUNCTIONAL_RECEIVER.md): the resolvent functional has a simple pole at each positive square, with residue exactly the corresponding Dirichlet-gradient coefficient. Local boundary boundedness would force all coefficients to vanish. The Herglotz/Hermite–Biehler hypothesis test is in [Spine/HERMITe_BIEHLER_HERGlOTZ_TEST.md](Spine/HERMITe_BIEHLER_HERGlOTZ_TEST.md): the Herglotz property is equivalent to one-sign coefficients, while the dual weak-HB route requires two independent inequalities for the P-dependent entire pair. The concrete adapter test is in [Spine/EULER_PRODUCT_ADAPTER.md](Spine/EULER_PRODUCT_ADAPTER.md): each monomial is a parameter derivative of a finite product of Euler factors for ζ_Q, but a general polynomial is a finite sum of such terms, not generally a Dedekind zeta function. The prime-power logarithmic-derivative expansion, Bell-polynomial formulas, and the key consequence that OZDI includes transcendence of ζ(3) are recorded in [Spine/PRIME_POWER_BELL_RH_BARRIER.md](Spine/PRIME_POWER_BELL_RH_BARRIER.md). The propagation problem is reduced separately in [Spine/PROPAGATION_REDUCTION.md](Spine/PROPAGATION_REDUCTION.md): zero propagation is equivalent to differential-ideal stability of the numerical relation kernel, and finite-shift closure is still open. A new structural obstruction, [Spine/NO_FINITE_SHIFT_CLOSURE.md](Spine/NO_FINITE_SHIFT_CLOSURE.md), proves that no nonconstant polynomial has a finite-dimensional shift orbit in the free polynomial algebra. Any useful finite recurrence must therefore arise only after numerical evaluation or from an independently justified quotient. The character-space and differential-ideal criterion is developed in [Spine/CHARACTER_SPACE_TANGENCY.md](Spine/CHARACTER_SPACE_TANGENCY.md), including the exact finite-order-contact obstruction. The evaluated orbit is further identified with a logarithmic moment sequence in [Spine/EVALUATED_ORBIT_MOMENTS.md](Spine/EVALUATED_ORBIT_MOMENTS.md), including the exact all-moments uniqueness implication and the failure of zeroth-moment propagation in general. The orbit's exact Taylor formula and the limitation of zero propagation are recorded in [Spine/CHARACTER_ORBIT_RIGIDITY.md](Spine/CHARACTER_ORBIT_RIGIDITY.md). A second route is developed in [Spine/CHARACTER_ORBIT_RIGIDITY.md](Spine/CHARACTER_ORBIT_RIGIDITY.md): the Dirichlet-twist semigroup, its infinitesimal derivation, the commutator with prime derivations, and a positive-cone nonvanishing result. It proves that χ₀ is a character on the ℓ¹ Dirichlet-convolution algebra and shows explicitly that the existing prime derivations do not descend through χ₀ in general.

## 6. Proposed dependency spine

T0. **ODD_ZETA_DIRICHLET_ENCODING** — identify each odd-zeta derivative
with the value at zero of its Dirichlet-series germ.

T1. **PRIME_VECTOR_INDEPENDENCE** — prove finite linear independence of
the prime restrictions p ↦ (-log p)^m/p^(2k+3).

T2. **FDSN_GERM_INDEPENDENCE** — apply the verified FDSN prime-coordinate
criterion and injective Dirichlet-series transform to obtain germ
algebraic independence.

T3. **EVALUATION_CHARACTER_ANALYSIS** — establish χ_s on the common
half-plane Re(s)>-2 and its multiplicativity. Since s=0 lies inside this
half-plane for every generator, no analytic continuation is needed for the
individual target values.

T4. **FDSN_OZDI_EVALUATION_FAITHFULNESS** — derive that a polynomial
relation at s=0 forces its Dirichlet-gradient witness to vanish
coefficientwise. This is the sole singular mathematical WX.

T5. **OZDI** — conclude universal algebraic independence of all odd-zeta
derivatives.

## 7. Evidence and scope boundary

- FDSN_ARITHMETICS has a request-bound native work pass for its submitted
  source revision; this is supporting evidence, not proof of T4.
- The current OZDI repository main source includes the native receiver
  statement and residue encoding, but the extensive R48 derivation history
  in the B-Tier TXT is candidate work from an older source snapshot and is
  not present as a verified current Lean proof chain.
- CX_01 is not a premise of this target.
- No current proof of evaluation faithfulness is claimed.
- No native compilation or kernel verification is claimed for this new
  transfer target.

## 8. Acceptance criterion

The target is closed only when T0-T4 have complete on-paper derivations,
the exact numerical evaluation theorem has been proved without CX_01,
and the resulting OZDI statement is verified in the authorized native
Leaner environment. A germ-level algebraic-independence theorem alone
does not satisfy acceptance.
