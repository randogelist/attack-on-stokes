# The uniform 10r/3 odd zeta problem

The requested statement is UniformOddZeta.Target in main.lean. For every odd natural
r at least 3 it asks for an odd s at least r+2 satisfying 3s < 10r and
ζ(s) ≠ q for every rational q. The kernel-facing value is Mathlib's riemannZeta.
No unconditional declaration of Target is supplied here. The established 6r−1
theorem in the parent package provides no witness in the smaller set by itself.

## Proof structure

- Window proves the integer cutoff, its ratio interval and the equivalent width
  floor(7r/6). The determinant uses the first excluded odd index as cutoff.
- Logs, Gap, Cancellation and Comparison handle the four logarithms, the quartic
  Fourier coefficients and the strict gap 3419/1000000. The comparison works
  with arbitrary Euler constant parameter g and a tolerance of 1/1000 on each side.
- Hankel defines the actual normalized iterated derivatives, sums, index
  embeddings, real matrices and determinants. It transfers rationality through
  the determinant of a matrix of linear forms.
- Products, Numerator, Fractions and Expansion place the weight over the common
  denominator D_M^(q-r). The outer factors cancel the extra poles.
  OddZeta.Algebra.PartialFractions supplies the rational expansion theorem.
  Reflection, Differentiate and Poles give the parity cancellations, derivatives
  and summation of the shifted series. Denominator handles one common integer
  across the whole finite window, independent of the scale. Scale proves the
  normalized size limit and that the factor Q^K has vanishing cost. The
  lemma lower_of_cleared allows one to work with the cleared determinant.
  Valuations converts local prime bounds on that rational number into
  a real logarithmic bound. The selected primes must cover its denominator.
  The existence and total size of the local bounds remain to be shown.
- Pearson and Boundary prove the shift and the derivative identity. Telescope,
  Summability and Recurrence connect a polynomial representation with vanishing
  upper boundary to the exact moment recurrence. Decay, PearsonPolynomial,
  OddPart and MomentRelation supply those two premises for all polynomials
  whose Pearson image fits within the moment matrix by the degree bound.
  Rank extracts independent rows and columns given a bound on the matrix rank.
  Padding, HankelStep and ShortRelation turn failure of that bound into a nonzero
  recurrence of length at most n − κ + 1 valid for every shift up to n + κ.
  LastCoefficient and Extension trim the vector, then construct the infinite
  recurrence. FiniteModel shows this sequence passes all the Pearson tests
  of degree less than twice the actual recurrence order s.
  OddFunctional and Annihilator realize the recurrence as a finite odd
  functional. Composition uses Cayley–Hamilton on the polynomial quotient
  by its annihilator P. Multiplication by the residue class of (X+1/2)²
  has a characteristic polynomial of degree deg P = 2s. Division by that
  polynomial extends the tests to all degrees, including when s is zero.
  FiniteSolution retains only the initial r + width r moments.
- Agreement, MatchSpan and Transport encode matching on polynomials of
  degree at most twice that number, using limits of partial sums.
  Lift and RaiseAll allow the equal tuple and the seed tuple to be compared
  through the all-M tuple. SeedMultiplicity, SeedZero and SeedBoundary
  compare the value of the separating polynomial in the two functionals.
  SeedExclude and PearsonRank assemble the rank argument from these files.
- Fourier and Vandermonde give finite pair estimates and complete the four
  squares. ChordSeries, ChordBound and PairSeries pass to the logarithm
  series inside the unit disk, with all diagonal terms accounted for.
  RadialBound, RadialError, RadialNode and Circles specialize the weighted
  bound to complex reciprocal nodes on the Cauchy circles. The explicit error
  is K log 4 + 10 K²/M + 2K log M for K ≥ 1 and M ≥ 4, with the size
  correction N(K − CN)b₀ kept separately. The logarithm is used only for
  distinct reciprocal nodes. A repeated node makes the alternant zero.
- MonomialStep expands the vanishing product ∏(X − zⱼ) at each node.
  Each reduction of a row of degree at least K costs at most 2^K in norm.
  Excess bounds the sum of the excess degrees by κ² for distinct exponents
  below K + κ. OrdinaryDet and Alternant give the resulting estimate
  |det(zⱼ^eᵢ)| ≤ 2^(Kκ²) |det V|, including colliding nodes.
  VandermondeLog and CircleDet combine it with the Fourier argument.
  ReversePowers works with the actual Hankel embeddings and extracts the
  power of M. This gives a direct alternative to divided differences in
  the draft. The logarithm of the extra factor is O_r(K).
- Bilinear, SampleMax, SampleMatrix and Sampling use two maximal
  evaluation determinants. Cramer's rule bounds normalized test vectors by
  one. Expanding the normalized matrix costs at most K! times the Kth power
  of the bilinear bound. If either family has no nonsingular sample the
  original determinant vanishes by successive column replacement.
  ComplexWeight, BilinearDerivative, CauchyPoint and CauchySampling apply
  ordinary one-variable Taylor estimates to the bilinear form.
  SampleIdentity, Samples, SampleDet and SampleBound put half of the
  quartic exponential on each side. The two samples can differ, since the
  squared estimate is applied to each one separately.
  CostMain, CostLoss and WeightCriterion absorb the size and normalization
  costs. The scalar hypothesis WeightEstimate asks for nonnegative
  envelopes for the normalized weight on the Cauchy circles whose total
  grows at most polynomially in M.
- PowerSums and ProfileCoeff compare the higher power sums at every
  exponent. RealSeries, RealWeight, ProfileQuartic and ProfileBound give
  the quartic envelope on the real axis. DiskDistortion and WeightDistortion
  control each displaced linear factor. The degree identity reduces the
  factor count to 1 + r + q + 4qa. WeightBudget and WeightControl use a
  summable envelope and assemble finite_upper.
- MatrixProduct and IntegerBasis expand a determinant after integral row
  and column changes. FiberOrder and BlockOrder count distinct indices
  in each class. ResidueBlocks combines the local costs and applies the
  variance bound for rational matrices with a block factorization.
- ClassBounds handles the finite variance bound and the shifted class
  cost with total size fixed.

## Native work checks and remaining inputs

The original criterion target_of_rank_and_rates has three premises.
The main module contains the reduction. Spine.ArithmeticChecks collects
independently testable auxiliary results for the arithmetic estimates.
No declaration of the unconditional target is claimed.

1. **BX01 passed.** The PearsonRank check on worker 02 finished with
   exit 0. Both pearson_rank and eventual_rank report only propext,
   Classical.choice and Quot.sound. In fact the rank bound holds for every
   M > r. [Native work check](https://github.com/randogelist/test/actions/runs/48966551514/job/150607573210),
   source 61fc00157412b656294f43fcdd69c0665d849329.
2. **BX02 under verification.** The [weight build](https://github.com/randogelist/test/actions/runs/48966830986/job/150608498358)
   checked finite_upper_of_weight with only the same three axioms. The
   run exited 1 in ProfileBound. The pointwise identity for profileCoeff
   was made explicit in the next revision. The scalar estimates and
   their integration must pass before this bridge can be marked complete.
3. Prove LowerEstimate under simultaneous rationality. This includes prime
   valuations at the shifted poles and the asymptotic prime sums. The
   fixed-denominator version is sufficient. LocalMinor and ClassMinor
   convert entry orders into determinant orders for a single residue class.
   The local Laurent coefficient estimates, the block factorization and the
   asymptotic comparison are separate tasks.

The criterion only needs cofinal rank and eventual bounds. A successful build
of a theorem containing those hypotheses does not discharge them. No RH or
extra global research axiom is introduced.

## A finite route for the arithmetic sums

Let A = a, D = M − a and L = 2a + 1. Count the integers in each
residue class first for the interval of length D + L + D, then for
its centered subinterval of length L. For the square of the first
count minus x times the second count, with the subtraction inside the
square, sum over all residue classes and all moduli up to A with von
Mangoldt weights. ResidueEnergy expresses the result exactly as

    triangle(2M+1) + x² triangle(2a+1)
      − 2x (triangle(M+a+1) − triangle(M−a)).

The kernel at positive distance j is log j less the contributions of
divisors greater than A. Since j ≤ 2M ≤ 3A, only j and j/2 can occur.
At zero distance the kernel is ψ(A). This gives a route using a
triangular sum of ordinary logarithms and two prime-power sums.

DistanceRate compares the four limiting shapes at lengths 2, 2d,
1+d and 1−d with the original constant. LogDistanceStep, LogDistanceSum
and LogDistanceLimit treat the ordinary logarithms by telescoping.
PsiTail, PsiRamp, RampSum and PsiLimit express the two omitted multiples
as triangular weights on von Mangoldt, then apply the prime number
theorem to ψ. TriangleLimit and EnergyLimit assemble the four limits.

For A < p ≤ 2A write U = 17t, B = (2A−p)/2 and D = 2 max(U−p,0).
On A < p ≤ U the cost in units of r² is

    −(2x−2)²(B−D)/4 − (2x−3)²D/4 − (xA−M)/2.

On U < p ≤ 2A it is −(2x−1)²B/4. Both are nonpositive. This
permits adding the higher prime powers in the upper range when obtaining
a lower bound. HighCost, HighLimit and HighExpansion use triangular
weights and one jump at U to evaluate the resulting sum H.

## Explicit arithmetic obligation

InnerShift removes the terms a+1 through M, whose derivatives vanish.
InnerPoles uses the denominator D_a^(q−r). InnerReflect keeps the
coefficients of the Taylor expansion under differentiation. InnerCleared
specifies the rational matrix P with determinant Q^K Δ. The harmonic
denominators now stop at a−j, as required for the prime estimates.
PascalShift, ClassProduct and PoleBlocks reassemble the selected minor
from its class matrices in the bases (Y−b)^i for integral b.

Write E for fullEnergy, x for q/r, and ψ for the Chebyshev function.
For a nonzero det P the remaining condition LocalEstimate is to find
a finite set S of primes covering its denominator and to show

    Σ_{p∈S} v_p(det P) log p / (rM)² ≥
        −K ψ(a)/(rM²) − E/(8M²) + H/M² − 1/4000.

The statement PoleEstimates requires this eventually for all pairs
of picks, for each fixed Q and cleared integer data. PoleCriterion
uses another 1/4000 for convergence and gives the PrimeEstimates
conclusion required by target_of_primes. The argument still needs
local coefficient estimates, the small-prime basis, and the sum of
the finite-size errors. The statements above describe the source
under development. Only named native work checks record verified results.

SeriesOrder tracks the bound v_p(F_n) ≥ w−nH. PoleOrder strips off
the denominator by a coefficient recursion. NumeratorOrder counts
the extracted powers for each outer linear factor, including zero
arguments, and for the centered numerator. BlockCharge uses only the
sum of the class sizes to complete squares. Identification of the
centered coefficients with the shifted blocks and the passage to
residue counts are separate obligations.

## Sources

The derivative construction and rank method follow Morley Davidson,
[The irrationality of ζ(5) and finite windows of odd zeta values](https://arxiv.org/abs/2612.06858v1),
sections 2.5–2.6. The 10r/3 parameter choice and bounds are the project's
research draft. The existing OddZeta port and its license are documented in
the parent package. Native work checks use the port-base package on Lean 4.33.
