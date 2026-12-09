# Literature inputs — Ramanujan 1/4

Classification: **PREPARED LITERATURE-INPUT CONDITIONAL ASSEMBLY**.
This is not a new unconditional proof, native work pass, or certification.

## Literature facts

**LIT-01 — Rankin–Selberg local factors and exact quadratic readout.**
For actual unitary cuspidal GL_n representations over Q, at unramified p,
the Rankin–Selberg self-convolution has parameters alpha_i conjugate(alpha_j).
Logarithmic differentiation gives
`b_pi(p^k) = log(p) |sum_j alpha_j(p)^k|^2`.
References:

* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg
  convolutions*, American Journal of Mathematics 105 (1983), 367–464.
  https://www.math.columbia.edu/~hj/Rankin%20Selberg%20convolutions.pdf
* K. Soundararajan and J. Thorner, with appendix by F. Brumley,
  *Weak subconvexity without a Ramanujan hypothesis*, Duke Math. J.
  168 (2019), 1231–1268, DOI 10.1215/00127094-2018-0065.
  https://arxiv.org/abs/1804.03654
  In arXiv v2: equations (1.2)–(1.3), Section 2, especially the
  discussion following Lemma 2.2, and Appendix A.

**LIT-02 — Absolute convergence of the logarithmic derivative.**
Soundararajan–Thorner, Lemmas 2.2–2.3 (especially (2.14), arXiv v2
p. 8) and the verification of (1.9) for Rankin–Selberg convolutions
supply unconditional absolute weighted summability for sigma>1.
Brumley's Appendix A provides the local coefficient inequalities,
including ramified places. Thus the exact RSAbsoluteConvergence and
RSLogDerivativeIdentity properties are classical for correctly identified
self-convolution data. The quoted results do not give absolute convergence
on the moving critical-line abscissa, nor do we need that.

**LIT-03 — Uniform boundedness.**
Banach–Steinhaus (Rudin, *Functional Analysis*, 2nd ed., Theorem 2.5;
https://mathworld.wolfram.com/Banach-SteinhausTheorem.html).
The existing WA01 receiver is an application to the compact-test
continuous linear functionals. Their construction is described below.

**LIT-04 — Vandermonde determinant.**
NIST DLMF §1.3(ii), equation 1.3.13:
https://dlmf.nist.gov/1.3.E13.
Distinct parameters give an invertible matrix. This is the classical
finite-dimensional ingredient; the local block bound below is a project
derivation, not a quoted automorphic theorem.

## Project-specific consequences (LIT_DERIVED)

The following are explicit admitted theorem inputs in DerivedInputs.lean.
Their names distinguish elementary derived formulations from directly
cited results. They have not been independently formalized or compiled.

1. SAFE_INTERVAL. For each of the finitely many gamma shifts, digamma
   poles can occur only when Im(s) = -Im(gammaShift). The 1/s term has
   no pole for Re(s)>=1/2. Choose a compact positive-length interval
   with positive padding avoiding those finitely many heights.
   The correction is continuous on the resulting closed moving strip.

2. WA01_COMPACT_DUALITY. Let I=[a,b] and choose a continuous tent w,
   0<=w<=1, equal to one on I and zero outside its padded neighborhood.
   The finite-cutoff response is continuous on this neighborhood by
   SafeInterval and continuity of the finite sum and finite integral.
   For g in C_b(R), the product w*g is a compact continuous test.
   Define L_X(g)=pi^(-1) integral w*g*F_X. The operator is bounded by
   pi^(-1) integral w*|F_X|. Extend F_X continuously off the padded
   neighborhood, e.g. by clamping the real coordinate to its endpoints.
   Using g_epsilon=F_X/(|F_X|+epsilon) for that extension, norm<=1, and
   letting epsilon decrease to zero gives
   ||F_X||_{L1(I)} <= pi ||L_X||.
   This constructs the exact compact-duality provider, independently
   of any uniform bound in X. At X<2 the response is zero.
   Banach–Steinhaus supplies uniform operator bounds from fixed-test
   boundedness. It does not construct WX01.

3. WA02_JUMP_ANALYSIS. Take X>=3, sigma_X=1/2+1/sqrt(log X),
   delta_X=|sigma_X-sigma_{X-1}|=O(1/(X(log X)^(3/2))).
   The contribution of the old coefficients to the jump residual is
   at most delta_X sum_{2<=m<X}|b(m)|m^(-1/2)log m.
   For any fixed 0<eta<1/2, LIT-02 bounds this by a constant times
   X^(-1/2+eta)/sqrt(log X), hence it tends to zero.
   The pole subtraction's width increment is bounded by delta_X times
   integral_1^X u^(-1/2)log u du, and the endpoint cell by (X-1)^(-1/2).
   Both vanish. Uniform continuity of the correction on the compact
   strip makes its width increment vanish. Thus the exact defined
   jumpResidual tends uniformly to zero on I. All finite initial
   cutoffs are continuous and bounded there.
   The cosine integral tends to 2|I|/pi: substitute t log X and split
   into full periods of |cos| plus at most two partial periods.
   Each individual integral for X>=3 is strictly positive.
   This proves the existence of the uniform positive mode lower bound,
   bounded residual norm and integrability used in JumpAnalysis.

4. WA03_BLOCK_RECOVERY. Group the Satake parameters into d distinct
   beta_l with positive multiplicities m_l. For 0<=r<d,
   S(k+r)=sum_l beta_l^r m_l beta_l^k.
   Let V=(beta_l^r) and C=||V^(-1)||_{infty->infty}, using LIT-04.
   Then |beta_l|^k <= C max_{0<=r<d}|S(k+r)| since m_l>=1.
   Squaring gives SatakeBlockRecovery, with A=max(1,C^2).
   Constants depend on the fixed packet, not k.

5. WA03_SCALE_ENVELOPE. Put a=log p>0. For fixed r<d and k>=2,
   cutoffScale(p^(k+r)) =
   exp(k*a/2) exp(r*a/2+sqrt((k+r)*a)).
   Use sqrt((k+r)*a) <= sqrt(k*a)+sqrt(r*a) and
   sqrt(k*a) <= epsilon*k+a/(4*epsilon).
   A constant B=exp(d*a/2+sqrt(d*a)+a/(4*epsilon)) suffices.
   Since p>=2 and k+r>=2, the cutoff is at least four.
   This uses no additional arithmetic conjecture.

## Assembly and evidence boundary

RSClassicalInputs requires exact quadratic readout, absolute convergence and
logarithmic derivative identification for the supplied abstract family. The
first two are used in the capstone; the third is retained for provenance
and subsequent arithmetic work, not claimed as a load-bearing dependency.
No axiom asserts those properties for arbitrary synthetic RSData.

The existing five receiver axioms are retained at their original names.
They are standard/elementary consequences under their provider hypotheses;
the exact native replacements have not all been checked. The five new
LIT_DERIVED input axioms supply the classical construction side of the
bridge packet. Labeling them as literature-derived does not remove their
formal axiom status.

**OPEN WX01 is not literature.** It remains the explicit
DirichletRSTestTransport premise. In particular no cited Rankin–Selberg
theorem implies it from ordinary Dirichlet AHVRPNT. Under AHVRPNT the
existing domination contract is equivalent to weak test boundedness
because its residual can encode the bound itself (m=0). A genuinely
non-circular transport construction remains the main mathematical problem.
Exact identification/coverage of actual automorphic representations
and their Satake packets also remains explicit/open.

Root: RamanujansPackage.Literature.RAMANUJAN_1_4_LITERATURE_CONDITIONAL
Work-check target: +RamanujansPackage.Spine.Literature.WorkCheck:leanArts

Historical native work pass: source 7b8b5d44e45d2d61b92e095019ce01dd746d5f8a,
worker 02, request ramanujan-conditional-spine-7b8b5d44-e02-r1, run
48427024099, attempt 1, exit 0, as supplied by the operator. This covers
the earlier Axiomatic.WorkCheck only, not the new Literature modules.

No Lean execution, audit, hashing, scheduler submission, or evidence
promotion is performed by this addition.
