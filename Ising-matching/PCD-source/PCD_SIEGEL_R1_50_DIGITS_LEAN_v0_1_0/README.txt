PCD_SIEGEL_R1_50_DIGITS_LEAN_v0_1_0

Target: the finite-volume d=3, q=2, R=1 endpoint r_1.
This is not the infinite-volume critical threshold p_c(3,2).

Certified decimal target:
  0.16731682234439568039121363749116424333793795210633

The real endpoint is defined independently of this decimal: existence on
[0,1] follows from the intermediate value theorem for 3*(1-p)^6=1, and
uniqueness follows from strict monotonicity. In ordinary mathematical
notation this root is 1 - 3^(-1/6); the Lean proof uses its polynomial
characterization directly, without real-power evaluation.

The rounding theorem states an error strictly less than 1/(2*10^50).
This proves the nearest rounded decimal with 50 places. It does not claim
that every displayed digit is a truncated decimal expansion.

Files:
  IntegerCertificate.lean -- exact integer boundary checks, Lean core only.
  RootCertificate.lean -- real root, uniqueness, 50-place error.
  FiniteSixBonds.lean -- six-bond FK partition and connectivity polynomials.
  Main.lean -- small console program displaying the certified result.

The six distinct bonds from the origin to the wired boundary are retained.
The k=0 term has FK weight factor 4; the other terms have factor 2.
The resulting connectivity probability is
  W_1(p) = (1-(1-p)^6)/(1+(1-p)^6).
Its endpoint satisfies W_1(r_1)=1/2.

Representation boundary:
The previously derived Siegel-G endpoint G_1(1) equals this polynomial root.
This package formalizes the polynomial endpoint and finite sum identities.
It does not formalize the integral/binomial-series identity defining G_R,
the lattice-to-six-bond graph reduction, or an infinite-volume error bound.
The missing quantitative ingredient for physical 50 digits is an effective
bound on |G_R(1)-p_c(3,2)| that becomes sufficiently small at a computable R.

Build (Lean and Mathlib v4.33.0):
  lake update
  lake exe cache get
  lake build
  lake exe pcd_siegel_r1

The default build checks the proof library and builds the display program.
The display program imports only the core arithmetic certificate, avoiding
native-code compilation of the whole real-analysis dependency tree.

If an existing Mathlib v4.33.0 environment is available, the .lean files can
instead be checked there in order: IntegerCertificate, RootCertificate,
FiniteSixBonds, Main. No Python computation is trusted by the Lean proof.

Read VALIDATION.txt for the actual compilation results and environment.
