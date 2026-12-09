import RamanujansPackage.Spine.Literature.RSInputs

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage.Literature

/-!
LIT_DERIVED = elementary consequences of established mathematical results
with project-specific formulations and paper derivations in LITERATURE.md.
These are admitted *formal inputs*, not claimed native proofs or verbatim
theorems of a cited paper. No conjectural global transfer appears here.
-/

/-- The completion correction has only finitely many possible imaginary
coordinates of poles; choose a padded interval avoiding them all. -/
axiom LIT_DERIVED_SAFE_INTERVAL (D : RSData) :
    Nonempty (SafeInterval D)

/-- Compact cutoff, continuous extension, and regularized-sign duality.
The construction is local on the padded pole-free interval. -/
axiom LIT_DERIVED_WA01_COMPACT_DUALITY
    (D : RSData) (I : SafeInterval D) :
    RSCompactDuality D I

/-- The actual moving-cutoff residual is bounded, using absolute convergence
strictly to the right of one, compact-strip uniform continuity, and the
elementary positive cosine integral bound. No RH or Ramanujan premise. -/
axiom LIT_DERIVED_WA02_JUMP_ANALYSIS
    (D : RSData) (I : SafeInterval D)
    (h : RSAbsoluteConvergence D) :
    JumpAnalysis D I

/-- Finite power-trace block recovery by grouping multiplicities and
inverting the Vandermonde matrix on distinct local parameters. -/
axiom LIT_DERIVED_WA03_BLOCK_RECOVERY (F : RSFamily) :
    SatakeBlockRecovery F

/-- Elementary square-root/subexponential cutoff-scale absorption. -/
axiom LIT_DERIVED_WA03_SCALE_ENVELOPE :
    PrimePowerScaleEnvelope

end RamanujansPackage.Literature
