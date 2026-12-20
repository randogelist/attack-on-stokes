import RHRedPrimeRoot.Spine.Radial
import RHRedPrimeRoot.Receiver
import RHRed.Tilt
import RHRed.Chord
import RHRed.Projection
import RHRed.FactorialStep
import RHRedPrimeRoot.Line
import RHRedPrimeRoot.Interlace
import RHRedPrimeRoot.Arrow
import RHRedPrimeRoot.GridFurther
import RHRedPrimeRoot.GridBound
import RHRedPrimeRoot.GridGap
import RHRedPrimeRoot.Hilbert90
import PrimeRootPacking

/-! Keep the direct PrimeRoot application for a same-build control. The
optimized proof retains the uniform prime-root window, changes eleven local
lemmas, and folds the resulting analytic and arithmetic proofs together. -/

namespace RHRedPrimeRoot

theorem directRH : _root_.RiemannHypothesis :=
  RHInterchange.fromFixedBound RHRedPrimeRoot.fixedBound

private def pack : Lean.CoreM Unit :=
  PrimeRootPacking.run ``RHRedPrimeRoot.directRH `RHRedPrimeRoot.radialRH
    ``RHRedPrimeRoot.prime_window #[
      (``three_lines_bound_of_LFunction_eq_zero, ``RHRed.Strip.finiteBound),
      (``Real.le_sin_mul, ``RHRed.chord),
      (``card_hom_lattice_eq_card_equivariant, ``RHRed.Projection.card_hom_lattice_eq_card_equivariant),
      (``_root_.index_stabilizer_line, ``RHRedPrimeRoot.lineIndex),
      (``groupCohomology.exists_div_of_norm_eq_one, ``RHRedPrimeRoot.cyclicHilbert90),
      (``Data.abs_gridParam_le, ``Data.absByCentres),
      (``Data.hasGap_gridParam, ``Data.gapByOrder),
      (``Data.gridParam_interlace, ``Data.interlaceByCounts),
      (``Data.paramsCorrespond_first_arrow, ``Data.arrowBySymmetry),
      (``Data.exists_isSteep, ``Data.steepByRank),
      (``Data.heightPerRow_le, ``RHRed.FactorialStep.heightPerRow_le)]
    (receiver := some (``RHRedPrimeRoot.fixedBound, ``RHInterchange.fromFixedBound,
      ``RHRedPrimeRoot.Receiver.fromFixedBound))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM pack

example : _root_.RiemannHypothesis := RHRedPrimeRoot.radialRH
#print axioms RHRedPrimeRoot.radialRH

end RHRedPrimeRoot
