import RHRed.Scan01
import RHRed.Scan02
import RHRed.Scan03
import RHRed.Scan04
import RHRed.Compare
import RHRed.Tilt
import RHRed.Chord
import RHRed.Powers
import RHRed.LogThree

/-! Compare closed routes to ordinary RH, one mathematical change at a time. -/

private def comparisons : Array RHRed.Exchange := #[
  ⟨``three_lines_bound_of_LFunction_eq_zero, ``RHRed.Strip.tiltedBound,
    `RHRed.analyticTilt, `RHRed.tiltRH, false,
    `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'⟩,
  ⟨``RHRed.Strip.tiltedBound, ``RHRed.Strip.finiteBound,
    `RHRed.analyticFinite, `RHRed.finiteRH, false, `PhragmenLindelof.vertical_strip⟩,
  ⟨``Real.le_sin_mul, ``RHRed.chord,
    `RHRed.analyticChord, `RHRed.chordRH, false, `Real.strictConcaveOn_sin_Icc⟩,
  ⟨``exists_prime_modEq_one_log_mem, ``RHRed.Powers.exists_prime_modEq_one_log_mem,
    `RHRed.powerBound, `RHRed.powerRH, true, `Chebyshev.isBigO_psi_sub_theta_sqrt⟩,
  ⟨``IsPolar.exists_window_sub_mul_le, ``RHRed.coarseWindow,
    `RHRed.windowBound, `RHRed.windowRH, true, `Real.log_three_near_10⟩
]

private def measureLadder : Lean.CoreM Unit :=
  RHRed.compete ``RHInterchange.directRH ``RHInterchange.fixedBound
    ``RHInterchange.fromFixedBound comparisons

set_option maxHeartbeats 0 in
set_option Elab.async false in
run_cmd Lean.Elab.Command.liftCoreM measureLadder

#check RHRed.analyticChord
#check RHRed.windowBound
#check RHRed.windowRH
#print axioms RHRed.windowRH
