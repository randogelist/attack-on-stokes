import BTierLeanTreeMirror.MMSM.Frontier
import BTierLeanTreeMirror.QUANTUM_EXCLUSION

/-!
# MMSM and QUANTUM_EXCLUSION B-Tier package

The two main anchors are MMSM and QUANTUM_EXCLUSION.

MMSM retains its compiler-facing endpoint modules:

* `BTierLeanTreeMirror.MMSM.Common`
* `BTierLeanTreeMirror.MMSM.Window`
* `BTierLeanTreeMirror.MMSM.Action`
* `BTierLeanTreeMirror.MMSM.Frontier`

QUANTUM_EXCLUSION adds the finite-horizon regularity domain, its restricted
exceptional measure, finite-certificate exhaustion, and the MMSM bridge.

The aggregate target imports both anchors. The physical action criterion,
prescribed Gaussian laws, zero-defect estimates, and null selected-representation
gaps remain explicit inputs. Source preparation is not compiler verification.
-/

