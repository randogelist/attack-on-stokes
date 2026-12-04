import BTierLeanTreeMirror.MMSM.Frontier

/-!
# MMSM B-Tier spine

The live spine is split into four compiler-facing endpoint modules:

* `BTierLeanTreeMirror.MMSM.Common`
* `BTierLeanTreeMirror.MMSM.Window`
* `BTierLeanTreeMirror.MMSM.Action`
* `BTierLeanTreeMirror.MMSM.Frontier`

The aggregate target imports the frontier module, which imports the complete
endpoint chain. The PDE and probability estimates remain explicit inputs.
-/
