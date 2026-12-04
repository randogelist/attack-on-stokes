import Nativizer04
import Nativizer04Compatibility.SetCompatibility

/-!
# Compare the live native indexed-set proof against the pinned source cutout

This target imports the baseline Nativizer04 receiver, the unchanged copied
Init-only Nativizer05 core and the seven compatibility candidates. The two
proof bodies below are copied verbatim from live Window.lean at 5a7780be02e755a23730e97b15d2655b14717964.
Only the finiteTraces_exhaust declaration name is changed to avoid duplicate
names in this isolated target. Its statement is unchanged.
-/

open Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v
variable {D : Type u} (W : Windows.{u,v} D)

namespace Windows

theorem mem_allAdmitted_iff (a : D) : a ∈ W.allAdmitted ↔ ∀ n, a ∈ W.admitted n := by
  change NativeImports.Nativizer05.IndexedSetCore.iInter (fun n => W.admitted n) a ↔
    ∀ n, W.admitted n a
  exact NativeImports.Nativizer05.IndexedSetCore.mem_iInter

end Windows

theorem finiteTraces_exhaust_native05 (c : Cost W) (m : Nat) :
    (⋃ k, finiteTraces W c m k) = W.admitted m := by
  change NativeImports.Nativizer05.IndexedSetCore.iUnion
    (fun k : Nat => fun a : D => ∃ x : W.Witness m, W.trace m x = a ∧ c m x ≤ k) =
      NativeImports.Nativizer05.IndexedSetCore.range (W.trace m)
  exact NativeImports.Nativizer05.IndexedSetCore.finiteTraces_exhaust (W.trace m) (c m)

end BTierLeanTreeMirror.MMSM
