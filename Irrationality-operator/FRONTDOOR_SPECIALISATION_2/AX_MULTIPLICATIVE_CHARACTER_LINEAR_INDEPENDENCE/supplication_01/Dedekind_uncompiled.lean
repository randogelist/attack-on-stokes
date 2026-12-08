import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! AX01: pinned native Mathlib Dedekind root. Initial uncompiled source. -/
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax01_dedekind_independence
    (M I F : Type*) [MulOneClass M] [CommRing F] [IsDomain F]
    (f : I → M →* F) (hf : Function.Injective f) :
    LinearIndependent F (fun i => (f i : M → F)) := by
  exact (_root_.linearIndependent_monoidHom M F).comp f hf

end NumberTheory.FrontdoorSpecialisation2
