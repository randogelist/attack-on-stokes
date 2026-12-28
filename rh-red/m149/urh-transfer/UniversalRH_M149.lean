import CanonicalURH.M149Transfer.main
import M149.Converse

/-! Literal machine interface for a joint source environment.
Only the implication out of blank-tape nonhalting is used. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer

def CX_M149 : Prop := ¬ M149.Halts M149.blank

theorem dirichlet_of_machine (hm : CX_M149) : DirichletLine :=
  M149.dirichlet_of_nonhalting hm

variable {D I : Type*} {R : URH.Registry D} {A : Tests D I}

/-- Projected is a post-analytic statement. It includes totality. -/
theorem URH_FROM_PROJECTED (hr : CX_RH) (hm : CX_M149)
    (ht : (ofRegistry R).Projected) : URH.Canonical R :=
  native_of_projected hr (dirichlet_of_machine hm) ht

/-- Arithmetic transfer for supplied registry and analytic attachments. -/
theorem URH_FROM_M149_83 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R))
    (hr : CX_RH) (hm : CX_M149) (ht : A.CX_M149_TRANSFER) :
    URH.Canonical R :=
  native_of_83 red an hr (dirichlet_of_machine hm) ht

theorem URH_FROM_M149_87 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis (ofRegistry R))
    (hr : CX_RH) (hm : CX_M149) (ht : A.Rate87) :
    URH.Canonical R :=
  native_of_87 red an hr (dirichlet_of_machine hm) ht

/-- The outstanding assertion for the given test family. -/
def WX01 (T : Tests D I) : Prop := CX_RH → CX_M149 → T.CX_M149_TRANSFER

theorem wx01_iff_rate (an : A.Analysis (ofRegistry R))
    (recov : A.Recovery (ofRegistry R)) :
    WX01 A ↔ (CX_RH → CX_M149 → A.Rate87) :=
  ⟨fun h hr hm => Tests.rate_of_transfer (h hr hm),
    fun h hr hm => (Tests.budget_iff_rate an recov).mpr (h hr hm)⟩

end UniversalRHTransfer
end

/-! Revised interface to the literal blank-tape machine. -/
noncomputable section
namespace UniversalRHTransfer
variable {D I Row : Type*} {R : URH.Registry D} {A : Tests D I}

theorem URH_FROM_M149_176 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis176 (ofRegistry R))
    (hr : CX_RH) (hm : CX_M149) (ht : R2.CX_M149_TRANSFER A) :
    URH.Canonical R :=
  native_of_176 red an hr (dirichlet_of_machine hm) ht

theorem URH_FROM_M149_181 {data : Cuspidal181.Data Row} {d4 : I → Prop} {cusp : Row → D}
    (red : A.RegistryReduction (ofRegistry R)) (an : A.Analysis176 (ofRegistry R))
    (sec : A.Sectors181 (ofRegistry R) data d4 cusp)
    (hr : CX_RH) (hm : CX_M149) (ht : A.Split181 data d4) : URH.Canonical R :=
  native_of_181 red an sec hr (dirichlet_of_machine hm) ht

namespace R2

/-- WX01 at the arithmetic boundary, with the two source laws as premises. -/
def WX01 (T : Tests D I) : Prop := CX_RH → CX_M149 → CX_M149_TRANSFER T

theorem wx01_iff_r1 (an : A.Analysis176 (ofRegistry R)) (old : A.Analysis (ofRegistry R))
    (recov : A.ClearingRecovery176 (ofRegistry R)) :
    WX01 A ↔ UniversalRHTransfer.WX01 A :=
  ⟨fun h hr hm => (Tests.transfer176_iff_budget an old recov).mp (h hr hm),
   fun h hr hm => (Tests.transfer176_iff_budget an old recov).mpr (h hr hm)⟩

theorem wx01_iff_181 {data : Cuspidal181.Data Row} {d4 : I → Prop} {cusp : Row → D}
    (red : A.RegistryReduction (ofRegistry R)) (an : A.Analysis176 (ofRegistry R))
    (recov : A.ClearingRecovery176 (ofRegistry R))
    (sec : A.Sectors181 (ofRegistry R) data d4 cusp) :
    WX01 A ↔ (CX_RH → CX_M149 → A.Split181 data d4) := by
  have he (hr : CX_RH) (hm : CX_M149) :=
    Tests.transfer176_iff_181 red an recov sec hr (dirichlet_of_machine hm)
  exact ⟨fun h hr hm => (he hr hm).mp (h hr hm),fun h hr hm => (he hr hm).mpr (h hr hm)⟩

/-- The reverse direction of (180) requires source extraction from
the canonical registry. A generic registry need not contain the source rows. -/
theorem iff_180 (red : A.RegistryReduction (ofRegistry R))
    (an : A.Analysis176 (ofRegistry R)) (recov : A.ClearingRecovery176 (ofRegistry R))
    (sources : URH.Canonical R → CX_RH ∧ CX_M149) :
    (CX_RH ∧ CX_M149) ∧ CX_M149_TRANSFER A ↔ URH.Canonical R :=
  ⟨fun h => URH_FROM_M149_176 red an h.1.1 h.1.2 h.2,
   fun h => ⟨sources h, Tests.transfer176_of_canonical recov ((native_iff R).mpr h)⟩⟩

end R2
end UniversalRHTransfer
end

/-! One arithmetic obligation attached to the original machine. -/
noncomputable section
namespace UniversalRHTransfer
variable {D I Row : Type*} {R : URH.Registry D} {T : TaylorRows D I}

theorem URH_FROM_M149_RATIONAL (red : T.toTests.RegistryReduction (ofRegistry R))
    (an : T.toTests.Analysis176 (ofRegistry R))
    (hr : CX_RH) (hm : CX_M149) (ht : R3.CX_M149_TRANSFER T) :
    URH.Canonical R :=
  native_of_rational176 red an hr (dirichlet_of_machine hm) ht

namespace R3

def WX01 (U : TaylorRows D I) : Prop := CX_RH → CX_M149 → CX_M149_TRANSFER U

/-- This comparison needs neither a registry nor an analytic attachment. -/
theorem wx01_iff_r2 (U : TaylorRows D I) :
    WX01 U ↔ R2.WX01 U.toTests :=
  ⟨fun h hr hm => (cx_iff_r2 U).mp (h hr hm),
   fun h hr hm => (cx_iff_r2 U).mpr (h hr hm)⟩

theorem wx01_iff_no_failures (U : TaylorRows D I) :
    WX01 U ↔ (CX_RH → CX_M149 →
      ¬ ∃ i y, ∀ L, Allowed L → ∀ N : ℕ, ∃ k ≥ N,
        Rational176.Fail (U.tables i y L) k) := by
  constructor
  · intro h hr hm bad
    exact (U.not_rationalTransfer_iff.mpr bad) (h hr hm)
  · intro h hr hm
    by_contra ht
    exact h hr hm (U.not_rationalTransfer_iff.mp ht)

theorem wx01_iff_arithmeticSplit {data : Cuspidal181.Data Row} {d4 : I → Prop} {cusp : Row → D}
    (red : T.toTests.RegistryReduction (ofRegistry R)) (an : T.toTests.Analysis176 (ofRegistry R))
    (recov : T.toTests.ClearingRecovery176 (ofRegistry R))
    (sec : T.toTests.Sectors181 (ofRegistry R) data d4 cusp) :
    WX01 T ↔ (CX_RH → CX_M149 → T.ArithmeticSplit data d4) := by
  have he := (wx01_iff_r2 T).trans (R2.wx01_iff_181 red an recov sec)
  exact he.trans
    ⟨fun h hr hm => (T.arithmeticSplit_iff data d4).mpr (h hr hm),
     fun h hr hm => (T.arithmeticSplit_iff data d4).mp (h hr hm)⟩

theorem iff_180 (red : T.toTests.RegistryReduction (ofRegistry R))
    (an : T.toTests.Analysis176 (ofRegistry R))
    (recov : T.toTests.ClearingRecovery176 (ofRegistry R))
    (sources : URH.Canonical R → CX_RH ∧ CX_M149) :
    (CX_RH ∧ CX_M149) ∧ CX_M149_TRANSFER T ↔ URH.Canonical R :=
  (and_congr Iff.rfl (cx_iff_r2 T)).trans (R2.iff_180 red an recov sources)

end R3
end UniversalRHTransfer
end
