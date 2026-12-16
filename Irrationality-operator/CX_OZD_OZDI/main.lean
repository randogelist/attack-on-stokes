import CX_OZD_OZDI.Spine.OrdinaryAdapter
import CX_OZD_OZDI.Spine.Kernel
import Mathlib.NumberTheory.LSeries.RiemannZeta
noncomputable section
namespace CX_OZD_OZDI
def jet (i : ℕ × ℕ) : ℂ :=
  iteratedDeriv i.2 riemannZeta (2 * (i.1 : ℂ) + 3)
def OZDI : Prop := AlgebraicIndependent ℚ jet
abbrev Kodd := IntermediateField.adjoin ℚ (Set.range jet)
def fieldJet (i : ℕ × ℕ) : Kodd :=
  ⟨jet i, IntermediateField.subset_adjoin (Set.mem_range_self i)⟩
def CX_ODD_ZETA_DERIVATION : Prop :=
  ∃ δ : Derivation ℚ Kodd Kodd,
    ∀ i : ℕ × ℕ, δ (fieldJet i) = fieldJet (i.1, i.2 + 1)
-- Frozen target; not asserted as a theorem until analytic and derivation adapters close.
def Target : Prop := CX_ODD_ZETA_DERIVATION ↔ OZDI
end CX_OZD_OZDI
