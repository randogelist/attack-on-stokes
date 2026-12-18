import FDSN_OZDI_TRANSFER.PreLean.AX_main
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-!
# OZDI analytical-arithmetic closure — corrected parent checkpoint

The target is the RH/cofinal-QQRH implication to the canonical
P-functional annihilation property. The pinned RemoteQQRH source proves
that classical RH is equivalent to cofinal slope QQRH, so cofinality is
a derived arithmetic representation, not an independent CX.

The already assembled natural-index structural theorem
OZDI.Statement ↔ FunctionalAnnihilation is the downstream receiver.

The FDSP2 twisted-prime-row and AHVR moment experiments remain separate
research adapters. They are not required by this parent checkpoint.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure

open CX01OZDI
open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX

/-- The selected framework input contains literal RH and the finite
arithmetic source package. Cofinal QQRH is deliberately not stored as
an independent field. -/
structure Inputs where
  classicalRH : _root_.RiemannHypothesis
  finiteArithmetic : FiniteArithmeticAX

/-- The selected input package. Its only conjectural field is RH. -/
def selected : Inputs where
  classicalRH := cx_classicalRH
  finiteArithmetic := finiteArithmeticAX_available

/-- Cofinal QQRH is recovered from the exact pinned equivalence. -/
theorem cofinalQQRH_from_RH (I : Inputs) : CofinalQQRH :=
  cofinalQQRH_of_RH I.classicalRH

/-- Concrete unbounded slope sequence selected from the RH field
of the current framework input. -/
noncomputable def cofinalQQRHSlope (I : Inputs) (n : ℕ) : ℝ :=
  Classical.choose
    (cofinalQQRH_from_RH I ((n : ℝ) + 1) (by positivity))

/-- Each selected slope is at least n+1 and carries its exact QQRH
zero-exclusion certificate. -/
theorem cofinalQQRHSlope_spec (I : Inputs) (n : ℕ) :
    (n : ℝ) + 1 ≤ cofinalQQRHSlope I n ∧
      QQRHAt (cofinalQQRHSlope I n) :=
  Classical.choose_spec
    (cofinalQQRH_from_RH I ((n : ℝ) + 1) (by positivity))

/-- The sole parent analytical-arithmetic obligation:
classical RH, together with its cofinal-QQRH representation, implies
annihilation by the canonical P-functional for every numerical relation. -/
def RHQQRHToPFA : Prop :=
  ∀ I : Inputs,
    I.classicalRH →
    CofinalQQRH →
    I.finiteArithmetic →
    FunctionalAnnihilation

/-- The equivalent one-interface provider. Since cofinal QQRH is
equivalent to RH, explicitly passing it does not strengthen the
relation-sensitive RH-to-PFA obligation. -/
def RHToPFA : Prop :=
  ∀ I : Inputs, I.classicalRH → I.finiteArithmetic → FunctionalAnnihilation

theorem RHQQRHToPFA_iff_RHToPFA :
    RHQQRHToPFA ↔ RHToPFA := by
  constructor
  · intro h I hRH
    exact h I hRH I.finiteArithmetic (cofinalQQRH_of_RH hRH) I.finiteArithmetic
  · intro h I hRH hCofinal
    exact h I hRH

/-- The corresponding conditional numerical endpoint. -/
def RHToOZDI : Prop :=
  ∀ I : Inputs, I.classicalRH → _root_.OZDI.Statement

/-- By the already assembled structural equivalence, RH-to-PFA and
RH-to-OZDI are exactly equivalent targets. -/
theorem RHToPFA_iff_RHToOZDI :
    RHToPFA ↔ RHToOZDI := by
  constructor
  · intro h I hRH
    exact (FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation).2
      (h I hRH (cofinalQQRH_of_RH hRH) I.finiteArithmetic)
  · intro h I hRH
    exact (FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation).1
      (h I hRH I.finiteArithmetic)

/-- Main parent checkpoint. -/
abbrev OZDI_ANALYTICAL_ARITHMETIC_CLOSURE : Prop := RHQQRHToPFA

/-- The conditional OZDI receiver uses the existing natural-index
structural equivalence. No FDSP2 prime restriction is needed. -/
theorem ozdi_of_analytical_arithmetic_closure
    (hClosure : OZDI_ANALYTICAL_ARITHMETIC_CLOSURE)
    (I : Inputs) :
    _root_.OZDI.Statement :=
  (FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation).2
    (hClosure I I.classicalRH (cofinalQQRH_from_RH I) I.finiteArithmetic)

/-- Explicit two-interface form, retaining RH and cofinal QQRH in the
theorem signature while making their dependency relation visible. -/
theorem ozdi_of_RH_and_cofinalQQRH
    (I : Inputs)
    (hRH : I.classicalRH)
    (hCofinal : CofinalQQRH)
    (hFinite : I.finiteArithmetic)
    (hTransfer : RHQQRHToPFA) :
    _root_.OZDI.Statement :=
  (FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation).2
    (hTransfer I hRH hCofinal hFinite)

/-- The selected finite-slope arithmetic package is available
independently of the open RH-to-PFA theorem. -/
theorem finite_arithmetic_inputs_available :
    FiniteArithmeticAX :=
  finiteArithmeticAX_available

#check Inputs
#check selected
#check cofinalQQRH_from_RH
#check cofinalQQRHSlope_spec
#check RHQQRHToPFA
#check RHToPFA
#check RHQQRHToPFA_iff_RHToPFA
#check RHToOZDI
#check RHToPFA_iff_RHToOZDI
#check OZDI_ANALYTICAL_ARITHMETIC_CLOSURE
#check ozdi_of_analytical_arithmetic_closure
#check ozdi_of_RH_and_cofinalQQRH
#check finite_arithmetic_inputs_available

#print axioms cofinalQQRH_from_RH
#print axioms RHQQRHToPFA_iff_RHToPFA
#print axioms RHToPFA_iff_RHToOZDI
#print axioms cofinalQQRHSlope_spec
#print axioms finite_arithmetic_inputs_available
#print axioms ozdi_of_analytical_arithmetic_closure
#print axioms ozdi_of_RH_and_cofinalQQRH

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure
