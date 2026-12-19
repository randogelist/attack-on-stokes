import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXProduct
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXEnergy
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHLogSpine

/-!
# Right-hand marks and prime energy on the selected family

The one-sided argument uses only the atom and support clauses for reflection.
No functional equation is assumed for the auxiliary prime model.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure

variable {Z : ℂ → Prop} {B R A : ℕ → ℝ}

/-- The right-hand abscissa, even when the given mark is on the left.
No equality of the two imaginary parts is asserted. -/
theorem AxisReadout.right_mark (W : AxisReadout Z B R A)
    {s : ℂ} (hs : Z s) (hne : s.re ≠ 1/2) :
    ∃ t : ℂ, Z t ∧ t.re - 1/2 = |s.re - 1/2| := by
  obtain ⟨y, hm⟩ := W.atom s hs hne
  let p : ℝ × ℝ := (|s.re - 1/2|, y)
  have hp : ∃ t : ℂ, Z t ∧ p.1 = t.re - 1/2 := by
    by_contra hn
    have hz : W.divisor {p} = 0 := by
      apply measure_mono_null _ (ae_iff.mp W.support)
      exact Set.singleton_subset_iff.mpr hn
    change 1 ≤ W.divisor.real {p} at hm
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hm
    exact (not_le_of_gt zero_lt_one) hm
  obtain ⟨t, ht, he⟩ := hp
  exact ⟨t, ht, he.symm⟩

theorem AxisReadout.iff_no_right (W : AxisReadout Z B R A) :
    (∀ s, Z s → s.re = (1:ℝ)/2) ↔
      ∀ s, Z s → ¬ (1:ℝ)/2 < s.re := by
  constructor
  · intro h s hs
    exact (h s hs).le.not_gt
  · intro h s hs
    by_contra hn
    obtain ⟨t, ht, he⟩ := W.right_mark hs hn
    apply h t ht
    apply sub_pos.mp
    rw [he]
    exact abs_pos.mpr (sub_ne_zero.mpr hn)

theorem AxisReadout.sparse_iff_no_right (W : AxisReadout Z B R A) :
    (∀ J : ℕ, ∃ j ≥ J, B j * (R j - A j) ≤ 1) ↔
      ∀ s, Z s → ¬ (1:ℝ)/2 < s.re := by
  simpa only [frequently_atTop] using W.iff_sparse.symm.trans W.iff_no_right

/-- Only right-hand marks have to transfer. Match the abscissa, without
requiring an object-level embedding or matching the imaginary coordinate. -/
def RightMarkTransfer (Z : ℂ → Prop) (T : AutomorphicData) : Prop :=
  ∀ s : ℂ, Z s → 1/2 < s.re → ∃ d : T.Datum, ∃ t : ℂ,
    NontrivialZero T d t ∧ s.re = t.re

theorem AxisReadout.sparse_of_logEnergy (W : AxisReadout Z B R A)
    {T : AutomorphicData} (transfer : RightMarkTransfer Z T)
    (P : PrimeCayleyContinuationInputs T)
    (energy : ∀ d, LogEnergy (finitePrimeLaguerre T d)) :
    ∀ J : ℕ, ∃ j ≥ J, B j * (R j - A j) ≤ 1 := by
  apply W.sparse_iff_no_right.mpr
  intro s hs hp
  obtain ⟨d, t, ht, he⟩ := transfer s hs hp
  exact rightZeroFree_of_logEnergy T P energy d t ht (he ▸ hp)

/-- For a strip family whose values are those of the arithmetic model, even
right-hand transport is automatic. No inverse map on objects is needed. -/
theorem rightTransferOfStrip {H : StripLFamily} {T : AutomorphicData}
    (encode : H.Object → T.Datum)
    (matchL : ∀ L ρ, InCriticalStrip ρ → T.standardL (encode L) ρ = H.value L ρ)
    (L : H.Object) : RightMarkTransfer (H.marked.nontrivialZero L) T := by
  intro s hs _
  change InCriticalStrip s ∧ H.value L s = 0 at hs
  exact ⟨encode L, s, ⟨hs.1.1, hs.1.2, (matchL L s hs.1).trans hs.2⟩, rfl⟩

section Selected

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.Object → ℕ → ℝ}

theorem selected_iff_no_right (C : DownwardProviders selectedFamilies)
    (G : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (M : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m)) :
    UNIVERSAL_RH selectedUniversal ↔
      (∀ g s, selectedFamilies.grand.nontrivialZero g s → ¬ (1:ℝ)/2 < s.re) ∧
      (∀ m s, selectedFamilies.motivic.marked.nontrivialZero m s → ¬ (1:ℝ)/2 < s.re) :=
  (selected_iff_sparse_budgets C G M).trans
    (and_congr (forall_congr' fun g => (G g).sparse_iff_no_right)
      (forall_congr' fun m => (M m).sparse_iff_no_right))

/-- The arithmetic models and logarithmic bounds may differ between sectors. -/
theorem selected_urh_of_logEnergy (C : DownwardProviders selectedFamilies)
    (G : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (M : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    {S T : AutomorphicData}
    (gmatch : ∀ g, RightMarkTransfer (selectedFamilies.grand.nontrivialZero g) S)
    (mmatch : ∀ m, RightMarkTransfer (selectedFamilies.motivic.marked.nontrivialZero m) T)
    (gp : PrimeCayleyContinuationInputs S) (mp : PrimeCayleyContinuationInputs T)
    (ge : ∀ d, LogEnergy (finitePrimeLaguerre S d))
    (me : ∀ d, LogEnergy (finitePrimeLaguerre T d)) :
    UNIVERSAL_RH selectedUniversal :=
  (selected_iff_sparse_budgets C G M).mpr
    ⟨fun g => (G g).sparse_of_logEnergy (gmatch g) gp ge,
     fun m => (M m).sparse_of_logEnergy (mmatch m) mp me⟩

end Selected

#print axioms AxisReadout.right_mark
#print axioms AxisReadout.iff_no_right
#print axioms AxisReadout.sparse_iff_no_right
#print axioms AxisReadout.sparse_of_logEnergy
#print axioms rightTransferOfStrip
#print axioms selected_iff_no_right
#print axioms selected_urh_of_logEnergy

end Secondgen.Admission.OddURH

end
