import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXTrivial

/-!
# Minimal reflection and arithmetic exclusion

A single marked abscissa on the right suffices for each left mark. This
permits the arithmetic argument even when the divisor has not been built.
The logical examples at the end concern the abstract family types only.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure

/-- A left-hand mark has a mark with the reflected real part, on the same object. -/
def ReflectLeft (Z : ℂ → Prop) : Prop :=
  ∀ s : ℂ, Z s → s.re < 1/2 → ∃ t : ℂ, Z t ∧ t.re = 1 - s.re

variable {Z : ℂ → Prop} {B R A : ℕ → ℝ}

theorem AxisReadout.reflectLeft (W : AxisReadout Z B R A) : ReflectLeft Z := by
  intro s hs hl
  obtain ⟨t, ht, he⟩ := W.right_mark hs hl.ne
  rw [abs_of_neg (sub_neg.mpr hl)] at he
  exact ⟨t, ht, by linarith⟩

theorem ReflectLeft.iff_no_right (h : ReflectLeft Z) :
    (∀ s, Z s → s.re = (1:ℝ)/2) ↔ ∀ s, Z s → ¬ (1:ℝ)/2 < s.re := by
  constructor
  · exact fun line s hs => (line s hs).le.not_gt
  · intro no s hs
    apply le_antisymm (le_of_not_gt (no s hs))
    by_contra! hl
    obtain ⟨t, ht, he⟩ := h s hs hl
    apply no t ht
    linarith

/-- Discharge the residual Dirichlet sector first. Sparse agreement, mass or
uniform-panel certificates all enter through AfterRemoval.right. -/
theorem ReflectLeft.line_of_removal (h : ReflectLeft Z) {F : ℂ → ℂ}
    (reg : RegularRight F) (rem : AfterRemoval F)
    (read : ∀ s : ℂ, Z s → 1/2 < s.re → s ≠ 1 ∧ F s = 0) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  apply h.iff_no_right.mpr
  intro s hs hr
  obtain ⟨hn, hz⟩ := read s hs hr
  exact rem.right reg hr hn hz

theorem ReflectLeft.line_of_energy (h : ReflectLeft Z) {T : AutomorphicData}
    (transfer : RightMarkTransfer Z T) (P : PrimeCayleyContinuationInputs T)
    (energy : ∀ d, LogEnergy (finitePrimeLaguerre T d)) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  apply h.iff_no_right.mpr
  intro s hs hr
  obtain ⟨d, t, ht, he⟩ := transfer s hs hr
  exact rightZeroFree_of_logEnergy T P energy d t ht (he ▸ hr)

/-- Only indices not covered by the existing Dirichlet or residual tests
need a logarithmic energy bound. -/
def RemainingEnergy (T : AutomorphicData) : Prop :=
  ∀ d : T.Datum, ¬ (RegularRight (T.standardL d) ∧ AfterRemoval (T.standardL d)) →
    LogEnergy (finitePrimeLaguerre T d)

theorem rightZeroFree_of_remaining {T : AutomorphicData}
    (P : PrimeCayleyContinuationInputs T) (E : RemainingEnergy T) : RightZeroFree T := by
  intro d
  by_cases hd : RegularRight (T.standardL d) ∧ AfterRemoval (T.standardL d)
  · intro s hs hp
    exact hd.2.right hd.1 hp (strip_avoids_pole ⟨hs.1, hs.2.1⟩) hs.2.2
  · have hs := (GrandRHNativeCircle.weightedL2_iff_subexponential _).mp
      ((weightedL2_iff_logEnergy _).mpr (E d hd))
    exact rightZeroFreeAt_of_taylorBound T d P.taylorObstruction
      (subexponential_transfer (boundedDifference_of_exponentialTail T P.exponentialTail d) hs)

theorem ReflectLeft.line_of_remaining (h : ReflectLeft Z) {T : AutomorphicData}
    (transfer : RightMarkTransfer Z T) (P : PrimeCayleyContinuationInputs T)
    (E : RemainingEnergy T) : ∀ s, Z s → s.re = (1:ℝ)/2 := by
  apply h.iff_no_right.mpr
  intro s hs hr
  obtain ⟨d, t, ht, he⟩ := transfer s hs hr
  exact rightZeroFree_of_remaining P E d t ht (he ▸ hr)

/-- Direct implication to selected URH. The two full readouts can be replaced
by left-to-right reflection. No identification between the two sectors is used. -/
theorem selected_urh_of_remaining (C : DownwardProviders selectedFamilies)
    (G : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (M : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    {S T : AutomorphicData}
    (gmatch : ∀ g, RightMarkTransfer (selectedFamilies.grand.nontrivialZero g) S)
    (mmatch : ∀ m, RightMarkTransfer (selectedFamilies.motivic.marked.nontrivialZero m) T)
    (gp : PrimeCayleyContinuationInputs S) (mp : PrimeCayleyContinuationInputs T)
    (ge : RemainingEnergy S) (me : RemainingEnergy T) :
    UNIVERSAL_RH selectedUniversal :=
  (selected_iff_grand_motivic C).mpr
    ⟨fun g => (G g).line_of_remaining (gmatch g) gp ge,
     fun m => (M m).line_of_remaining (mmatch m) mp me⟩

/-- On a represented sector made of signed character products, the existing
compact GRH theorem already discharges the whole sparse bound. -/
theorem sparse_of_characterProduct {D : ℂ → ℂ}
    (W : AxisReadout Z B R A) (hD : DirichletPart D)
    (read : ∀ s : ℂ, Z s → 1/2 < s.re → s ≠ 1 ∧ D s = 0) :
    ∀ J : ℕ, ∃ j ≥ J, B j * (R j - A j) ≤ 1 := by
  apply W.sparse_iff_no_right.mpr
  exact W.iff_no_right.mp
    (W.reflectLeft.line_of_removal hD.rightData hD.afterRemoval read)

theorem CenteredDivisor.reflectLeft (D : CenteredDivisor Z) : ReflectLeft Z := by
  intro s hs _
  obtain ⟨t, ht, he⟩ := D.no_extra_zeros _ (D.reflected_zero _ (D.zero_readout s hs))
  have hr : -(s.re - 1/2) = t.re - 1/2 := congrArg Complex.re he
  exact ⟨t, ht, by linarith⟩

open LanglandsAssembly.PoissonLelongTopLevel

/-- Connect all the arithmetic constructions to the selected root.
The Grand completion is shared by the Hecke cover and Grand reflection.
Only nontrivial product cases need input. No full-resolvent decomposition
or comparison between the Grand and motivic sectors is needed. -/
theorem selected_urh_of_residual_products
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (matchL : ∀ L : selectedFamilies.hecke.Object, ∃ g : selectedFamilies.grand.Datum,
      ∀ ρ : ℂ, InCriticalStrip ρ → ∃ u : ℂ,
        (G.data g).F (PoissonLelong.center ρ) = u * selectedFamilies.hecke.value L ρ)
    (triv : TrivialHeckeValues selectedFamilies.hecke)
    (res : ResidualProducts selectedFamilies.finiteHecke)
    (M : ∀ m, ReflectLeft (selectedFamilies.motivic.marked.nontrivialZero m))
    {S T : AutomorphicData}
    (gmatch : ∀ g, RightMarkTransfer (selectedFamilies.grand.nontrivialZero g) S)
    (encode : selectedFamilies.motivic.Object → T.Datum)
    (mmatch : ∀ m ρ, InCriticalStrip ρ →
      T.standardL (encode m) ρ = selectedFamilies.motivic.value m ρ)
    (gp : PrimeCayleyContinuationInputs S) (mp : PrimeCayleyContinuationInputs T)
    (ge : RemainingEnergy S) (me : RemainingEnergy T) :
    UNIVERSAL_RH selectedUniversal := by
  obtain ⟨P, _⟩ := (literalProduct_iff_residual _).mpr res
  let C : DownwardProviders selectedFamilies :=
    ⟨heckeCoverOfCompletion G matchL, literalCoverOfTrivialValues triv, P⟩
  exact selected_urh_of_remaining C (fun g => (divisorOfPLSI G g).reflectLeft)
    M gmatch (rightTransferOfStrip (H := selectedFamilies.motivic) encode mmatch) gp mp ge me

#print axioms CenteredDivisor.reflectLeft
#print axioms selected_urh_of_residual_products

namespace Scope

/-- A legal strip family with a single left-hand mark. This tests the interface
and does not purport to represent any motivic L-function. -/
def leftFamily : StripLFamily where
  Object := Unit
  value := fun _ s => s - 1/4
  holomorphic := fun _ => differentiableOn_id.sub (differentiableOn_const _)
  nonzero := by
    intro _
    refine ⟨(1:ℂ)/2, ?_, ?_⟩ <;> norm_num [InCriticalStrip]

theorem left_mark : leftFamily.marked.nontrivialZero () ((1:ℂ)/4) := by
  change InCriticalStrip ((1:ℂ)/4) ∧ (1:ℂ)/4 - 1/4 = 0
  norm_num [InCriticalStrip]

theorem left_not_reflected : ¬ ReflectLeft (leftFamily.marked.nontrivialZero ()) := by
  intro h
  obtain ⟨t, ht, he⟩ := h _ left_mark (by norm_num)
  change InCriticalStrip t ∧ t - 1/4 = 0 at ht
  rw [sub_eq_zero.mp ht.2] at he
  norm_num at he

theorem left_no_readout (b f a : ℕ → ℝ) :
    ¬ Nonempty (AxisReadout (leftFamily.marked.nontrivialZero ()) b f a) := by
  rintro ⟨W⟩
  exact left_not_reflected W.reflectLeft

/-- With the same first three inputs and the same Grand data one can still
change the abstract motivic family to one on which universal RH fails. -/
theorem coverage_insufficient {F : RHFamilyData} (C : DownwardProviders F) :
    ∃ F' : RHFamilyData, F'.grand = F.grand ∧ Nonempty (DownwardProviders F') ∧
      ¬ UNIVERSAL_RH (canonicalFamily F') := by
  let F' : RHFamilyData := { F with motivic := leftFamily }
  let C' : DownwardProviders F' := ⟨C.hecke, C.dedekind, C.classField⟩
  refine ⟨F', rfl, ⟨C'⟩, ?_⟩
  intro hu
  have hm : UNIVERSAL_RH leftFamily.marked := ((canonical_iff_grand_motivic F' C').mp hu).2
  have e := hm () _ left_mark
  norm_num at e

/-- The same obstruction occurs in the Grand type, where the marked predicate
is arbitrary. The two statistics play no role in this logical example. -/
def leftGrand : LanglandsFamily where
  Datum := Unit
  nontrivialZero := leftFamily.marked.nontrivialZero
  primeStatistic := fun _ _ _ => 0
  zeroStatistic := fun _ _ => 0

theorem grand_no_readout (b f a : ℕ → ℝ) :
    ¬ Nonempty (AxisReadout (leftGrand.nontrivialZero ()) b f a) :=
  left_no_readout b f a

end Scope

#print axioms AxisReadout.reflectLeft
#print axioms ReflectLeft.iff_no_right
#print axioms ReflectLeft.line_of_removal
#print axioms ReflectLeft.line_of_energy
#print axioms rightZeroFree_of_remaining
#print axioms ReflectLeft.line_of_remaining
#print axioms selected_urh_of_remaining
#print axioms sparse_of_characterProduct
#print axioms Scope.left_no_readout
#print axioms Scope.coverage_insufficient
#print axioms Scope.grand_no_readout

end Secondgen.Admission.OddURH

end
