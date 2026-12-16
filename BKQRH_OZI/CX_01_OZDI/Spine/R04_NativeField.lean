import CX_01_OZDI.Spine.R03_FractionCarrier

noncomputable section
namespace CX01OZDI

abbrev Kodd := IntermediateField.adjoin ℚ (Set.range OZDI.jet)

theorem jet_mem_Kodd (i : Index) : OZDI.jet i ∈ Kodd :=
  IntermediateField.subset_adjoin ℚ (Set.mem_range_self i)

def nativeJet (i : Index) : Kodd := ⟨OZDI.jet i, jet_mem_Kodd i⟩

def nativeEval : Poly →ₐ[ℚ] Kodd := MvPolynomial.aeval nativeJet

theorem nativeEval_coe (p : Poly) : (nativeEval p : ℂ) = evalP p := by
  have h : Kodd.val.comp nativeEval = evalP := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    change ((MvPolynomial.aeval nativeJet (MvPolynomial.X i) : Kodd) : ℂ) = evalP (MvPolynomial.X i)
    simp [evalP, nativeJet]
  exact DFunLike.congr_fun h p

theorem eval_mem_Kodd (p : Poly) : evalP p ∈ Kodd := by
  rw [← nativeEval_coe]
  exact (nativeEval p).property

theorem fraction_mem_Kodd (p q : Poly) : fractionValue p q ∈ Kodd := by
  exact Kodd.div_mem (eval_mem_Kodd p) (eval_mem_Kodd q)

def fractionToNative (v : FractionCarrier) : Kodd := by
  refine ⟨v.val, ?_⟩
  obtain ⟨p,q,hq,he⟩ := v.property
  rw [← he]
  exact fraction_mem_Kodd p q

theorem fractionToNative_injective : Function.Injective fractionToNative := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun z : Kodd => (z : ℂ)) h

-- The opposite inclusion will follow by packaging fractions as an
-- IntermediateField and applying IntermediateField.adjoin_le_iff.
-- No surjectivity assumption is introduced here.
end CX01OZDI
