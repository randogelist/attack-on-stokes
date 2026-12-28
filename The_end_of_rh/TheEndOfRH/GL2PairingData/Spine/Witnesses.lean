import TheEndOfRH.GL2PairingData.Spine.Classes

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter
open scoped Topology Classical

variable {V : Type*} {A : Type*} {B : Type*} {d : ℕ} {R : Places V} {S : Signs V d}
  {x y t : V × ℕ → ℝ} {s : Prop} {L : Lifts A B}

def FiniteTests (R : Places V) (S : Signs V d) (x y : V × ℕ → ℝ) : Prop :=
  Witness R S x ∧ Witness R S y ∧
    ∃ v, (R.q v).Prime ∧ x (v,0) ≠ y (v,0)

theorem Witness.excludes (w : Witness R S t) : ¬ Exceptional S t := by
  obtain ⟨B,hB,_,good,detect⟩ := w
  rintro (⟨c,hc,hz⟩ | hsmall)
  · obtain ⟨v,hv,he⟩ := detect c hc
    exact (inJ_excludes (good v hv).2).1 (hz (v,0) he)
  · obtain ⟨v,hv⟩ := hB
    exact no_j_of_small (hsmall v) (good v hv).2

theorem FiniteTests.eligible (w : FiniteTests R S x y)
    (F : Comparison S x y L) : L.Eligible := by
  obtain ⟨hl,hr,v,_,hne⟩ := w
  refine ⟨Classical.byContradiction (fun h => hl.excludes (F.left h)),
    Classical.byContradiction (fun h => hr.excludes (F.right h)),?_⟩
  intro e
  exact hne (congrFun (F.adjoint e) (v,0))

/-- The lower estimate for existence needs neither fourth-lift equality
nor the sharp mismatch certificate. -/
theorem weak_point (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    28 * (a-b)^2 - (a^4+b^4) ≤ 196 * mismatch a b := by
  have fourth_le : (a-b)^4 ≤ a^4+b^4 := by
    rcases le_total a b with h | h
    · have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self b ha) 4
      have h₂ : (a-b)^4 = (b-a)^4 := by ring
      exact h₂.le.trans (h₁.trans (le_add_of_nonneg_left (by positivity)))
    · have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self a hb) 4
      exact h₁.trans (le_add_of_nonneg_right (by positivity))
  by_cases e : a = b
  · rw [mismatch,if_pos e,e]
    nlinarith [show 0 ≤ b^4 by positivity]
  · rw [mismatch,if_neg e]
    nlinarith only [fourth_le,sq_nonneg ((a-b)^2 - 14)]

theorem weak_lower (p : Pattern d) (G : GramAt R.mean x y s)
    (H : GramAt (S.restrictMean p R.mean) x y s) (pb : R.PowerBound)
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) :
    (1:ℝ)/7 ≤ liminf (relative R S p true 0 1 (disc x y)) atTop := by
  have I := H.interval (a := 0) (b := 1) le_rfl zero_lt_one
  have f := (marginal_left I).powers.2.2.2
  have g := (marginal_right I).powers.2.2.2
  apply classLower R S p true G H pb le_rfl zero_lt_one (mismatch_unit x y)
  exact certificate (interval_mask_positive R S p zero_lt_one)
    ((I.square.scale 28).sub (f.add g)) (k := 196) (by norm_num) (by norm_num)
    (fun i => weak_point _ _ (nx i) (ny i))

theorem BX08 (F : Comparison S x y L) (E : EulerInputs R S x y L)
    (pb : R.PowerBound) (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) :
    (∃ flag : Prop, PD R x y flag) ↔ FiniteTests R S x y := by
  constructor
  · rintro ⟨flag,h⟩
    have G := h.gram
    have he := eligible_of_gram F E pb nx ny G
    have H := BX07 E he G
    have hi (p : Pattern d) := (H p).interval (a := 0) (b := 1) le_rfl zero_lt_one
    refine ⟨finite_side G H pb nx (fun p => marginal_left (hi p)),
      finite_side G H pb ny (fun p => marginal_right (hi p)),?_⟩
    let p : Pattern d := fun _ => false
    obtain ⟨v,hq,hv,_⟩ := extract_prime p (by norm_num : (0:ℝ) < 1/7)
      (weak_lower p G (H p) pb nx ny)
    refine ⟨v,hq,?_⟩
    intro e
    exact hv (by simp [disc,mismatch,e])
  · intro w
    exact ⟨L.Same,construct F E (w.eligible F) Iff.rfl⟩

end GL2PairingData
end
