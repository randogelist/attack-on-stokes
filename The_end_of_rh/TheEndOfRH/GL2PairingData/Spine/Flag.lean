import TheEndOfRH.GL2PairingData.Spine.Witnesses

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter
open scoped Topology Classical

variable {V : Type*} {A : Type*} {B : Type*} {d : ℕ} {R : Places V} {S : Signs V d}
  {x y t : V × ℕ → ℝ} {s : Prop} {L : Lifts A B}

def FirstAgree (x y : V × ℕ → ℝ) : Prop :=
  ∀ v, fourth (x (v,0)) = fourth (y (v,0))

def smallGap (x y : V × ℕ → ℝ) (i : V × ℕ) : ℝ :=
  (fourth (x i) - fourth (y i))^2 / 100

theorem flag_of_first (G : GramAt R.mean x y s) (pb : R.PowerBound)
    (h : FirstAgree x y) (hu : InUnit (smallGap x y)) : s := by
  by_contra hn
  have H := G.interval (α := 0) (β := 1) le_rfl zero_lt_one
  have m : Moment (intervalMean R.mean 0 1) (smallGap x y) (1/50) := by
    apply ((((H.entry .w .w).add (H.entry .z .z)).sub
      ((H.entry .w .z).scale 2)).scale (1/100)).changeRow
    · intro i
      simp only [row,smallGap]
      ring
    · have hwz : Label.w ≠ Label.z := by decide
      norm_num [target, coincide, hn, hwz]
  have z (v : V) (_ : (R.q v).Prime) : smallGap x y (v,0) = 0 := by
    simp [smallGap,h v]
  have err := R.count_error le_rfl zero_lt_one
    (R.counts_of_tail G le_rfl zero_lt_one (pb.tail le_rfl zero_lt_one))
    H.unitMass true _ hu
  have hz (X : ℝ) : R.proportion true 0 1 (smallGap x y) X = 0 :=
    vanish_counts z 0 1 X
  have m₀ : Moment (intervalMean R.mean 0 1) (smallGap x y) 0 := by
    unfold Moment
    simpa only [hz,zero_sub,neg_neg,neg_zero] using err.neg
  have e : (1:ℝ)/50 = 0 := tendsto_nhds_unique m m₀
  norm_num at e

theorem first_iff (F : Comparison S x y L) (E : EulerInputs R S x y L)
    (he : L.Eligible) (pb : R.PowerBound)
    (bound : FirstAgree x y → InUnit (smallGap x y)) :
    L.Same ↔ FirstAgree x y := by
  refine ⟨fun h v => F.fourths h (v,0),?_⟩
  intro h
  exact flag_of_first (construct F E he Iff.rfl).gram pb h (bound h)

theorem tests_and_flag (F : Comparison S x y L) (E : EulerInputs R S x y L)
    (pb : R.PowerBound) (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (bound : FirstAgree x y → InUnit (smallGap x y)) :
    PD R x y s ↔ FiniteTests R S x y ∧ (s ↔ FirstAgree x y) := by
  constructor
  · intro h
    obtain ⟨he,hs⟩ := (BX06 F E pb nx ny).1.mp h
    exact ⟨(BX08 F E pb nx ny).mp ⟨s,h⟩,hs.trans (first_iff F E he pb bound)⟩
  · rintro ⟨w,hs⟩
    have he := w.eligible F
    exact construct F E he (hs.trans (first_iff F E he pb bound).symm)

end GL2PairingData
end
