import Mathlib

/-!
# Real coordinates in the unit interval

The primary normalization has a two-sided inverse on the open interval.
Both directions use rational operations and a sign choice. The generated
field and algebraic independence are unchanged. The fractional part gives
a shorter alternative when recovering the input is unnecessary.

Standalone source draft. No dependency on a particular special function.
-/

set_option autoImplicit false

namespace UnitIntervalStar

noncomputable section

/-- A real coordinate, convenient for field operations. -/
def starValue (x : ℝ) : ℝ := (1 + x / (1 + |x|)) / 2

/-- The inverse formula is used only for 0 < y < 1. -/
def unstar (y : ℝ) : ℝ := (2 * y - 1) / (1 - |2 * y - 1|)

theorem star_mem_open (x : ℝ) : starValue x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp : 0 < 1 + |x| := by positivity
  have hl : -1 < x / (1 + |x|) := by
    apply (lt_div_iff₀ hp).mpr
    linarith only [neg_abs_le x]
  have hr : x / (1 + |x|) < 1 := by
    apply (div_lt_iff₀ hp).mpr
    linarith only [le_abs_self x]
  unfold starValue
  exact ⟨by linarith only [hl], by linarith only [hr]⟩

/-- The requested map with codomain [0,1]. It never takes either endpoint. -/
def xStar (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨starValue x, (star_mem_open x).1.le, (star_mem_open x).2.le⟩

@[simp] theorem coe_xStar (x : ℝ) : (xStar x : ℝ) = starValue x := rfl

theorem unstar_star (x : ℝ) : unstar (starValue x) = x := by
  have hp : 0 < 1 + |x| := by positivity
  have hc : 2 * starValue x - 1 = x / (1 + |x|) := by
    unfold starValue
    ring
  have hd : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by
    field_simp [hp.ne'] <;> ring
  unfold unstar
  rw [hc, abs_div, abs_of_pos hp, hd]
  field_simp [hp.ne'] <;> ring

theorem star_unstar {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    starValue (unstar y) = y := by
  have ha : |2 * y - 1| < 1 := by
    apply abs_lt.mpr
    constructor <;> linarith only [hy.1, hy.2]
  have hp : 0 < 1 - |2 * y - 1| := sub_pos.mpr ha
  have hd : 1 + |2 * y - 1| / (1 - |2 * y - 1|) =
      1 / (1 - |2 * y - 1|) := by
    field_simp [hp.ne'] <;> ring
  unfold starValue unstar
  rw [abs_div, abs_of_pos hp, hd]
  field_simp [hp.ne'] <;> ring

@[simp] theorem recover (x : ℝ) : unstar (xStar x : ℝ) = x :=
  unstar_star x

theorem xStar_injective : Function.Injective xStar := by
  intro x y he
  have h : starValue x = starValue y := congrArg Subtype.val he
  simpa only [unstar_star] using congrArg unstar h

/-- The actual image is the open interval. -/
def openEquiv : ℝ ≃ Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨starValue x, star_mem_open x⟩
  invFun y := unstar y.val
  left_inv := unstar_star
  right_inv y := Subtype.ext (star_unstar y.property)

section Fields

variable {K : Type*} [Field K] [Algebra K ℝ]

private theorem abs_mem_field (L : IntermediateField K ℝ) {x : ℝ} (hx : x ∈ L) :
    |x| ∈ L := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact hx
  · rw [abs_of_nonpos h]
    exact L.neg_mem hx

theorem star_mem_field (L : IntermediateField K ℝ) (x : ℝ) :
    starValue x ∈ L ↔ x ∈ L := by
  have htwo : (2 : ℝ) ∈ L := by
    simpa only [one_add_one_eq_two] using L.add_mem L.one_mem L.one_mem
  constructor
  · intro h
    have hc := L.sub_mem (L.mul_mem htwo h) L.one_mem
    have hu : unstar (starValue x) ∈ L :=
      L.div_mem hc (L.sub_mem L.one_mem (abs_mem_field L hc))
    rwa [unstar_star] at hu
  · intro h
    exact L.div_mem (L.add_mem L.one_mem
      (L.div_mem h (L.add_mem L.one_mem (abs_mem_field L h)))) htwo

variable (K)

theorem adjoin_star (x : ℝ) :
    IntermediateField.adjoin K ({starValue x} : Set ℝ) =
    IntermediateField.adjoin K ({x} : Set ℝ) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    exact (star_mem_field (IntermediateField.adjoin K {x}) x).mpr
      (IntermediateField.mem_adjoin_simple_self K x)
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    exact (star_mem_field (IntermediateField.adjoin K {starValue x}) x).mp
      (IntermediateField.mem_adjoin_simple_self K (starValue x))

theorem algebraic_iff (x : ℝ) :
    IsAlgebraic K (starValue x) ↔ IsAlgebraic K x := by
  rw [← mem_algebraicClosure_iff, ← mem_algebraicClosure_iff]
  exact star_mem_field (algebraicClosure K ℝ) x

theorem transcendental_iff (x : ℝ) :
    Transcendental K (starValue x) ↔ Transcendental K x :=
  not_congr (algebraic_iff K x)

/-- Every subfamily generates the same intermediate field. -/
theorem adjoin_family {ι : Type*} (X : ι → ℝ) (s : Set ι) :
    IntermediateField.adjoin K ((fun i => starValue (X i)) '' s) =
      IntermediateField.adjoin K (X '' s) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (star_mem_field (IntermediateField.adjoin K (X '' s)) (X i)).mpr
      (IntermediateField.subset_adjoin K (X '' s) ⟨i, hi, rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (star_mem_field (IntermediateField.adjoin K ((fun j => starValue (X j)) '' s)) (X i)).mp
      (IntermediateField.subset_adjoin K ((fun j => starValue (X j)) '' s) ⟨i, hi, rfl⟩)

/-- The coordinatewise equivalence also covers infinite families. -/
theorem family_iff {ι : Type*} (X : ι → ℝ) :
    AlgebraicIndependent K (fun i => starValue (X i)) ↔ AlgebraicIndependent K X := by
  have he (s : Set ι) (i : ι) :
      Transcendental (Algebra.adjoin K ((fun j => starValue (X j)) '' s)) (starValue (X i)) ↔
      Transcendental (Algebra.adjoin K (X '' s)) (X i) := by
    rw [← IntermediateField.transcendental_adjoin_iff,
        ← IntermediateField.transcendental_adjoin_iff, adjoin_family K X s]
    exact transcendental_iff (IntermediateField.adjoin K (X '' s)) (X i)
  constructor
  · intro h
    refine algebraicIndependent_of_finite_type' (algebraMap K ℝ).injective ?_
    intro t _ _ i hi
    exact (he t i).mp (h.transcendental_adjoin hi)
  · intro h
    refine algebraicIndependent_of_finite_type' (algebraMap K ℝ).injective ?_
    intro t _ _ i hi
    exact (he t i).mpr (h.transcendental_adjoin hi)

end Fields

/-- Main endpoint over the rationals. -/
theorem xStar_transcendental_iff (x : ℝ) :
    Transcendental ℚ (xStar x : ℝ) ↔ Transcendental ℚ x :=
  transcendental_iff ℚ x

theorem xStar_family_iff {ι : Type*} (X : ι → ℝ) :
    AlgebraicIndependent ℚ (fun i => (xStar (X i) : ℝ)) ↔
      AlgebraicIndependent ℚ X :=
  family_iff ℚ X

/-- Optional integer-shift normalization with image in [0,1). -/
def fractional (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

theorem fractional_transcendental_iff (x : ℝ) :
    Transcendental ℚ (fractional x : ℝ) ↔ Transcendental ℚ x := by
  let L := algebraicClosure ℚ ℝ
  have hi : (⌊x⌋ : ℝ) ∈ L := L.intCast_mem ⌊x⌋
  have he : (fractional x : ℝ) ∈ L ↔ x ∈ L := by
    change x - (⌊x⌋ : ℝ) ∈ L ↔ x ∈ L
    constructor
    · intro h
      simpa only [sub_add_cancel] using L.add_mem h hi
    · exact fun h => L.sub_mem h hi
  apply not_congr
  rw [← mem_algebraicClosure_iff, ← mem_algebraicClosure_iff]
  exact he

end
end UnitIntervalStar
