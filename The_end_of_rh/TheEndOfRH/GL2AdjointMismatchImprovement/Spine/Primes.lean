import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Transport

/-! Prime places are separate indices even when their norms coincide.
The omitted list repeats a norm once per omitted finite place. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement
open Filter
open scoped Topology Classical

structure Places (V : Type*) where
  q : V → ℕ
  two : ∀ v, 2 ≤ q v
  cut : ℝ → Finset (V × ℕ)
  mem : ∀ i t, i ∈ cut t ↔ (q i.1 : ℝ) ^ (i.2 + 1) ≤ t
  omitted : List ℕ

namespace Places
variable {V : Type*} (R : Places V)

def weight (i : V × ℕ) : ℝ := Real.log (R.q i.1 : ℝ)

def mean (X : ℝ) : (V × ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ i ∈ R.cut X, R.weight i * f i) / X
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    change (∑ i ∈ R.cut X, R.weight i * (c * f i)) / X =
      c * ((∑ i ∈ R.cut X, R.weight i * f i) / X)
    rw [← mul_div_assoc, Finset.mul_sum]
    exact congrArg (fun t : ℝ => t / X)
      (Finset.sum_congr rfl fun i _ => mul_left_comm (R.weight i) c (f i))

theorem weight_nonneg (i : V × ℕ) : 0 ≤ R.weight i := by
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ R.q i.1 by have := R.two i.1; omega)

theorem positive : PositiveMean R.mean := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  intro f g h
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (R.weight_nonneg i)) hx.le

def band (a b X : ℝ) := R.cut (b*X) \ R.cut (a*X)

theorem mem_band (i : V × ℕ) (a b X : ℝ) : i ∈ R.band a b X ↔
    a*X < (R.q i.1 : ℝ)^(i.2+1) ∧ (R.q i.1 : ℝ)^(i.2+1) ≤ b*X := by
  rw [band, Finset.mem_sdiff, R.mem, R.mem, not_le, and_comm]

theorem times_mean (t : ℝ) (f : V × ℕ → ℝ) :
    t * R.mean t f = ∑ i ∈ R.cut t, R.weight i * f i := by
  by_cases ht : t = 0
  · subst t
    have e : R.cut 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i
      rw [R.mem, not_le]
      have h : 0 < (R.q i.1 : ℝ) := by
        exact_mod_cast (show 0 < R.q i.1 by have := R.two i.1; omega)
      exact pow_pos h _
    simp [e]
  · exact mul_div_cancel₀ _ ht

theorem band_mean {a b X : ℝ} (hab : a < b) (hx : 0 < X) (f : V × ℕ → ℝ) :
    intervalMean R.mean a b X f =
      (∑ i ∈ R.band a b X, R.weight i * f i) / ((b-a)*X) := by
  have sub : R.cut (a*X) ⊆ R.cut (b*X) := by
    intro i hi
    exact (R.mem i _).mpr (((R.mem i _).mp hi).trans (mul_le_mul_of_nonneg_right hab.le hx.le))
  simp only [intervalMean, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, band,
    Finset.sum_sdiff_eq_sub sub, ← R.times_mean]
  field_simp [hx.ne', (sub_pos.mpr hab).ne']
  <;> ring

theorem interval_positive {a b : ℝ} (hab : a < b) :
    PositiveMean (intervalMean R.mean a b) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  intro f g h
  rw [R.band_mean hab hx, R.band_mean hab hx]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (R.weight_nonneg i))
    (mul_pos (sub_pos.mpr hab) hx).le

/-- false selects all first powers, true selects degree one. -/
def keep (d : Bool) (i : V × ℕ) : Prop :=
  i.2 = 0 ∧ (d = true → (R.q i.1).Prime)

def count (d : Bool) (a b : ℝ) (f : V × ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ i ∈ R.band a b X, if R.keep d i then f i else 0

def extra (a b X : ℝ) : ℝ :=
  ((R.omitted.filter (fun q : ℕ => decide (a*X < (q:ℝ) ∧ (q:ℝ) ≤ b*X))).length : ℝ)

def total (a b X : ℝ) : ℝ :=
  R.count false a b (fun _ => 1) X + R.extra a b X

def proportion (d : Bool) (a b : ℝ) (f : V × ℕ → ℝ) (X : ℝ) : ℝ :=
  R.count d a b f X / R.total a b X

def discarded (a b X : ℝ) : ℝ :=
  (∑ i ∈ R.band a b X, if R.keep true i then 0 else R.weight i) / ((b-a)*X)

def scale (a b X : ℝ) := Real.log (b*X) / ((b-a)*X)

theorem count_le (d : Bool) (a b X : ℝ) {f : V × ℕ → ℝ} (hf : InUnit f) :
    0 ≤ R.count d a b f X ∧ R.count d a b f X ≤ R.total a b X := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    split
    · exact (hf i).1
    · exact le_rfl
  · unfold total
    refine le_add_of_le_of_nonneg ?_ (by unfold extra; positivity)
    apply Finset.sum_le_sum
    intro i _
    by_cases h : R.keep d i
    · have h' : R.keep false i := ⟨h.1, by simp⟩
      rw [if_pos h, if_pos h']
      exact (hf i).2
    · rw [if_neg h]
      split <;> norm_num

end Places
end GL2Improvement
end
