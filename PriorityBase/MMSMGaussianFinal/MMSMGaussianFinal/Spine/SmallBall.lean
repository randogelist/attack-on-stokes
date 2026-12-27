import MMSMGaussianFinal.Spine.Response
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Qualitative Gaussian combination. Only nonsingularity of the three-row
transformation is used. The small-data region grows by a fixed positive
increment. The size function may be a controlling Sobolev norm on the core.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open GGHGaussianEmporer.Algebra
set_option autoImplicit false

namespace MMSMGaussianFinal

universe u

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The orthogonal matrix has rows (2,2,-1), (2,-1,2), (-1,2,2), divided by 3. -/
def remix (t : Triple E) : Triple E :=
  (mix t.1 t.2.1 t.2.2, mix t.1 t.2.2 t.2.1, mix t.2.1 t.2.2 t.1)

theorem remix_first (t : Triple E) :
    mix (remix t).1 (remix t).2.1 (remix t).2.2 = t.1 := by
  simp only [remix, mix]
  module

variable [MeasurableSpace E]

/-- Nonsingularity is a property of the law, independent of the window. -/
abbrev MixLaw (μ : Measure E) : Prop :=
  QuasiMeasurePreserving remix (threeLaw μ) (threeLaw μ)

theorem failure_measurable {μ : Measure E} (hq : MixLaw μ)
    {D : Set E} (hD : MeasurableSet D) : MeasurableSet (failure D) := by
  have ha : Measurable (fun t : Triple E => t.1) := measurable_fst
  have hb : Measurable (fun t : Triple E => t.2.1) := measurable_fst.comp measurable_snd
  have hc : Measurable (fun t : Triple E => t.2.2) := measurable_snd.comp measurable_snd
  have hm : Measurable (fun t : Triple E => mix t.1 t.2.1 t.2.2) :=
    measurable_fst.comp hq.measurable
  exact (hD.preimage ha).inter ((hD.preimage hb).inter
    ((hD.preimage hc).inter (hD.compl.preimage hm)))

/-- The positive seed and the region of guaranteed admission are at the
same fixed scale. No assumption on the mass of D outside that region. -/
structure LocalBall (μ : Measure E) (D : Set E) where
  size : E → ℝ
  r : ℝ
  pos : 0 < r
  seed_mass : μ {x | size x < r} ≠ 0
  small : ∀ x, size x < 8 * r → x ∈ D
  control : ∀ x y z, size (mix x y z) ≤ (2 * size x + 2 * size y + size z) / 3

namespace LocalBall

/-- A positive radius of local admission suffices in a normed core.
This construction does not require completeness. -/
def ofNorm {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    (μ : Measure X) [IsOpenPosMeasure μ] (D : Set X) (R : ℝ) (hR : 0 < R)
    (hsmall : ∀ x : X, ‖x‖ < R → x ∈ D) : LocalBall μ D where
  size := fun x => ‖x‖
  r := R / 8
  pos := by positivity
  seed_mass := by
    have hp := Metric.measure_ball_pos μ (0 : X) (show 0 < R / 8 by positivity)
    simpa [Metric.ball, dist_zero_right] using hp.ne'
  small := by
    intro x hx
    exact hsmall x (by linarith)
  control := by
    intro x y z
    unfold mix
    refine le_trans (norm_sub_le _ _) ?_
    refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact le_of_eq (by ring)

variable {μ : Measure E} {D : Set E} (L : LocalBall μ D)

def seed : Set E := {x | L.size x < L.r}

def level (n : ℕ) : Set E := {x | L.size x < (8 + (n : ℝ)) * L.r}

theorem covers (x : E) : ∃ n : ℕ, x ∈ L.level n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (L.size x / L.r)
  have hx := (div_lt_iff₀ L.pos).mp hn
  refine ⟨n, ?_⟩
  change L.size x < (8 + (n : ℝ)) * L.r
  rw [add_mul]
  linarith [L.pos]

theorem shrink (n : ℕ) (t : Triple E) (hx : t.1 ∈ L.level (n + 1))
    (hy : t.2.1 ∈ L.seed) (hz : t.2.2 ∈ L.seed) :
    (remix t).1 ∈ L.level n ∧ (remix t).2.1 ∈ L.level n ∧
      (remix t).2.2 ∈ L.level n := by
  change L.size t.1 < (8 + ((n + 1 : ℕ) : ℝ)) * L.r at hx
  rw [Nat.cast_add, Nat.cast_one] at hx
  simp only [add_mul, one_mul] at hx
  change L.size t.2.1 < L.r at hy
  change L.size t.2.2 < L.r at hz
  have hn := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) L.pos.le
  have hp := L.pos
  simp only [level, mem_setOf_eq, remix, add_mul]
  refine ⟨lt_of_le_of_lt (L.control _ _ _) ?_, lt_of_le_of_lt (L.control _ _ _) ?_,
    lt_of_le_of_lt (L.control _ _ _) ?_⟩ <;> linarith

end LocalBall

variable (μ : Measure E) [IsProbabilityMeasure μ]

/-- A null set in any one coordinate gives a null union of the three cylinders. -/
private theorem cylinders_null (S : Set E) (hs : μ S = 0) :
    threeLaw μ {t | t.1 ∈ S ∨ t.2.1 ∈ S ∨ t.2.2 ∈ S} = 0 := by
  have h₁ : threeLaw μ (S ×ˢ (univ : Set (E × E))) = 0 := by
    simp only [threeLaw, Measure.prod_prod, hs, zero_mul]
  have h₂ : threeLaw μ (univ ×ˢ (S ×ˢ univ)) = 0 := by
    simp only [threeLaw, Measure.prod_prod, hs, zero_mul, mul_zero]
  have h₃ : threeLaw μ (univ ×ˢ (univ ×ˢ S)) = 0 := by
    simp only [threeLaw, Measure.prod_prod, hs, mul_zero]
  refine measure_mono_null ?_ (measure_union_null h₁ (measure_union_null h₂ h₃))
  intro t ht
  rcases ht with a | b | c
  · exact Or.inl ⟨a, trivial⟩
  · exact Or.inr (Or.inl ⟨trivial, b, trivial⟩)
  · exact Or.inr (Or.inr ⟨trivial, trivial, c⟩)

/-- One induction step. A missed point on the larger level, paired with two
seed points, pulls back to a failed combination or a miss on the smaller level. -/
theorem grow_null (D : Set E) (L : LocalBall μ D) (hq : MixLaw μ)
    (hf : threeLaw μ (failure D) = 0) (n : ℕ) (hn : μ (L.level n \ D) = 0) :
    μ (L.level (n + 1) \ D) = 0 := by
  have bad := cylinders_null μ (L.level n \ D) hn
  have hrect : threeLaw μ ((L.level (n + 1) \ D) ×ˢ (L.seed ×ˢ L.seed)) = 0 := by
    refine measure_mono_null ?_ (hq.preimage_null (measure_union_null bad hf))
    intro t ht
    obtain ⟨ha, hb, hc⟩ := L.shrink n t ht.1.1 ht.2.1 ht.2.2
    by_cases a : (remix t).1 ∈ D
    · by_cases b : (remix t).2.1 ∈ D
      · by_cases c : (remix t).2.2 ∈ D
        · refine Or.inr ⟨a, b, c, ?_⟩
          change mix (remix t).1 (remix t).2.1 (remix t).2.2 ∉ D
          rw [remix_first]
          exact ht.1.2
        · exact Or.inl (Or.inr (Or.inr ⟨hc, c⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨hb, b⟩))
    · exact Or.inl (Or.inl ⟨ha, a⟩)
  unfold threeLaw at hrect
  rw [Measure.prod_prod, Measure.prod_prod] at hrect
  have hp : μ L.seed ≠ 0 := L.seed_mass
  exact (mul_eq_zero.mp hrect).resolve_right (mul_ne_zero hp hp)

/-- No quantitative Gaussian comparison, stationarity or spectral input. -/
theorem null_iff_failure_null (D : Set E) (L : LocalBall μ D) (hq : MixLaw μ) :
    μ Dᶜ = 0 ↔ threeLaw μ (failure D) = 0 := by
  constructor
  · intro h
    refine measure_mono_null ?_ (hq.preimage_null (cylinders_null μ Dᶜ h))
    intro t ht
    exact Or.inl ht.2.2.2
  · intro hf
    have each (n : ℕ) : μ (L.level n \ D) = 0 := by
      induction n with
      | zero =>
        have hempty : L.level 0 \ D = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          exact hx.2 (L.small x (by simpa [LocalBall.level] using hx.1))
        rw [hempty, measure_empty]
      | succ n ih => exact grow_null μ D L hq hf n ih
    have hall : μ (⋃ n, L.level n \ D) = 0 := measure_iUnion_null_iff.mpr each
    refine measure_mono_null ?_ hall
    intro x hx
    obtain ⟨n, hn⟩ := L.covers x
    exact Set.mem_iUnion.mpr ⟨n, (show x ∈ L.level n \ D from ⟨hn, hx⟩)⟩

end MMSMGaussianFinal
end
