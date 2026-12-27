import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX34
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX35
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX37
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX38

/-! The three scalar measurements, on the same indexing and normalization. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross
open Filter Topology
open scoped Classical

def sampleEnergy (a : ℕ → ℂ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range X, if n = 0 then 0 else
    ‖transform a (Complex.I * (dyad n : ℂ)) 0 1‖ ^ 2 / ((n : ℝ) * (n + 1))

theorem sampleEnergy_nonneg (a : ℕ → ℂ) (X : ℕ) : 0 ≤ sampleEnergy a X := by
  apply Finset.sum_nonneg
  intro n _
  split <;> positivity

theorem sampleEnergy_cut (a : ℕ → ℂ) {s : ℝ}
    (hs : Tendsto (logRatio (sampleEnergy a)) atTop (𝓝 s)) (r : ℝ) :
    logCut (sampleEnergy a) r ↔ s < r :=
  logCut_of_limit _ (fun X _ => sampleEnergy_nonneg a X) hs r

theorem rankWeight_total : HasSum rankWeight 1 := by
  have hh := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).mul_right (1/2)
  norm_num at hh
  exact hh

private def massTerm (ε : ℕ → Bool) (n : ℕ) := rankWeight n * rankBit ε n
private def readTerm (ε : ℕ → Bool) (n : ℕ) : ℝ :=
  if frozen ε n then digitWeight n else 0

private theorem mass_bounds (ε : ℕ → Bool) (n : ℕ) :
    0 ≤ massTerm ε n ∧ massTerm ε n ≤ rankWeight n := by
  have hp : 0 ≤ rankWeight n := by unfold rankWeight; positivity
  unfold massTerm rankBit
  split <;> simp [hp]

private theorem mass_summable (ε : ℕ → Bool) : Summable (massTerm ε) :=
  Summable.of_nonneg_of_le (fun n => (mass_bounds ε n).1)
    (fun n => (mass_bounds ε n).2) rankWeight_total.summable

private theorem read_nonneg (ε : ℕ → Bool) (n : ℕ) : 0 ≤ readTerm ε n := by
  unfold readTerm
  split
  · unfold digitWeight; positivity
  · exact le_rfl

private theorem first_mass_bound (ε : ℕ → Bool) (n : ℕ)
    (hp : ∀ i, i < n → frozen ε i ≠ true) :
    baseMass ε ≤ (1/2 : ℝ)^n := by
  have hz : (∑ i ∈ Finset.range n, massTerm ε i) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hf : ε (Nat.unpair i).2 ≠ true := hp i (Finset.mem_range.mp hi)
    simp [massTerm, rankBit, hf]
  have hs := (mass_summable ε).sum_add_tsum_nat_add n
  rw [hz, zero_add] at hs
  change (∑' i, massTerm ε i) ≤ _
  rw [← hs]
  have ht := rankWeight_total.mul_right ((1/2 : ℝ)^n)
  rw [one_mul] at ht
  rw [← ht.tsum_eq]
  refine ((summable_nat_add_iff (f := massTerm ε) n).mpr (mass_summable ε)).tsum_le_tsum
    (fun i => (mass_bounds ε (i+n)).2.trans ?_) ht.summable
  unfold rankWeight
  rw [pow_add]
  exact le_of_eq (by ring)

/-- Comparing the scalar matrix sample to the dyadic mass in (76). -/
theorem reading_mass (ε : ℕ → Bool) :
    baseMass ε ^ 2 ≤ reading (frozen ε) ∧ reading (frozen ε) ≤ 8 * baseMass ε ^ 2 := by
  have ht : Summable (readTerm ε) := reading_summable (frozen ε)
  have hm := mass_summable ε
  constructor
  · by_cases h : ∃ n, frozen ε n = true
    · let n := Nat.find h
      have hp : ∀ i, i < n → frozen ε i ≠ true := fun _ hi => Nat.find_min h hi
      have hn : frozen ε n = true := Nat.find_spec h
      have hw : (1 / 4 : ℝ) ^ n = ((1/2 : ℝ)^n)^2 := by
        rw [← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      have hr := ht.le_tsum n (fun i _ => read_nonneg ε i)
      rw [readTerm, if_pos hn] at hr
      have hl := (digitWeight_bounds n).1.trans hr
      rw [hw] at hl
      exact (pow_le_pow_left₀ (baseMass_nonneg ε) (first_mass_bound ε n hp) 2).trans hl
    · have h0 : ∀ n, frozen ε n = false := by
        intro n
        cases he : frozen ε n with
        | false => rfl
        | true => exact (h ⟨n,he⟩).elim
      have hr := (reading_eq_zero_iff _).mpr h0
      have hb := (baseMass_eq_zero_iff ε).mpr
        ((badFlag_eq_zero_iff ε).mpr ((frozen_zero ε).mp hr))
      simp [hr, hb]
  · have hs : HasSum (massTerm ε) (baseMass ε) := hm.hasSum
    have hu := hs.mul_left (8 * baseMass ε)
    rw [sq, ← mul_assoc, ← hu.tsum_eq]
    refine ht.tsum_le_tsum ?_ hu.summable
    intro n
    have hl : massTerm ε n ≤ baseMass ε := hm.le_tsum n (fun i _ => (mass_bounds ε i).1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 8)) (mass_bounds ε n).1)
    unfold readTerm frozen massTerm rankBit
    by_cases h : ε (Nat.unpair n).2 = true
    · simp only [if_pos h, mul_one]
      refine (digitWeight_bounds n).2.trans (le_of_eq ?_)
      have hw : (1 / 4 : ℝ) ^ n = (1/2 : ℝ)^n * (1/2 : ℝ)^n := by
        rw [← mul_pow]
        norm_num
      rw [hw, rankWeight]
      ring
    · simp [h]

theorem observed_moment (D : LocationData) (rank start : ℕ → ℕ)
    (u error : ℕ → ℝ) (f g : ℕ → Bool) (p : ℝ) (hp : 0 < p)
    (hf : HeatFrequencies rank start rankWeight)
    (hu : ∀ l, 0 ≤ u l ∧ u l ≤ 3)
    (herr : Tendsto (fun l => error l ^ p) atTop (𝓝 0))
    (hbound : ∀ᶠ l in atTop, heatMoving rank D.rows f g l ≤ u l ∧
      u l ≤ max (heatMoving rank D.rows f g l) (error l)) :
    Tendsto (heatMean start (fun l => u l ^ p)) atTop
      (𝓝 (∑' n, rankTerm D.flags p f g n)) := by
  exact heat_moment rank start rankWeight u error D.rows D.flags f g p hp
    (by intro n; unfold rankWeight; positivity) rankWeight_total hf D.stabilizes hu herr hbound

theorem LocationData.line_iff_mass (D : LocationData) : D.Line ↔ baseMass D.flags = 0 := by
  rw [baseMass_eq_zero_iff, badFlag_eq_zero_iff, D.flags_iff]

theorem LocationData.line_iff_profile (D : LocationData) (A : RankClasses) :
    D.Line ↔ finiteProfile A D.flags 1 = 0 := by
  rw [D.line_iff_mass, finiteProfile_eq A D.flags (by norm_num : (0 : ℝ) < 1)]
  simp

end EmporerAllDimensions.HerglotzDynamics.Cross
end
