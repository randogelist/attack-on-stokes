import MasterPackage.HardyLittlewood.RoughFourth.Spine.PrimeCount

/-!
# Finite comparison from (121) and (122)

Only four uncut correlations and a one-sided estimate for the discarded
total enter. The prime-pair correlation itself is kept exactly as observed.
The nonnegative counts bound its size without an additional sieve hypothesis.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace MasterPackage.HardyLittlewood.RoughFourth

def corr (h X : ℕ) (f g : ℕ → ℝ) : ℝ :=
  mean2 X (fun n => f n * g (n + h))

theorem Araw_mean (h j X : ℕ) :
    mean2 X (Araw h j X) =
      corr h X (RU j X) (RU j X) - corr h X primeInd (RU j X) -
      corr h X (RU j X) primeInd + countMean h X := by
  have heq : Araw h j X = fun n =>
      RU j X n * RU j X (n + h) - primeInd n * RU j X (n + h) -
      RU j X n * primeInd (n + h) + primeInd n * primeInd (n + h) := by
    funext n
    unfold Araw W
    ring
  rw [heq, mean2_add, mean2_sub, mean2_sub] <;> rfl

theorem Braw_mean (h j X : ℕ) :
    mean2 X (Braw h j X) = mean2 X (total h j X) - mean2 X (Araw h j X) :=
  mean2_sub X (total h j X) (Araw h j X)

def lost (h j X : ℕ) : ℝ :=
  mean2 X (total h j X) - mean2 X (A0 h j X) - mean2 X (B0 h j X)

/-- The one deletion estimate can be stated using K alone. -/
theorem lost_eq_total (h j X : ℕ) :
    lost h j X = mean2 X (fun n =>
      if Keep j X n ∧ Keep j X (n+h) then 0 else total h j X n) := by
  unfold lost
  rw [← mean2_sub, ← mean2_sub]
  apply congrArg (mean2 X)
  funext n
  have group : ∀ a b c : ℝ, a - b - c = a - (b + c) := by
    intro a b c
    ring
  rw [group, A0_add_B0]
  by_cases hk : Keep j X n ∧ Keep j X (n+h) <;> simp [hk]

theorem loss_parts {h j X : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X) (hh : h ≤ X) :
    0 ≤ mean2 X (Araw h j X) - mean2 X (A0 h j X) ∧
    0 ≤ mean2 X (Braw h j X) - mean2 X (B0 h j X) := by
  constructor
  · rw [← mean2_sub]
    apply mean2_nonneg
    intro n hn
    by_cases hk : Keep j X n ∧ Keep j X (n + h)
    · simp [A0, hk]
    · simpa [A0, hk] using (raw_nonneg hj hX hh hn).1
  · rw [← mean2_sub]
    apply mean2_nonneg
    intro n hn
    by_cases hk : Keep j X n ∧ Keep j X (n + h)
    · simp [B0, hk]
    · simpa [B0, hk] using (raw_nonneg hj hX hh hn).2

theorem loss_control {h j X : ℕ} {δ : ℝ} (hj : 1 ≤ j) (hX : 4 ≤ X)
    (hh : h ≤ X) (hl : lost h j X ≤ δ) :
    |mean2 X (A0 h j X) - mean2 X (Araw h j X)| ≤ δ ∧
    |mean2 X (B0 h j X) - mean2 X (Braw h j X)| ≤ δ := by
  obtain ⟨ha, hb⟩ := loss_parts hj hX hh
  unfold lost at hl
  have ht := Braw_mean h j X
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [ha, hb, ht, hl]

/-- At one scale these are the precise analytic premises used below. -/
structure RowBounds (h j X : ℕ) (S M δ : ℝ) : Prop where
  a_pos : 0 < benchA S j X
  b_pos : 0 < benchB S j X
  a_le : benchA S j X ≤ M
  b_le : benchB S j X ≤ M
  uu : |corr h X (RU j X) (RU j X) - S * (w j X + 1)^2| ≤ δ
  pu : |corr h X primeInd (RU j X) - S * (w j X + 1)| ≤ δ
  up : |corr h X (RU j X) primeInd - S * (w j X + 1)| ≤ δ
  kk : |mean2 X (total h j X) - S * (w j X + e j X)^2| ≤ δ
  cut : lost h j X ≤ δ

variable {h j X : ℕ} {S M δ : ℝ}

theorem RowBounds.raw (r : RowBounds h j X S M δ) :
    |mean2 X (Araw h j X) - (benchA S j X + (countMean h X - S))| ≤ 3 * δ ∧
    |mean2 X (Braw h j X) - (benchB S j X - (countMean h X - S))| ≤ 4 * δ := by
  obtain ⟨u₁, u₂⟩ := abs_le.mp r.uu
  obtain ⟨p₁, p₂⟩ := abs_le.mp r.pu
  obtain ⟨q₁, q₂⟩ := abs_le.mp r.up
  obtain ⟨k₁, k₂⟩ := abs_le.mp r.kk
  have ha := Araw_mean h j X
  have hb := Braw_mean h j X
  have ca : benchA S j X + (countMean h X - S) =
      S * (w j X + 1)^2 - S * (w j X + 1) - S * (w j X + 1) + countMean h X := by
    unfold benchA
    ring
  have cb : benchB S j X - (countMean h X - S) =
      S * (w j X + e j X)^2 - (benchA S j X + (countMean h X - S)) := by
    rw [← bench_total]
    ring
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [ha, hb, ca, cb, u₁, u₂, p₁, p₂, q₁, q₂, k₁, k₂]

/-- The same argument applies to the count itself and the logarithmic mean. -/
theorem RowBounds.kept (r : RowBounds h j X S M δ)
    (hj : 1 ≤ j) (hX : 4 ≤ X) (hh : h ≤ X)
    {x : ℝ} (hc : |x - countMean h X| ≤ δ) :
    |mean2 X (A0 h j X) - (benchA S j X + (x - S))| ≤ 5 * δ ∧
    |mean2 X (B0 h j X) - (benchB S j X - (x - S))| ≤ 6 * δ := by
  obtain ⟨ra, rb⟩ := r.raw
  obtain ⟨la, lb⟩ := loss_control hj hX hh r.cut
  obtain ⟨ra₁, ra₂⟩ := abs_le.mp ra
  obtain ⟨rb₁, rb₂⟩ := abs_le.mp rb
  obtain ⟨la₁, la₂⟩ := abs_le.mp la
  obtain ⟨lb₁, lb₂⟩ := abs_le.mp lb
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [ra₁, ra₂, rb₁, rb₂, la₁, la₂, lb₁, lb₂, hc₁, hc₂]

/-- Positivity of the two retained masses bounds the prime-pair error. -/
theorem RowBounds.error_bound (r : RowBounds h j X S M δ)
    (hj : 1 ≤ j) (hX : 4 ≤ X) (hh : h ≤ X) (hδ : 6 * δ ≤ 1)
    {x : ℝ} (hc : |x - countMean h X| ≤ δ) :
    |x - S| ≤ M + 1 := by
  obtain ⟨ha, hb⟩ := masses_nonneg hj hX hh
  obtain ⟨xa, xb⟩ := r.kept hj hX hh hc
  have hδ₀ := (abs_nonneg _).trans hc
  rw [abs_le]
  constructor <;> linarith only [ha, hb, (abs_le.mp xa).2, (abs_le.mp xb).2,
    r.a_le, r.b_le, hδ, hδ₀]

/-- Equation (130) at η = 1/j, before taking either limit. -/
theorem RowBounds.fourth (r : RowBounds h j X S M δ)
    (hj : 1 ≤ j) (hX : 4 ≤ X) (hh : h ≤ X) (hδ : 6 * δ ≤ 1)
    (hc : |logMean h X - countMean h X| ≤ δ) :
    |centered h S j X - (pairError h S X)^2| ≤ (6 * δ) * (4 * (M + 1) + 1) := by
  obtain ⟨ha, hb⟩ := r.kept hj hX hh hc
  have hδ₀ := (abs_nonneg _).trans hc
  exact doubleEnergy_error X (A0 h j X) (B0 h j X) (benchA S j X) (benchB S j X)
    (pairError h S X) (M + 1) (6 * δ) r.a_pos r.b_pos
    (by linarith only [r.a_le]) (by linarith only [r.b_le])
    (r.error_bound hj hX hh hδ hc) hδ (ha.trans (by linarith only [hδ₀])) hb

end MasterPackage.HardyLittlewood.RoughFourth
