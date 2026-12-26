import MasterPackage.HardyLittlewood.RoughFourth.Spine.CollisionCount
import MasterPackage.HardyLittlewood.RoughFourth.Spine.LogTail
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Envelope
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Calibration

/-!
# Fourth-moment mass of starts sharing a prime

At fixed j a single threshold in X works for all positive benchmark
weights. Only rows with a nonzero first mass need a factor count.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace MasterPackage.HardyLittlewood.RoughFourth

def kernel4 (h j X : ℕ) (a b : ℝ) (n m : ℕ) : ℝ :=
  (b * A0 h j X n * A0 h j X m + a * B0 h j X n * B0 h j X m) / (a + b)

def collisionMass (h j X : ℕ) (a b : ℝ) : ℝ :=
  ((Real.log (X : ℝ)) ^ 2 / (X : ℝ)) ^ 2 *
    ∑ n ∈ Finset.Ioc X (2 * X), ∑ m ∈ badStarts h X n, kernel4 h j X a b n m

theorem kernel4_bounds {h j X n m : ℕ} {a b : ℝ}
    (hj : 1 ≤ j) (hX : 4 ≤ X) (hl : 3 ^ j < X) (hh : h ≤ X)
    (hn : n ∈ Finset.Ioc X (2 * X)) (hm : m ∈ Finset.Ioc X (2 * X))
    (ha : 0 < a) (hb : 0 < b) :
    0 ≤ kernel4 h j X a b n m ∧ kernel4 h j X a b n m ≤ envelope j ^ 2 := by
  obtain ⟨hna, hnb⟩ := sample_nonneg hj hX hh hn
  obtain ⟨hma, hmb⟩ := sample_nonneg hj hX hh hm
  obtain ⟨una, unb⟩ := kept_envelope hj hX hl hh hn
  obtain ⟨uma, umb⟩ := kept_envelope hj hX hl hh hm
  have hA : A0 h j X n * A0 h j X m ≤ envelope j ^ 2 := by
    rw [pow_two]
    exact mul_le_mul una uma hma (envelope_nonneg j)
  have hB : B0 h j X n * B0 h j X m ≤ envelope j ^ 2 := by
    rw [pow_two]
    exact mul_le_mul unb umb hmb (envelope_nonneg j)
  unfold kernel4
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hb.le hna) hma)
      (mul_nonneg (mul_nonneg ha.le hnb) hmb)) (add_pos ha hb).le
  · apply (div_le_iff₀ (add_pos ha hb)).2
    calc
      _ = b * (A0 h j X n * A0 h j X m) + a * (B0 h j X n * B0 h j X m) := by ring
      _ ≤ b * envelope j ^ 2 + a * envelope j ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hA hb.le) (mul_le_mul_of_nonneg_left hB ha.le)
      _ = envelope j ^ 2 * (a + b) := by ring

private theorem collision_row_bound {h j X n : ℕ} {a b δ : ℝ}
    (hj : 1 ≤ j) (hX : 4 ≤ X) (hl : 3 ^ j < X) (hh : h ≤ X)
    (hn : n ∈ Finset.Ioc X (2 * X)) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 ≤ δ) (hp : ∀ p : ℕ, X < p ^ j → Real.log (X : ℝ) ^ 4 ≤ δ * (p : ℝ)) :
    Real.log (X : ℝ) ^ 4 * (∑ m ∈ badStarts h X n, kernel4 h j X a b n m) ≤
      12 * (j : ℝ) * δ * (X : ℝ) * envelope j ^ 2 := by
  by_cases hkeep : A0 h j X n ≠ 0 ∨ B0 h j X n ≠ 0
  · have hL : 0 ≤ Real.log (X : ℝ) ^ 4 := by positivity
    have hc := badStarts_bound hl hh hn hkeep hL hδ hp
    have hsum : (∑ m ∈ badStarts h X n, kernel4 h j X a b n m) ≤
        ((badStarts h X n).card : ℝ) * envelope j ^ 2 := by
      calc
        _ ≤ ∑ _m ∈ badStarts h X n, envelope j ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro m hm
          exact (kernel4_bounds hj hX hl hh hn (Finset.mem_filter.mp hm).1 ha hb).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ Real.log (X : ℝ) ^ 4 * (((badStarts h X n).card : ℝ) * envelope j ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hL
      _ = Real.log (X : ℝ) ^ 4 * ((badStarts h X n).card : ℝ) * envelope j ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  · have hna : A0 h j X n = 0 := by
      by_contra hne
      exact hkeep (Or.inl hne)
    have hnb : B0 h j X n = 0 := by
      by_contra hne
      exact hkeep (Or.inr hne)
    have hz : (∑ m ∈ badStarts h X n, kernel4 h j X a b n m) = 0 := by
      simp [kernel4, hna, hnb]
    rw [hz, mul_zero]
    positivity

theorem collision_small (h j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a b : ℝ, 0 < a → 0 < b →
      0 ≤ collisionMass h j X a b ∧ collisionMass h j X a b ≤ ε := by
  let C : ℝ := 12 * (j : ℝ) * envelope j ^ 2
  have hc : 0 < C + 1 := by unfold C; positivity
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos he hc
  have hscale : C * δ ≤ ε := by
    calc
      C * δ ≤ (C + 1) * δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε := by
        unfold δ
        field_simp [hc.ne'] <;> ring
  filter_upwards [rough_log_tail j hj hδ, eventually_ge_atTop (4 : ℕ),
    eventually_ge_atTop (3 ^ j + 1 : ℕ), eventually_ge_atTop h] with X hp hX hlarge hh
  have hl : 3 ^ j < X := by omega
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  intro a b ha hb
  unfold collisionMass
  constructor
  · apply mul_nonneg (sq_nonneg _)
    refine Finset.sum_nonneg ?_
    intro n hn
    refine Finset.sum_nonneg ?_
    intro m hm
    exact (kernel4_bounds hj hX hl hh hn (Finset.mem_filter.mp hm).1 ha hb).1
  · rw [div_pow, div_mul_eq_mul_div]
    apply (div_le_iff₀ (pow_pos hx 2)).2
    rw [show (Real.log (X : ℝ) ^ 2) ^ 2 = Real.log (X : ℝ) ^ 4 by ring, Finset.mul_sum]
    calc
      _ ≤ ∑ _n ∈ Finset.Ioc X (2 * X), ε * (X : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro n hn
        calc
          _ ≤ 12 * (j : ℝ) * δ * (X : ℝ) * envelope j ^ 2 :=
            collision_row_bound hj hX hl hh hn ha hb hδ.le hp
          _ = C * δ * (X : ℝ) := by unfold C; ring
          _ ≤ ε * (X : ℝ) := mul_le_mul_of_nonneg_right hscale hx.le
      _ = ε * (X : ℝ) ^ 2 := by
        have hcard : (Finset.Ioc X (2 * X)).card = X := by rw [Nat.card_Ioc]; omega
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring

end MasterPackage.HardyLittlewood.RoughFourth
