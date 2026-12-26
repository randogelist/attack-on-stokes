import MasterPackage.HardyLittlewood.RoughFourth.Spine.Envelope
import MasterPackage.HardyLittlewood.RoughFourth.Spine.SquareTail
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Rows

/-!
# Weighted loss from repeated prime factors

The cutoff on the number of distinct factors holds before imposing
squarefreeness, because their product divides the entry. This supplies
a fixed-j bound for the raw product at both coordinates. Applying the
unweighted repeated-factor estimate separately to n and n+h then
controls the full normalized loss, including their overlap.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Classical

namespace MasterPackage.HardyLittlewood.RoughFourth

theorem total_ne_zero_rough {h j X n : ℕ} (ht : total h j X n ≠ 0) :
    Rough j X n ∧ Rough j X (n + h) := by
  constructor
  · by_contra hn
    exact ht (by simp [total, K, RU, RV, hn])
  · by_contra hn
    exact ht (by simp [total, K, RU, RV, hn])

theorem raw_total_le_envelope {h j X n : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X)
    (hlarge : 3 ^ j < X) (hh : h ≤ X) (hn : n ∈ Finset.Ioc X (2 * X)) :
    total h j X n ≤ envelope j := by
  by_cases ht : total h j X n = 0
  · rw [ht]
    exact envelope_nonneg j
  obtain ⟨hr, hr'⟩ := total_ne_zero_rough ht
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  have h₁ := Rough.K_le hr (by omega) (by omega) hlarge
  have h₂ := Rough.K_le hr' (by omega) (by omega) hlarge
  have h₁' := (weights_nonneg hj hX hl (by omega)).2.2
  have h₂' := (weights_nonneg (m := n + h) hj hX (by omega) (by omega)).2.2
  rw [total, envelope, pow_two]
  exact mul_le_mul h₁ h₂ h₂' (h₁'.trans h₁)

/-- The normalized raw mass removed if either entry has a repeated prime. -/
def sqLoss (h j X : ℕ) : ℝ :=
  mean2 X (fun n => if Squarefree n ∧ Squarefree (n + h) then 0 else total h j X n)

private def repeatedCharge (j X k n : ℕ) : ℝ :=
  if Rough j X (n + k) ∧ ¬ Squarefree (n + k) then envelope j else 0

private theorem repeatedCharge_nonneg (j X k n : ℕ) :
    0 ≤ repeatedCharge j X k n := by
  unfold repeatedCharge
  split
  · exact envelope_nonneg j
  · exact le_rfl

private theorem sqLoss_le_charges {h j X : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X)
    (hlarge : 3 ^ j < X) (hh : h ≤ X) :
    sqLoss h j X ≤ mean2 X (repeatedCharge j X 0) + mean2 X (repeatedCharge j X h) := by
  rw [← mean2_add]
  unfold sqLoss mean2
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg X))
  apply Finset.sum_le_sum
  intro n hn
  have h₀ := repeatedCharge_nonneg j X 0 n
  have h₁ := repeatedCharge_nonneg j X h n
  by_cases hs : Squarefree n ∧ Squarefree (n + h)
  · rw [if_pos hs]
    exact add_nonneg h₀ h₁
  rw [if_neg hs]
  by_cases ht : total h j X n = 0
  · rw [ht]
    exact add_nonneg h₀ h₁
  obtain ⟨hr, hr'⟩ := total_ne_zero_rough ht
  have hu := raw_total_le_envelope hj hX hlarge hh hn
  by_cases hn' : Squarefree n
  · have hbad : ¬ Squarefree (n + h) := fun hsq => hs ⟨hn', hsq⟩
    have heq : repeatedCharge j X h n = envelope j := by
      unfold repeatedCharge
      rw [if_pos (And.intro hr' hbad)]
    rw [heq]
    exact hu.trans (le_add_of_nonneg_left h₀)
  · have heq : repeatedCharge j X 0 n = envelope j := by
      unfold repeatedCharge
      rw [Nat.add_zero, if_pos (And.intro hr hn')]
    rw [heq]
    exact hu.trans (le_add_of_nonneg_right h₁)

private theorem repeatedCharge_small (j k : ℕ) (hj : 1 ≤ j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, mean2 X (repeatedCharge j X k) ≤ ε := by
  let δ := ε / (envelope j + 1)
  have he0 := envelope_nonneg j
  have hpos : 0 < envelope j + 1 := by linarith
  have hδ : 0 < δ := div_pos he hpos
  filter_upwards [repeated_small j k hj hδ, eventually_ge_atTop (1 : ℕ)] with X hr hx
  have hx' : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hdiv : (Real.log (X : ℝ) ^ 2 * ((repeated j X k).card : ℝ)) / (X : ℝ) ≤ δ :=
    (div_le_iff₀ hx').2 hr
  calc
    mean2 X (repeatedCharge j X k) =
        ((Real.log (X : ℝ) ^ 2 * ((repeated j X k).card : ℝ)) / (X : ℝ)) * envelope j := by
      unfold mean2 repeatedCharge repeated
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ δ * envelope j := mul_le_mul_of_nonneg_right hdiv he0
    _ ≤ δ * (envelope j + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = ε := div_mul_cancel₀ ε hpos.ne'

theorem sqLoss_small (h j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, sqLoss h j X ≤ ε := by
  have hhalf : 0 < ε / 2 := by linarith
  filter_upwards [repeatedCharge_small j 0 hj hhalf, repeatedCharge_small j h hj hhalf,
    eventually_ge_atTop (4 : ℕ), eventually_ge_atTop (3 ^ j + 1 : ℕ), eventually_ge_atTop h]
    with X h₀ h₁ hX hlarge hh
  calc
    sqLoss h j X ≤ mean2 X (repeatedCharge j X 0) + mean2 X (repeatedCharge j X h) :=
      sqLoss_le_charges hj hX (by omega) hh
    _ ≤ ε / 2 + ε / 2 := add_le_add h₀ h₁
    _ = ε := by ring

end MasterPackage.HardyLittlewood.RoughFourth
