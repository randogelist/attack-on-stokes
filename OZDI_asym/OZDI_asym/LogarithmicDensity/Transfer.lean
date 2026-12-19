import OZDI_asym.LogarithmicDensity.Abel
import OZDI_asym.LogarithmicDensity.Average
import Mathlib.Order.LiminfLimsup

/-!
# From bounds on prefixes to a lower logarithmic density

A finite exceptional prefix only changes the unnormalized sums by a
constant. The finite Abel inequality then compares the two means.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.LogarithmicDensity

open Filter

private theorem finite_exception (a b : ℕ → ℝ) (h : ∀ᶠ n in atTop, a n ≤ b n) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ Finset.Icc 1 N, a i) ≤ (∑ i ∈ Finset.Icc 1 N, b i) + C := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  refine ⟨(∑ i ∈ Finset.Icc 1 k, a i) - (∑ i ∈ Finset.Icc 1 k, b i), ?_⟩
  filter_upwards [eventually_ge_atTop k] with N hN
  induction N, hN using Nat.le_induction with
  | base => linarith
  | succ N hN ih =>
    rw [sum_prefix_step a N, sum_prefix_step b N]
    linarith only [ih, hk (N + 1) (by omega)]

/-- Any positive tolerance is ultimately sufficient after normalization. -/
theorem mean_le_of_prefix {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      g n ≤ (∑ i ∈ Finset.Icc 1 n, f i) / (n : ℝ) + ε)
    (η : ℝ) (hη : 0 < η) : ∀ᶠ N : ℕ in atTop, mean g N ≤ mean f N + η := by
  have hh : 0 < η / 2 := half_pos hη
  obtain ⟨C, hC⟩ := finite_exception (fun n => g n / (n : ℝ))
    (fun n => (∑ i ∈ Finset.Icc 1 n, f i) / (n : ℝ) / n + η / 2 * (1 / (n : ℝ))) (by
      filter_upwards [h (η / 2) hh] with n hn
      simpa only [add_div, ← mul_div_assoc, mul_one] using
        (div_le_div_of_nonneg_right hn (Nat.cast_nonneg n : (0 : ℝ) ≤ n)))
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop ((C + 2 + η / 2) / (η / 2))] with N hsum hN hone hlarge
  change 1 ≤ Real.log (N : ℝ) at hone
  change (C + 2 + η / 2) / (η / 2) ≤ Real.log (N : ℝ) at hlarge
  have hl := zero_lt_one.trans_le hone
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcost := (div_le_iff₀ hh).mp hlarge
  have hharm := mul_le_mul_of_nonneg_left (harmonic_upper N hN) hh.le
  unfold mean
  apply (div_le_iff₀ hl).mpr
  rw [add_mul, div_mul_cancel₀ _ hl.ne']
  linarith only [hsum, hcost, hharm, abel_upper f hf hu N]

/-- Passing all strict lower bounds avoids assuming either mean converges. -/
theorem lower_transfer {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      g n ≤ (∑ i ∈ Finset.Icc 1 n, f i) / (n : ℝ) + ε)
    {x : ℝ} (hx : ∀ y : ℝ, y < x → ∀ᶠ N : ℕ in atTop, y < mean g N) :
    x ≤ liminf (mean f) atTop := by
  have hb : IsBoundedUnder (· ≥ ·) atTop (mean f) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (mean_nonneg hf))
  apply (le_liminf_iff (mean_bdd hu).isCoboundedUnder_ge hb).mpr
  intro y hy
  obtain ⟨z, hyz, hzx⟩ := exists_between hy
  filter_upwards [hx z hzx, mean_le_of_prefix hf hu h (z - y) (sub_pos.mpr hyz)]
    with N hz hle
  linarith only [hz, hle]

end Secondgen.Admission.OZDIAsym.LogarithmicDensity

end
