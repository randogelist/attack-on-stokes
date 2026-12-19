import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBTier
import OZDI_asym.LogarithmicDensity.Average
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Logarithmic averages of real sequences

Use the positive indices 1 through n and the project's normalization
by log n. The constant sequence one has average tending to one.
A finite change contributes a fixed numerator divided by log n.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter OZDIAsym.LogarithmicDensity
open scoped Topology

def logAverage (f : ℕ → ℝ) (n : ℕ) : ℝ := mean f n

theorem logAverage_mono {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) (n : ℕ) :
    logAverage f n ≤ logAverage g n := by
  by_cases hn : n = 0
  · simp [hn, logAverage, mean]
  unfold logAverage mean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) ?_
  · intro j _
    exact div_le_div_of_nonneg_right (h j) (Nat.cast_nonneg _)
  · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))

/-- At any fixed averaging length only finitely many coordinate limits are needed. -/
theorem logAverage_fixed_limit {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (hf : ∀ j, Tendsto (fun k => F k j) atTop (𝓝 (f j))) (n : ℕ) :
    Tendsto (fun k => logAverage (F k) n) atTop (𝓝 (logAverage f n)) := by
  unfold logAverage mean
  exact (tendsto_finsetSum (f := fun j k => F k j / (j : ℝ))
    (a := fun j => f j / (j : ℝ)) (Finset.Icc 1 n)
    (fun j _ => (hf j).div_const (j : ℝ))).div_const (Real.log n)

private theorem fixed_div_log (C : ℝ) :
    Tendsto (fun n : ℕ => C / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop hl

theorem logAverage_one_tendsto :
    Tendsto (logAverage (fun _ => 1)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => logAverage (fun _ => 1) n - 1) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (fixed_div_log 1)
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
      have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
      have hl : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log (zero_lt_one.trans hn') (Nat.cast_le.mpr (Nat.le_succ n))
      rw [sub_nonneg, logAverage, mean, le_div_iff₀ (Real.log_pos hn'), one_mul]
      refine (hl.trans (log_add_one_le_harmonic n)).trans_eq ?_
      simp [harmonic_eq_sum_Icc, one_div]
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
      have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
      have hl := Real.log_pos hn'
      have hu := div_le_div_of_nonneg_right (harmonic_upper n hn.le) hl.le
      rw [add_div, div_self hl.ne'] at hu
      rw [sub_le_iff_le_add]
      exact hu
  simpa only [sub_add_cancel, zero_add] using ht.add_const (1 : ℝ)

theorem logAverage_tendsto_of_eventually_constant {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ᶠ j in atTop, f j = a) : Tendsto (logAverage f) atTop (𝓝 a) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  let D := ∑ j ∈ Finset.Icc 1 M, (f j - a) / (j : ℝ)
  have ht := (fixed_div_log D).add (logAverage_one_tendsto.const_mul a)
  rw [mul_one, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop M] with n hn
  have he : D = ∑ j ∈ Finset.Icc 1 n, (f j - a) / (j : ℝ) := by
    unfold D
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      obtain ⟨hj₁, hjM⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨hj₁, hjM.trans hn⟩
    · intro j hj hnot
      have hj₁ := (Finset.mem_Icc.mp hj).1
      have hlt : M < j := lt_of_not_ge fun hjM => hnot (Finset.mem_Icc.mpr ⟨hj₁, hjM⟩)
      rw [hM j hlt.le, sub_self, zero_div]
  change D / Real.log n + a * logAverage (fun _ => 1) n = logAverage f n
  unfold logAverage mean
  rw [he, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply congrArg (fun r : ℝ => r / Real.log n)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_div_assoc, mul_one, ← add_div, sub_add_cancel]

/-- A lower bound on the tail passes to any strictly smaller bound on the averages. -/
theorem logAverage_eventually_gt {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ᶠ j in atTop, a ≤ f j) (hba : b < a) :
    ∀ᶠ n in atTop, b < logAverage f n := by
  let g (j : ℕ) := min (f j) a
  have he : ∀ᶠ j in atTop, g j = a := h.mono fun _ hj => min_eq_right hj
  have ht : ∀ᶠ n in atTop, b < logAverage g n :=
    (logAverage_tendsto_of_eventually_constant he).eventually (Ioi_mem_nhds hba)
  exact ht.mono fun n hn =>
    hn.trans_le (logAverage_mono (f := g) (g := f) (fun _ => min_le_left _ _) n)

theorem logAverage_eventually_lt {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ᶠ j in atTop, f j ≤ a) (hab : a < b) :
    ∀ᶠ n in atTop, logAverage f n < b := by
  let g (j : ℕ) := max (f j) a
  have he : ∀ᶠ j in atTop, g j = a := h.mono fun _ hj => max_eq_right hj
  have ht : ∀ᶠ n in atTop, logAverage g n < b :=
    (logAverage_tendsto_of_eventually_constant he).eventually (Iio_mem_nhds hab)
  exact ht.mono fun n hn =>
    (logAverage_mono (f := f) (g := g) (fun _ => le_max_left _ _) n).trans_lt hn

theorem logAverage_tendsto {f : ℕ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (logAverage f) atTop (𝓝 a) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨q, hbq, hqa⟩ := exists_between hb
    have ht : ∀ᶠ j in atTop, q < f j := h.eventually (Ioi_mem_nhds hqa)
    exact logAverage_eventually_gt (ht.mono fun _ hj => hj.le) hbq
  · intro b hb
    obtain ⟨q, haq, hqb⟩ := exists_between hb
    have ht : ∀ᶠ j in atTop, f j < q := h.eventually (Iio_mem_nhds haq)
    exact logAverage_eventually_lt (ht.mono fun _ hj => hj.le) hqb

#print axioms logAverage_mono
#print axioms logAverage_fixed_limit
#print axioms logAverage_one_tendsto
#print axioms logAverage_tendsto_of_eventually_constant
#print axioms logAverage_eventually_gt
#print axioms logAverage_eventually_lt
#print axioms logAverage_tendsto

end Secondgen.Admission.OddURH

end
