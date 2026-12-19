import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Actual
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Spine.Counting
import Mathlib.Analysis.SpecificLimits.Basic

/-! Relate the actual count to the centered values and prove the converse using P = 1. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddDensity

open Filter
open scoped Classical Topology

theorem odd_iff_centered (j : ℕ) :
    (∀ q : ℚ, riemannZeta ((2 * j + 3 : ℕ) : ℂ) ≠ (q : ℂ)) ↔ Irrational (centered j) := by
  constructor
  · intro h
    rintro ⟨q, hq⟩
    apply h (q + 1)
    rw [Rat.cast_add, Rat.cast_one, ← sub_eq_iff_eq_add, ← centered_eq, ← hq,
      Complex.ofReal_ratCast]
  · intro h q he
    apply h
    refine ⟨q - 1, ?_⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast, Rat.cast_sub, Rat.cast_one, centered_eq, he]

theorem odd_count_eq (N : ℕ) : oddIrrCount N = irrCount N := by
  unfold oddIrrCount irrCount
  exact congrArg Finset.card (Finset.filter_congr (fun j _ => odd_iff_centered j))

/-- A single sequence must meet both asymptotic conditions. -/
def HasSmallCovers : Prop :=
  ∃ P : ℕ → Polynomial ℤ, (∀ n, P n ≠ 0) ∧
    Tendsto (fun n => (missed (P n) n : ℝ) / n) atTop (𝓝 0) ∧
    Tendsto (fun n => logHeight (P n) / (n : ℝ) ^ 2) atTop (𝓝 0)

theorem one_misses_all (N : ℕ) : missed 1 N = (rationalSites N).card := by
  unfold missed
  rw [Finset.filter_true_of_mem]
  intro j _
  simp [vanishes]

theorem covers_of_density_one
    (hd : Tendsto (fun n => (irrCount n : ℝ) / n) atTop (𝓝 1)) :
    HasSmallCovers := by
  refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_, ?_⟩
  · have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hone.sub hd
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have he : (irrCount n : ℝ) + ((rationalSites n).card : ℝ) = n := by
      exact_mod_cast partition_count n
    change 1 - (irrCount n : ℝ) / n = (missed 1 n : ℝ) / n
    rw [one_misses_all, sub_eq_iff_eq_add, ← add_div, add_comm, he, div_self hn'.ne']
  · have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    simpa only [div_div, sq] using
      (tendsto_const_div_atTop_nhds_zero_nat (logHeight 1)).div_atTop hn

end Secondgen.Admission.OZDIAsym.OddDensity

end
