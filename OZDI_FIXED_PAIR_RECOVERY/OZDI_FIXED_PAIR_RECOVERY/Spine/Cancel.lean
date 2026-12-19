import OZDI_FIXED_PAIR_RECOVERY.Spine.Exp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find

/-! Cancellation of a fixed analytic factor in the Taylor coefficients.
The factor may vanish to any finite order at zero. -/

open Filter Topology

namespace OZDI.FixedPair

theorem Stable.congr_of_eventuallyEq {σ : ℂ ≃+* ℂ} {f g : ℂ → ℂ}
    (hf : Stable σ f) (he : f =ᶠ[𝓝 (0 : ℂ)] g) : Stable σ g := by
  refine ⟨hf.1.congr he, hf.1.congr he, fun n => ?_⟩
  rw [← he.iteratedDeriv_eq n]
  exact hf.2.2 n

/-- At order n + m, where m is the order of the first nonzero derivative
of g, the only term still to be compared is the one containing f at order n. -/
theorem stable_cancel (σ : ℂ ≃+* ℂ) (f g : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : Stable σ g)
    (hne : ∃ n : ℕ, iteratedDeriv n g 0 ≠ 0) (h : Stable σ (f * g)) :
    Stable σ f := by
  classical
  let m := Nat.find hne
  have hm : iteratedDeriv m g 0 ≠ 0 := Nat.find_spec hne
  have hzero (i : ℕ) (hi : i < m) : iteratedDeriv i g 0 = 0 := by
    by_contra hn
    exact Nat.find_min hne hi hn
  refine ⟨hf, hf, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hp := h.2.2 (n + m)
    rw [iteratedDeriv_mul (n := n + m) hf.contDiffAt hg.1.contDiffAt] at hp
    simp only [map_sum, map_mul, map_natCast, hg.2.2] at hp
    let d : ℕ → ℂ := fun i =>
      ((n + m).choose i : ℂ) * σ (iteratedDeriv i f 0) * iteratedDeriv (n + m - i) g 0 -
      ((n + m).choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (n + m - i) g 0
    have hsum : ∑ i ∈ Finset.range (n + m + 1), d i = 0 := by
      dsimp only [d]
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hp
    have hoff : ∀ i ∈ Finset.range (n + m + 1), i ≠ n → d i = 0 := by
      intro i hi hin
      rcases lt_or_gt_of_ne hin with hlt | hgt
      · dsimp only [d]
        rw [ih i hlt, sub_self]
      · have hib := Finset.mem_range.mp hi
        have hsmall : n + m - i < m := by omega
        dsimp only [d]
        rw [hzero _ hsmall, mul_zero, mul_zero, sub_self]
    have hn : n ∈ Finset.range (n + m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem n hn hoff] at hsum
    dsimp only [d] at hsum
    rw [show n + m - n = m by omega] at hsum
    have hc : ((n + m).choose n : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    exact mul_left_cancel₀ hc (mul_right_cancel₀ hm (sub_eq_zero.mp hsum))

end OZDI.FixedPair
