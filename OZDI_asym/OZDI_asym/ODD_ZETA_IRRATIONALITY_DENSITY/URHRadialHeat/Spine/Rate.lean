import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Negative-part exponential rate on prescribed blocks

The normalization is taken separately at each sample. No lower bound on
the density of the starting indices, or upper bound on block length, is used.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

def score (P : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (1 + max (-P n) 0) / (n : ℝ)

@[simp] theorem score_zero (P : ℕ → ℝ) : score P 0 = 0 := by
  simp [score]

theorem score_nonneg (P : ℕ → ℝ) (n : ℕ) : 0 ≤ score P n :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (le_max_right _ _))) (Nat.cast_nonneg n)

/-- The extra sample at zero has score zero, so it leaves every nonempty
block maximum unchanged and defines the empty block's score as zero. -/
def blockScore (P : ℕ → ℝ) (N J : ℕ) : ℝ :=
  (Finset.range (J + 1)).sup' Finset.nonempty_range_add_one (fun k => score P (k * N))

theorem score_le_blockScore (P : ℕ → ℝ) (N : ℕ) {k J : ℕ} (h : k ≤ J) :
    score P (k * N) ≤ blockScore P N J :=
  Finset.le_sup' (fun i => score P (i * N)) (Finset.mem_range_succ_iff.mpr h)

theorem blockScore_nonneg (P : ℕ → ℝ) (N J : ℕ) : 0 ≤ blockScore P N J :=
  (score_nonneg P _).trans (score_le_blockScore P N (Nat.zero_le J))

theorem blockScore_le {P : ℕ → ℝ} {N J : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ J → score P (k * N) ≤ a) : blockScore P N J ≤ a := by
  unfold blockScore
  refine Finset.sup'_le _ _ ?_
  intro k hk
  by_cases h0 : k = 0
  · simpa only [h0, zero_mul, score_zero] using ha
  exact h k (Nat.pos_of_ne_zero h0) (Finset.mem_range_succ_iff.mp hk)

private theorem eventually_score_lt {P : ℕ → ℝ} {β a : ℝ}
    (hβ : 0 ≤ β) (ha : β < a)
    (hi : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |P n| ≤ Real.exp ((β + ε) * (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, score P n < a := by
  obtain ⟨b, hb, hba⟩ := exists_between ha
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log 2 / (a - b))
  filter_upwards [hi (b - β) (sub_pos.mpr hb), eventually_ge_atTop M,
    eventually_gt_atTop (0 : ℕ)] with n hn hm hn0
  rw [show β + (b - β) = b by linarith] at hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hg : Real.log 2 < (n : ℝ) * (a - b) :=
    (div_lt_iff₀ (sub_pos.mpr hba)).mp (hM.trans_le (Nat.cast_le.mpr hm))
  have he : 1 ≤ Real.exp (b * (n : ℝ)) :=
    Real.one_le_exp (mul_nonneg (hβ.trans hb.le) hn'.le)
  have hd : max (-P n) 0 ≤ Real.exp (b * (n : ℝ)) :=
    max_le ((neg_le_abs _).trans hn) (Real.exp_pos _).le
  have hlog := Real.log_le_log
    (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right (-P n) 0))
    (show 1 + max (-P n) 0 ≤ 2 * Real.exp (b * (n : ℝ)) by linarith only [he, hd])
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [score, div_lt_iff₀ hn']
  linarith only [hlog, hg]

private theorem eventually_lt_score {P : ℕ → ℝ} {β a c : ℝ} (ha : a < β) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, P n ≤ -(c * Real.exp (β * (n : ℝ))) → a < score P n := by
  obtain ⟨M, hM⟩ := exists_nat_gt (-Real.log c / (β - a))
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop (0 : ℕ)] with n hm hn0
  intro hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hg : -Real.log c < (n : ℝ) * (β - a) :=
    (div_lt_iff₀ (sub_pos.mpr ha)).mp (hM.trans_le (Nat.cast_le.mpr hm))
  have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos (β * (n : ℝ))))
    (show c * Real.exp (β * (n : ℝ)) ≤ 1 + max (-P n) 0 by
      linarith only [hn, le_max_left (-P n) 0])
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [score, lt_div_iff₀ hn']
  linarith only [hlog, hg]

private theorem le_sample {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : n ≤ k * n := by
  simpa only [one_mul] using Nat.mul_le_mul_right n hk

/-- A fixed width suffices once the negative exponential reading occurs
among the first `K` multiples of each large starting point. -/
theorem blockScore_tendsto_fixed {P : ℕ → ℝ} {β : ℝ} {K : ℕ} (hβ : 0 ≤ β)
    (hi : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |P n| ≤ Real.exp ((β + ε) * (n : ℝ)))
    (lo : 0 < β → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
        P (k * n) ≤ -(c * Real.exp (β * ((k * n : ℕ) : ℝ))))
    {N J : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hJ : ∀ᶠ l in atTop, K ≤ J l) :
    Tendsto (fun l => blockScore P (N l) (J l)) atTop (𝓝 β) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    rcases hβ.eq_or_lt with hz | hp
    · exact Eventually.of_forall fun l =>
        (ha.trans_eq hz.symm).trans_le (blockScore_nonneg P (N l) (J l))
    obtain ⟨c, hc, hlow⟩ := lo hp
    obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_lt_score (P := P) ha hc)
    filter_upwards [hN.eventually hlow, hN.eventually_ge_atTop M, hJ] with l hl hn hj
    obtain ⟨k, hk, hkK, hp'⟩ := hl
    exact (hM _ (hn.trans (le_sample hk _)) hp').trans_le
      (score_le_blockScore P (N l) (hkK.trans hj))
  · intro a ha
    obtain ⟨b, hb, hba⟩ := exists_between ha
    obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_score_lt hβ hb hi)
    filter_upwards [hN.eventually_ge_atTop M] with l hl
    refine lt_of_le_of_lt (blockScore_le (hβ.trans hb.le) ?_) hba
    intro k hk _
    exact (hM _ (hl.trans (le_sample hk _))).le

/-- Equation (102.2) when both the starting indices and the widths tend
to infinity. The width needed at a positive rate can be unknown. -/
theorem blockScore_tendsto {P : ℕ → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hi : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |P n| ≤ Real.exp ((β + ε) * (n : ℝ)))
    (lo : 0 < β → ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧
        P (k * n) ≤ -(c * Real.exp (β * ((k * n : ℕ) : ℝ))))
    {N J : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop) :
    Tendsto (fun l => blockScore P (N l) (J l)) atTop (𝓝 β) := by
  by_cases hp : 0 < β
  · obtain ⟨K, hK⟩ := lo hp
    exact blockScore_tendsto_fixed hβ hi (fun _ => hK) hN (hJ.eventually_ge_atTop K)
  · exact blockScore_tendsto_fixed (K := 0) hβ hi (fun h => False.elim (hp h)) hN
      (Eventually.of_forall fun l => Nat.zero_le (J l))

/-- Even a one-sided eventual lower bound gives rate zero for every
choice of widths, including bounded widths. -/
theorem blockScore_tendsto_of_lower {P : ℕ → ℝ} {B : ℝ}
    (hP : ∀ᶠ n : ℕ in atTop, B ≤ P n)
    {N J : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun l => blockScore P (N l) (J l)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun l => ha.trans_le (blockScore_nonneg P (N l) (J l))
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  obtain ⟨M, hM⟩ := eventually_atTop.mp hP
  obtain ⟨D, hD⟩ := exists_nat_gt (Real.log (1 + max (-B) 0) / b)
  filter_upwards [hN.eventually_ge_atTop M, hN.eventually_ge_atTop D,
    hN.eventually_gt_atTop 0] with l hm hd hn
  refine lt_of_le_of_lt (blockScore_le hb.le ?_) hba
  intro k hk _
  have hkn := le_sample hk (N l)
  have hpos : 0 < ((k * N l : ℕ) : ℝ) := Nat.cast_pos.mpr (hn.trans_le hkn)
  have hlog := Real.log_le_log
    (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right (-P (k * N l)) 0))
    (add_le_add (le_refl (1 : ℝ))
      (max_le_max (neg_le_neg (hM _ (hm.trans hkn))) (le_refl (0 : ℝ))))
  have hg := (div_lt_iff₀ hb).mp (hD.trans_le (Nat.cast_le.mpr (hd.trans hkn)))
  rw [score, div_le_iff₀ hpos]
  exact hlog.trans (hg.le.trans_eq (mul_comm _ _))

/-- In particular, a finite limiting heat reading forces rate zero. -/
theorem blockScore_tendsto_of_tendsto {P : ℕ → ℝ} {L : ℝ}
    (hP : Tendsto P atTop (𝓝 L)) {N J : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun l => blockScore P (N l) (J l)) atTop (𝓝 0) := by
  have h := (tendsto_order.mp hP).1 (L - 1) (by linarith)
  exact blockScore_tendsto_of_lower (J := J) (h.mono fun _ hn => hn.le) hN

#print axioms blockScore_tendsto_fixed
#print axioms blockScore_tendsto
#print axioms blockScore_tendsto_of_lower
#print axioms blockScore_tendsto_of_tendsto

end Secondgen.Admission.OddURH.RadialHeat

end
