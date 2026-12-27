import HLChan.PrimeRoot.Spine.ScoreTransfer

/-!
Qualitative calibration at width t². A single bound with exponent 1/2
forces every admissible center, after division by t², to be within
O(t^(-1/2)) of the normalized ordinary family mean.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Filter
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

def MeanLimit (k : ℕ) : Prop :=
  Tendsto (fun t : ℕ => (∑ D ∈ family k (t ^ 2), idealScore t D) /
    (((family k (t ^ 2)).card : ℝ) * (t : ℝ) ^ 2)) atTop (𝓝 1)

def CenterLimit (k : ℕ) : Prop :=
  ∀ m : ℕ → ℝ, (∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    familyMass k (t ^ 2) (idealScore t) (m t) ≤ C * sparseBudget k t (t ^ 2) (1 / 2)) →
    Tendsto (fun t : ℕ => m t / (t : ℝ) ^ 2) atTop (𝓝 1)

/-- The finite estimate is uniform in the center and the score function. -/
theorem mean_center_gap {k t : ℕ} (ht : 1 ≤ t) {C K : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hsize : ((t ^ 2 : ℕ) : ℝ) ^ k ≤ K * ((family k (t ^ 2)).card : ℝ))
    (f : Finset ℕ → ℝ) (c : ℝ)
    (hmass : familyMass k (t ^ 2) f c ≤ C * sparseBudget k t (t ^ 2) (1 / 2)) :
    ((∑ D ∈ family k (t ^ 2), f D) / (((family k (t ^ 2)).card : ℝ) * (t : ℝ) ^ 2) -
      c / (t : ℝ) ^ 2) ^ 2 * (t : ℝ) ≤ C * K := by
  let S := family k (t ^ 2)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hn : 0 < (S.card : ℝ) := by
    have ht2 : 0 < ((t ^ 2 : ℕ) : ℝ) ^ k := by
      rw [Nat.cast_pow]
      exact pow_pos (pow_pos ht' 2) k
    have hp : 0 < K * (S.card : ℝ) := ht2.trans_le hsize
    by_contra! hn
    exact (not_le_of_gt hp) (mul_nonpos_of_nonneg_of_nonpos hK.le hn)
  have hb : familyMass k (t ^ 2) f c ≤
      C * ((t : ℝ) ^ 2 * (t : ℝ) * (K * (S.card : ℝ))) := by
    refine hmass.trans ?_
    unfold sparseBudget
    rw [Real.rpow_add (pow_pos ht' 2), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq ht'.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (by positivity)) hC.le
  have hcs : (∑ D ∈ S, (f D - c)) ^ 2 ≤ (S.card : ℝ) * familyMass k (t ^ 2) f c := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, familyMass, S]
      using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun D => f D - c)
  have hd : 0 < (S.card : ℝ) * (t : ℝ) ^ 2 := by positivity
  have he : ((S.card : ℝ) * (t : ℝ) ^ 2) *
      ((∑ D ∈ S, f D) / ((S.card : ℝ) * (t : ℝ) ^ 2) - c / (t : ℝ) ^ 2) =
      ∑ D ∈ S, (f D - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      mul_div_cancel₀ _ hd.ne', mul_assoc, mul_div_cancel₀ _ (pow_pos ht' 2).ne']
  change ((∑ D ∈ S, f D) / ((S.card : ℝ) * (t : ℝ) ^ 2) -
    c / (t : ℝ) ^ 2) ^ 2 * (t : ℝ) ≤ C * K
  apply (mul_le_mul_iff_right₀ (pow_pos hd 2)).mp
  rw [← mul_assoc, ← mul_pow, he]
  exact (mul_le_mul_of_nonneg_right
    (hcs.trans (mul_le_mul_of_nonneg_left hb hn.le)) ht'.le).trans_eq (by ring)

theorem centerLimit_of_mean {k : ℕ} (hk : 2 ≤ k) (hm : MeanLimit k) : CenterLimit k := by
  intro m h
  obtain ⟨C, hC, hmass⟩ := h
  obtain ⟨K, hK, hsize⟩ := family_size k hk
  let a (t : ℕ) := (∑ D ∈ family k (t ^ 2), idealScore t D) /
    (((family k (t ^ 2)).card : ℝ) * (t : ℝ) ^ 2)
  have ha : Tendsto a atTop (𝓝 1) := hm
  have hd : Tendsto (fun t : ℕ => a t - m t / (t : ℝ) ^ 2) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C * K / ε ^ 2)
    filter_upwards [hmass, eventually_ge_atTop (firstWidth k), eventually_ge_atTop N]
      with t hb ht htN
    have ht1 : 1 ≤ t := (show 1 ≤ firstWidth k from firstWidth_pos hk).trans ht
    have ht2 : firstWidth k ≤ t ^ 2 :=
      ht.trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ ht1)
    have hgap : (a t - m t / (t : ℝ) ^ 2) ^ 2 * (t : ℝ) ≤ C * K :=
      mean_center_gap ht1 hC hK (hsize _ ht2) _ _ hb
    have hlt : C * K < (t : ℝ) * ε ^ 2 :=
      (div_lt_iff₀ (pow_pos hε 2)).mp (hN.trans_le (by exact_mod_cast htN))
    rw [Real.dist_eq, sub_zero]
    by_contra! hbad
    have hsq := pow_le_pow_left₀ hε.le hbad 2
    rw [sq_abs] at hsq
    rw [mul_comm] at hgap
    exact (not_le_of_gt hlt) ((mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg t)).trans hgap)
  have hl := ha.sub hd
  rw [sub_zero] at hl
  refine hl.congr' (Eventually.of_forall ?_)
  intro t
  change a t - (a t - m t / (t : ℝ) ^ 2) = m t / (t : ℝ) ^ 2
  ring

end MasterPackage.HardyLittlewood.PrimeRoot
