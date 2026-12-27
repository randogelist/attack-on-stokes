import HLChan.PrimeRoot.Spine.Average

/-!
Calibration from the ratio of the two totals. The reference second moment
controls the cost of changing from the unweighted family variance to a
weighted mean. No pointwise lower bound on the weights beyond positivity
is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

def AggregateLimit (k : ℕ) : Prop :=
  (Tendsto (fun t : ℕ =>
    (∑ D ∈ family k (t ^ 2), (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ)) /
      (∑ D ∈ family k (t ^ 2), expectedHits D (t ^ 2))) atTop (𝓝 1)) ∧
  ∃ L : ℝ, 0 < L ∧ ∀ᶠ t : ℕ in atTop,
    ((t ^ 2 : ℕ) : ℝ) ^ k * (∑ D ∈ family k (t ^ 2), (expectedHits D (t ^ 2)) ^ 2) ≤
      L * (∑ D ∈ family k (t ^ 2), expectedHits D (t ^ 2)) ^ 2

/-- Finite weighted Cauchy estimate, with the same power of t as for the ordinary mean. -/
theorem aggregate_center_gap {k t : ℕ} (ht : 1 ≤ t) (hne : (family k (t ^ 2)).Nonempty)
    (hpos : ∀ D ∈ family k (t ^ 2), 0 < expectedHits D (t ^ 2))
    {C L : ℝ} (hC : 0 < C)
    (hweight : ((t ^ 2 : ℕ) : ℝ) ^ k *
        (∑ D ∈ family k (t ^ 2), (expectedHits D (t ^ 2)) ^ 2) ≤
      L * (∑ D ∈ family k (t ^ 2), expectedHits D (t ^ 2)) ^ 2)
    (c : ℝ)
    (hmass : familyMass k (t ^ 2) (idealScore t) c ≤ C * sparseBudget k t (t ^ 2) (1 / 2)) :
    ((∑ D ∈ family k (t ^ 2), (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ)) /
      (∑ D ∈ family k (t ^ 2), expectedHits D (t ^ 2)) -
      c / (t : ℝ) ^ 2) ^ 2 * (t : ℝ) ≤ C * L := by
  let S := family k (t ^ 2)
  let w (D : Finset ℕ) := expectedHits D (t ^ 2)
  let W := ∑ D ∈ S, w D
  let P := ∑ D ∈ S, (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ)
  let Q := ∑ D ∈ S, w D ^ 2
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  have hw : 0 < W := Finset.sum_pos hpos hne
  have hq : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod : (∑ D ∈ S, w D * idealScore t D) = (t : ℝ) ^ 2 * P := by
    unfold P
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro D hD
    exact mul_div_cancel₀ _ (hpos D hD).ne'
  have he : (W * (t : ℝ) ^ 2) * (P / W - c / (t : ℝ) ^ 2) =
      ∑ D ∈ S, w D * (idealScore t D - c) := by
    have hs : (∑ D ∈ S, w D * (idealScore t D - c)) = (t : ℝ) ^ 2 * P - W * c := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hprod, ← Finset.sum_mul]
    rw [hs, mul_sub, mul_right_comm W _ (P / W), mul_div_cancel₀ _ hw.ne',
      mul_assoc W, mul_div_cancel₀ _ (pow_pos ht' 2).ne', mul_comm P]
  have hcs : (∑ D ∈ S, w D * (idealScore t D - c)) ^ 2 ≤
      Q * familyMass k (t ^ 2) (idealScore t) c :=
    Finset.sum_mul_sq_le_sq_mul_sq S w (fun D => idealScore t D - c)
  have hb : familyMass k (t ^ 2) (idealScore t) c ≤
      C * ((t : ℝ) ^ 2 * (t : ℝ) * ((t ^ 2 : ℕ) : ℝ) ^ k) := by
    unfold sparseBudget at hmass
    rw [Real.rpow_add (pow_pos ht' 2), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq ht'.le] at hmass
    exact hmass
  change ((t ^ 2 : ℕ) : ℝ) ^ k * Q ≤ L * W ^ 2 at hweight
  change (P / W - c / (t : ℝ) ^ 2) ^ 2 * (t : ℝ) ≤ C * L
  apply (mul_le_mul_iff_right₀ (pow_pos (mul_pos hw (pow_pos ht' 2)) 2)).mp
  rw [← mul_assoc, ← mul_pow, he]
  calc
    _ ≤ Q * (C * ((t : ℝ) ^ 2 * (t : ℝ) * ((t ^ 2 : ℕ) : ℝ) ^ k)) * (t : ℝ) :=
      mul_le_mul_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_left hb hq)) ht'.le
    _ = C * (t : ℝ) ^ 4 * (((t ^ 2 : ℕ) : ℝ) ^ k * Q) := by ring
    _ ≤ C * (t : ℝ) ^ 4 * (L * W ^ 2) := mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = _ := by ring

theorem centerLimit_of_aggregate {k : ℕ}
    (hpos : ∀ᶠ t : ℕ in atTop, ∀ D ∈ family k (4 * t ^ 2), 0 < expectedHits D (t ^ 2))
    (hk : 2 ≤ k) (hm : AggregateLimit k) : CenterLimit k := by
  intro m h
  obtain ⟨C, hC, hmass⟩ := h
  obtain ⟨hmean, L, _, hweight⟩ := hm
  let a (t : ℕ) := (∑ D ∈ family k (t ^ 2), (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ)) /
    (∑ D ∈ family k (t ^ 2), expectedHits D (t ^ 2))
  have ha : Tendsto a atTop (𝓝 1) := hmean
  have hd : Tendsto (fun t : ℕ => a t - m t / (t : ℝ) ^ 2) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C * L / ε ^ 2)
    filter_upwards [hmass, hweight, hpos, eventually_ge_atTop (firstWidth k),
      eventually_ge_atTop N] with t hb hw hp ht htN
    have ht1 : 1 ≤ t := (show 1 ≤ firstWidth k from firstWidth_pos hk).trans ht
    have ht2 : firstWidth k ≤ t ^ 2 :=
      ht.trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ ht1)
    have hne : (family k (t ^ 2)).Nonempty := by
      apply Finset.card_pos.mp
      by_contra! hz
      have hh := family_size_nat k hk (t ^ 2) ht2
      rw [show (family k (t ^ 2)).card = 0 by omega, Nat.mul_zero] at hh
      exact (not_le_of_gt (pow_pos ((firstWidth_pos hk).trans_le ht2) k)) hh
    have hsmall (D : Finset ℕ) (hD : D ∈ family k (t ^ 2)) : 0 < expectedHits D (t ^ 2) :=
      hp D (family_mono k (show t ^ 2 ≤ 4 * t ^ 2 by omega) hD)
    have hgap : (a t - m t / (t : ℝ) ^ 2) ^ 2 * (t : ℝ) ≤ C * L :=
      aggregate_center_gap ht1 hne hsmall hC hw (m t) hb
    have hlt : C * L < (t : ℝ) * ε ^ 2 :=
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
