import HLChan.PrimeRoot.Spine.Sparse

/-!
The uniform count loss in (249). A start with a small ancestor is
determined by a shift, the ancestor and the iteration depth. For a fixed
pair of shifts the quotient in (248) recovers the remaining bad starts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

/-- Each step at least doubles the current odd prime. -/
theorem iterate_step_growth {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (a : ℕ) :
    2 ^ a * p ≤ step^[a] p := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    have h := along_step hp hp3
    have hdouble : 2 * p ≤ step p := by
      obtain ⟨d, b, hb, hbd, he⟩ := h
      rw [he]
      exact (Nat.mul_le_mul_right p (show 2 ≤ d + 1 by omega)).trans (Nat.le_add_right _ _)
    rw [Function.iterate_succ_apply, pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hdouble).trans
      (ih (step_prime hp3) (hp3.trans h.lt.le))

/-- The power cutoff works for every ancestor, regardless of minimality. -/
theorem depth_lt {p a t L : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hL : 9 * t ^ 2 < 2 ^ L) (hq : step^[a] p ≤ 9 * t ^ 2) : a < L := by
  by_contra h
  have hpow : (2 : ℕ) ^ L ≤ 2 ^ a :=
    pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (by omega)
  have hg : 2 ^ a ≤ step^[a] p :=
    (Nat.le_mul_of_pos_right _ hp.pos).trans (iterate_step_growth hp hp3 a)
  exact (not_le.mpr hL) (hpow.trans (hg.trans hq))

private def ancestorStarts (t L : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (D ×ˢ (Finset.Icc 1 (2 * t) ×ˢ Finset.range L)).image
    (fun z => step^[z.2.2] z.2.1 - z.1)

private def relatedStarts (t : ℕ) (D : Finset ℕ) : Finset ℕ :=
  ((D ×ˢ D) ×ˢ Finset.Icc 1 (3 * t)).image
    (fun z => (z.1.2 - z.1.1 - 1) / z.2 - z.1.1)

private theorem ancestorStarts_card (t L : ℕ) (D : Finset ℕ) :
    (ancestorStarts t L D).card ≤ D.card * (2 * t * L) := by
  unfold ancestorStarts
  refine Finset.card_image_le.trans_eq ?_
  simp only [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]

private theorem relatedStarts_card (t : ℕ) (D : Finset ℕ) :
    (relatedStarts t D).card ≤ D.card * D.card * (3 * t) := by
  unfold relatedStarts
  refine Finset.card_image_le.trans_eq ?_
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]

private theorem big_origin_of_avoid {D : Finset ℕ} {n t L d : ℕ}
    (ht : 1 ≤ t) (hL : 9 * t ^ 2 < 2 ^ L) (hn : 3 * t < n) (hnx : n ≤ t ^ 2)
    (hd : d ∈ D) (hdu : d ≤ 8 * t ^ 2) (hq : (n + d).Prime)
    (h : n ∉ ancestorStarts t L D) : largeOrigin t (n + d) := by
  refine ⟨hq, by omega, ?_⟩
  intro p hp hpr a _ he
  obtain ⟨hp3, hpt⟩ := Finset.mem_Icc.mp hp
  have ha := depth_lt (a := a) hpr hp3 hL (by rw [he]; omega)
  have hpI : p ∈ Finset.Icc 1 (2 * t) := Finset.mem_Icc.mpr ⟨hpr.pos, hpt⟩
  apply h
  refine Finset.mem_image.mpr ⟨(d, p, a), Finset.mem_product.mpr
    ⟨hd, Finset.mem_product.mpr ⟨hpI, Finset.mem_range.mpr ha⟩⟩, ?_⟩
  change step^[a] p - d = n
  rw [he, Nat.add_sub_cancel]

private theorem unrelated_of_avoid {D : Finset ℕ} {n t d e : ℕ}
    (hn : 3 * t < n) (hd : d ∈ D) (he : e ∈ D) (heu : e ≤ 8 * t ^ 2)
    (hde : d < e) (h : n ∉ relatedStarts t D) : ¬ Along (n + d) (n + e) := by
  intro ha
  have hh : e - d ≤ (3 * t) ^ 2 := by
    rw [mul_pow, show (3 : ℕ) ^ 2 = 9 by decide]
    omega
  have hc : Along (n + d) (n + d + (e - d)) := by
    rw [show n + d + (e - d) = n + e by omega]
    exact ha
  obtain ⟨m, hm, hq⟩ := hc.gap_quotient (by omega) hh
  apply h
  refine Finset.mem_image.mpr ⟨((d, e), m), Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hd, he⟩, hm⟩, ?_⟩
  change (e - d - 1) / m - d = n
  rw [hq, Nat.add_sub_cancel]

theorem trimmedCount_le (t : ℕ) (D : Finset ℕ) :
    trimmedCount t D ≤ primeTupleCount ⟨D⟩ (t ^ 2) := by
  unfold trimmedCount primeTupleCount
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hnx, hg⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hnx, fun d hd => (hg.2.1 d hd).1⟩

/-- The first 3t starts are charged here so that every subsequent
lower entry exceeds the square root of the largest possible gap. -/
theorem chain_loss {k t L : ℕ} {D : Finset ℕ} (ht : 1 ≤ t)
    (hD : D ⊆ Finset.Icc 1 (8 * t ^ 2)) (hk : D.card = k) (hL : 9 * t ^ 2 < 2 ^ L) :
    trimmedCount t D ≤ primeTupleCount ⟨D⟩ (t ^ 2) ∧
    primeTupleCount ⟨D⟩ (t ^ 2) ≤
      trimmedCount t D + (3 * t + k * (2 * t * L) + k * k * (3 * t)) := by
  refine ⟨trimmedCount_le t D, ?_⟩
  let S := Finset.Icc 1 (t ^ 2)
  let P := S.filter (fun n => ∀ d ∈ D, (n + d).Prime)
  let T := S.filter (goodStart t D)
  let I := Finset.Icc 1 (3 * t)
  let A := ancestorStarts t L D
  let B := relatedStarts t D
  have hsub : P ⊆ T ∪ ((I ∪ A) ∪ B) := by
    intro n hn
    obtain ⟨hns, hpr⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hns
    rcases le_or_gt n (3 * t) with hshort | hlong
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨hn1, hshort⟩))))))
    by_cases ha : n ∈ A
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inr ha)))))
    by_cases hb : n ∈ B
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hb)))
    refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hns, ?_⟩))
    refine ⟨by omega, ?_, ?_⟩
    · intro d hd
      exact big_origin_of_avoid ht hL hlong hnx hd (Finset.mem_Icc.mp (hD hd)).2 (hpr d hd) ha
    · intro d hd e he hde
      exact unrelated_of_avoid hlong hd he (Finset.mem_Icc.mp (hD he)).2 hde hb
  have hi : I.card = 3 * t := by simp [I, Nat.card_Icc]
  have ha : A.card ≤ k * (2 * t * L) := by
    rw [← hk]
    exact ancestorStarts_card t L D
  have hb : B.card ≤ k * k * (3 * t) := by
    rw [← hk]
    exact relatedStarts_card t D
  change P.card ≤ T.card + _
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add le_rfl ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hi.le ha)) hb

/-- Uniform real form of (249), with no separate depth hypothesis. -/
theorem chain_loss_real {k t : ℕ} {D : Finset ℕ} (ht : 1 ≤ t)
    (hD : D ⊆ Finset.Icc 1 (8 * t ^ 2)) (hk : D.card = k) :
    |(primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) - (trimmedCount t D : ℝ)| ≤
      (t : ℝ) * (3 + 3 * (k : ℝ) ^ 2 + 2 * (k : ℝ) *
        (Real.log (20 * (t : ℝ) ^ 2) / Real.log 2)) := by
  obtain ⟨hlo, hhi, L, he⟩ := width_spec (9 * t ^ 2 + 1) (by omega)
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have hL : 9 * t ^ 2 < 2 ^ L := by rw [← he]; omega
  have hM : (2 : ℕ) ^ L ≤ 20 * t ^ 2 := by rw [← he]; omega
  have hlog : (L : ℝ) ≤ Real.log (20 * (t : ℝ) ^ 2) / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hM)
  obtain ⟨hlo', hhi'⟩ := chain_loss ht hD hk hL
  have hu : (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ) ≤
      (trimmedCount t D : ℝ) +
      (3 * (t : ℝ) + (k : ℝ) * (2 * (t : ℝ) * (L : ℝ)) +
        (k : ℝ) * (k : ℝ) * (3 * (t : ℝ))) := by exact_mod_cast hhi'
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo' :
    (trimmedCount t D : ℝ) ≤ (primeTupleCount ⟨D⟩ (t ^ 2) : ℝ)))]
  have hs := mul_le_mul_of_nonneg_left hlog
    (show (0 : ℝ) ≤ (t : ℝ) * (2 * (k : ℝ)) by positivity)
  linarith only [hu, hs]

end MasterPackage.HardyLittlewood.PrimeRoot
