import HLChan.PrimeRoot.Spine.TranslateRoster
import HLChan.PrimeRoot.Spine.Power
import HLChan.PrimeRoot.Spine.FamilySize

/-!
Glue the centers for the full admissible families. The upper endpoint
is the least dyadic width at least 4t². It belongs to the extended grid
and the same center works at every width up to 4t².
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def familyMass (k U : ℕ) (f : Finset ℕ → ℝ) (c : ℝ) : ℝ :=
  ∑ D ∈ family k U, (f D - c) ^ 2

theorem familyMass_mono (k : ℕ) {U V : ℕ} (h : U ≤ V) (f : Finset ℕ → ℝ) (c : ℝ) :
    familyMass k U f c ≤ familyMass k V f c := by
  unfold familyMass
  exact Finset.sum_le_sum_of_subset_of_nonneg (family_mono k h) fun _ _ _ => sq_nonneg _

private theorem count_upper (k B : ℕ) : ((family k B).card : ℝ) ≤ (B : ℝ) ^ k := by
  have hc : (family k B).card ≤ B ^ k := by
    unfold family
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Finset.card_powersetCard, Nat.card_Icc, show B + 1 - 1 = B by omega]
    exact Nat.choose_le_pow B k
  exact_mod_cast hc

/-- Cost of replacing an individual center a by the common center b. -/
theorem familyMass_recenter (k B : ℕ) (f : Finset ℕ → ℝ) (a b : ℝ) :
    familyMass k B f b ≤ 2 * familyMass k B f a + (B : ℝ) ^ k * (2 * (a - b) ^ 2) := by
  unfold familyMass
  calc
    _ ≤ ∑ D ∈ family k B, (2 * (f D - a) ^ 2 + 2 * (a - b) ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro D _
      nlinarith only [sq_nonneg ((f D - a) - (a - b))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (count_upper k B) (by positivity))

private theorem adjacent_centers {k U : ℕ} {f : Finset ℕ → ℝ} {a b A K : ℝ}
    (hu : 0 < U) (hK : 0 < K) (hsize : (U : ℝ) ^ k ≤ K * ((family k U).card : ℝ))
    (ha : familyMass k U f a ≤ A * (U : ℝ) ^ k)
    (hb : familyMass k (2 * U) f b ≤ A * ((2 * U : ℕ) : ℝ) ^ k) :
    (b - a) ^ 2 ≤ ((2 + 2 * (2 : ℝ) ^ k) * K) * A := by
  have hm := (familyMass_mono k (show U ≤ 2 * U by omega) f b).trans hb
  have hsum : ((family k U).card : ℝ) * (b - a) ^ 2 ≤
      (2 + 2 * (2 : ℝ) ^ k) * A * (U : ℝ) ^ k := by
    calc
      _ = ∑ _D ∈ family k U, (b - a) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ D ∈ family k U, (2 * (f D - a) ^ 2 + 2 * (f D - b) ^ 2) := by
        refine Finset.sum_le_sum ?_
        intro D _
        nlinarith only [sq_nonneg ((f D - a) + (f D - b))]
      _ = 2 * familyMass k U f a + 2 * familyMass k U f b := by
        unfold familyMass
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow] at hm
        linarith only [ha, hm]
  have hp : 0 < (U : ℝ) ^ k := pow_pos (by exact_mod_cast hu) _
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ ≤ K * ((family k U).card : ℝ) * (b - a) ^ 2 :=
      mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
    _ = K * (((family k U).card : ℝ) * (b - a) ^ 2) := mul_assoc _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum hK.le).trans_eq (by ring)

private theorem step_squares (z : ℕ → ℝ) (L : ℕ) (H : ℝ)
    (h : ∀ i : ℕ, i < L → (z (i + 1) - z i) ^ 2 ≤ H) :
    (z L - z 0) ^ 2 ≤ (L : ℝ) ^ 2 * H := by
  let d (i : ℕ) := z (i + 1) - z i
  have hs : (∑ i ∈ Finset.range L, d i) = z L - z 0 := Finset.sum_range_sub z L
  have hb : (∑ i ∈ Finset.range L, d i ^ 2) ≤ (L : ℝ) * H := by
    calc
      _ ≤ ∑ _i ∈ Finset.range L, H :=
        Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L) (fun _ => (1 : ℝ)) d
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range, hs] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq (by ring))

private theorem dyadic_gap {U V : ℕ} (hu : IsDyadic U) (hv : IsDyadic V) (h : U ≤ V) :
    ∃ L : ℕ, 2 ^ L * U = V := by
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := hv
  have huv : u ≤ v := by
    by_contra hn
    have hbad : (2 : ℕ) ^ (v + 1) ≤ 2 ^ v :=
      (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show v + 1 ≤ u by omega)).trans h
    rw [pow_succ] at hbad
    have hpos : 0 < (2 : ℕ) ^ v := by positivity
    omega
  exact ⟨v - u, by rw [← pow_add, Nat.sub_add_cancel huv]⟩

private theorem step_count {t U L : ℕ} (ht : 2 ≤ t) (hu : 0 < U)
    (h : 2 ^ L * U ≤ 8 * t ^ 2) :
    (L : ℝ) ≤ (5 / Real.log 2) * (1 + Real.log (t : ℝ)) := by
  have hh : 8 ≤ t ^ 3 := Nat.pow_le_pow_left ht 3
  have hpow : 2 ^ L ≤ t ^ 5 := by
    calc
      _ ≤ 2 ^ L * U := Nat.le_mul_of_pos_right _ hu
      _ ≤ 8 * t ^ 2 := h
      _ ≤ t ^ 3 * t ^ 2 := Nat.mul_le_mul_right _ hh
      _ = _ := by ring
  have hreal : (2 : ℝ) ^ L ≤ (t : ℝ) ^ 5 := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  norm_num at hlog
  linarith only [hlog]

/-- Compare any smaller grid center to any larger one by consecutive doublings. -/
theorem centers_gap {k t U V : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A)
    (hsize : ∀ W : ℕ, firstWidth k ≤ W → (W : ℝ) ^ k ≤ K * ((family k W).card : ℝ))
    (f : Finset ℕ → ℝ) (c : ℕ → ℝ)
    (hc : ∀ W : ℕ, InGrid k t W → familyMass k W f (c W) ≤ A * (W : ℝ) ^ k)
    (hu : InGrid k t U) (hv : InGrid k t V) (huv : U ≤ V) :
    (c V - c U) ^ 2 ≤
      ((5 / Real.log 2) * (1 + Real.log (t : ℝ))) ^ 2 *
        (((2 + 2 * (2 : ℝ) ^ k) * K) * A) := by
  obtain ⟨L, he⟩ := dyadic_gap hu.2.2 hv.2.2 huv
  have hp := (firstWidth_pos hk).trans_le hu.1
  have hL := step_count ht hp (he.le.trans hv.2.1)
  have hgrid (i : ℕ) (hi : i ≤ L) : InGrid k t (2 ^ i * U) := by
    refine ⟨hu.1.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_⟩
    · have hpow : (2 : ℕ) ^ i ≤ 2 ^ L := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hi
      exact (Nat.mul_le_mul_right U hpow).trans (he.le.trans hv.2.1)
    · obtain ⟨u, heu⟩ := hu.2.2
      exact ⟨i + u, by rw [heu, pow_add]⟩
  let z (i : ℕ) := c (2 ^ i * U)
  have hstep (i : ℕ) (hi : i < L) :
      (z (i + 1) - z i) ^ 2 ≤ ((2 + 2 * (2 : ℝ) ^ k) * K) * A := by
    have hg := hgrid i hi.le
    have hg' := hgrid (i + 1) hi
    have hd : (2 : ℕ) ^ (i + 1) * U = 2 * (2 ^ i * U) := by rw [pow_succ]; ring
    rw [hd] at hg'
    unfold z
    rw [hd]
    exact adjacent_centers ((firstWidth_pos hk).trans_le hg.1) hK
      (hsize _ hg.1) (hc _ hg) (hc _ hg')
  have hsum := step_squares z L _ hstep
  rw [show z L = c V by unfold z; rw [he], show z 0 = c U by simp [z]] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg L) hL 2) (by positivity))

private theorem cover_below {k t B V : ℕ} (hk : 2 ≤ k) (hv : InGrid k t V)
    (hb : 1 ≤ B) (hbv : B ≤ V) :
    ∃ U : ℕ, InGrid k t U ∧ B ≤ U ∧ U ≤ V ∧ U ≤ (2 * firstWidth k) * B := by
  let Z := max B (firstWidth k)
  have hz : 1 ≤ Z := hb.trans (le_max_left _ _)
  have hzc : Z ≤ firstWidth k * B :=
    max_le (Nat.le_mul_of_pos_left _ (firstWidth_pos hk)) (Nat.le_mul_of_pos_right _ hb)
  obtain ⟨hl, hh, hd⟩ := width_spec Z hz
  have hc : upperWidth Z ≤ (2 * firstWidth k) * B :=
    hh.trans ((Nat.mul_le_mul_left 2 hzc).trans_eq (Nat.mul_assoc _ _ _).symm)
  rcases le_total (upperWidth Z) V with h | h
  · exact ⟨upperWidth Z, ⟨(le_max_right _ _).trans hl, h.trans hv.2.1, hd⟩,
      (le_max_left _ _).trans hl, h, hc⟩
  · exact ⟨V, hv, hbv, le_rfl, h.trans hc⟩

/-- At fixed t, width-dependent centers on all dyadic grid families yield a
single center on every width up to 4t². The constant depends only on k. -/
theorem glue_widths (k : ℕ) (hk : 2 ≤ k) :
    ∃ G : ℝ, 0 < G ∧ ∀ t : ℕ, 2 ≤ t → firstWidth k ≤ 4 * t ^ 2 →
      ∀ (f : Finset ℕ → ℝ) (A : ℝ), 0 ≤ A →
      (∀ U, InGrid k t U → ∃ c : ℝ, familyMass k U f c ≤ A * (U : ℝ) ^ k) →
      ∃ c : ℝ, ∀ B : ℕ, 1 ≤ B → B ≤ 4 * t ^ 2 →
        familyMass k B f c ≤ G * (1 + Real.log (t : ℝ)) ^ 2 * A * (B : ℝ) ^ k := by
  obtain ⟨K, hK, hsize⟩ := family_size k hk
  let P := (2 * (firstWidth k : ℝ)) ^ k
  let Q := (2 + 2 * (2 : ℝ) ^ k) * K
  let C := (5 : ℝ) / Real.log 2
  have hf : 0 < (firstWidth k : ℝ) := by exact_mod_cast firstWidth_pos hk
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  refine ⟨2 * P + 2 * C ^ 2 * Q, by positivity, ?_⟩
  intro t ht ht0 f A hA hdata
  have hchoice (U : ℕ) :
      ∃ c : ℝ, InGrid k t U → familyMass k U f c ≤ A * (U : ℝ) ^ k := by
    by_cases h : InGrid k t U
    · obtain ⟨c, hc⟩ := hdata U h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun hu => (h hu).elim⟩
  choose c hc using hchoice
  let V := upperWidth (4 * t ^ 2)
  obtain ⟨hlo, hhi, hd⟩ := width_spec (4 * t ^ 2) ((firstWidth_pos hk).trans_le ht0)
  have hv : InGrid k t V := ⟨ht0.trans hlo, hhi.trans_eq (by ring), hd⟩
  let J := 1 + Real.log (t : ℝ)
  have hj : 1 ≤ J ^ 2 := by
    have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    have hJ : 1 ≤ J := le_add_of_nonneg_right (Real.log_nonneg ht')
    exact one_le_pow₀ hJ
  refine ⟨c V, ?_⟩
  intro B hb hbt
  obtain ⟨U, hu, hbu, huv, hub⟩ := cover_below hk hv hb (hbt.trans hlo)
  have hu' : (U : ℝ) ^ k ≤ P * (B : ℝ) ^ k := by
    have hcast : (U : ℝ) ≤ 2 * (firstWidth k : ℝ) * (B : ℝ) := by exact_mod_cast hub
    exact (pow_le_pow_left₀ (Nat.cast_nonneg U) hcast k).trans_eq (mul_pow _ _ _)
  have hlocal : familyMass k B f (c U) ≤ A * (P * (B : ℝ) ^ k) :=
    (familyMass_mono k hbu f _).trans ((hc U hu).trans (mul_le_mul_of_nonneg_left hu' hA))
  have hdist : (c U - c V) ^ 2 ≤ (C * J) ^ 2 * (Q * A) := by
    rw [show (c U - c V) ^ 2 = (c V - c U) ^ 2 by ring]
    exact centers_gap hk ht hK hA hsize f c hc hu hv huv
  refine (familyMass_recenter k B f (c U) (c V)).trans ?_
  have hlocal' := hlocal.trans
    (le_mul_of_one_le_right (by positivity : 0 ≤ A * (P * (B : ℝ) ^ k)) hj)
  refine (add_le_add (mul_le_mul_of_nonneg_left hlocal' (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity : 0 ≤ (B : ℝ) ^ k))).trans_eq ?_
  change _ = (2 * P + 2 * C ^ 2 * Q) * J ^ 2 * A * (B : ℝ) ^ k
  ring

end MasterPackage.HardyLittlewood.PrimeRoot
