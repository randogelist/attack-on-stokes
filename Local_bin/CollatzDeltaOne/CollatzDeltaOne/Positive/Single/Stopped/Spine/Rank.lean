import CollatzDeltaOne.Positive.Single.main
import CollatzDeltaOne.Positive.Spine.Base

/-!
Inverse words are stored in forward order. Prepending one bit therefore
extends the inverse experiment by one trial. After j odd moves the
congruence modulo 3^j is independent of every later trial.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single
open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

def OnClass {t : ℕ} (j y : ℕ) (w : Word t) : Prop :=
  2^t * y ≡ offset w [MOD 3^j]

theorem onClass_tail {t j y : ℕ} (b : Bool) (w : Word t)
    (hj : j ≤ wt w) (h : OnClass j y (firstBit t (b,w))) :
    OnClass j y w := by
  unfold OnClass at h ⊢
  rw [offset_head, pow_succ' (2:ℕ), Nat.mul_assoc] at h
  have hd : 3^j ∣ 3^wt w * b.toNat :=
    dvd_mul_of_dvd_left (pow_dvd_pow (3:ℕ) hj) _
  have hx : 3^wt w * b.toNat ≡ 0 [MOD 3^j] := Nat.modEq_zero_iff_dvd.mpr hd
  have hh := h.trans (hx.add_left (2 * offset w))
  rw [Nat.add_zero] at hh
  have hc : Nat.Coprime (3^j) 2 := (show Nat.Coprime 3 2 by decide).pow_left _
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hh

-- Local versions of the private word realization lemmas in Positive.Spine.Orbit.
private theorem odds_first (t n : ℕ) :
    Inverse.odds (t+1) n = Inverse.odds t (H n) + n % 2 := by
  have h : Inverse.odds 1 n = n % 2 := by simp [Inverse.odds]
  rw [Inverse.odds_cut t 1, h] <;> rfl

private theorem predecessor (n : ℕ) (b : Bool)
    (h : 2*n ≡ b.toNat [MOD 3^b.toNat]) :
    ∃ m : ℕ, H m = n ∧ m % 2 = b.toNat ∧ 2*n = 3^b.toNat*m + b.toNat := by
  cases b with
  | false =>
    have hf : 2*n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right 2 n)
    refine ⟨2*n, ?_, hf, ?_⟩
    · rw [H, if_pos hf, Nat.mul_comm 2 n, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    · simp [Bool.toNat_false]
  | true =>
    change (2*n) % 3 = 1 at h
    refine ⟨(2*n-1)/3, ?_⟩
    simp only [H, Bool.toNat_true, pow_one]
    split <;> omega

private theorem realize {t : ℕ} (y : ℕ) (w : Word t) (h : Legal y w) :
    ∃ n : ℕ, orbit t n = y ∧ Inverse.odds t n = wt w ∧
      2^t*y = 3^wt w*n + offset w := by
  induction t with
  | zero => exact ⟨y, by simp [Inverse.odds, wt, offset]⟩
  | succ t ih =>
    obtain ⟨⟨b,v⟩,rfl⟩ := (firstBit t).surjective w
    rw [Legal, wt_head, offset_head, pow_add (3:ℕ) (wt v) b.toNat, pow_succ (2:ℕ) t,
      show 2^t * 2 * y = 2 * (2^t * y) by ring] at h
    have hv : Legal y v := by
      have hh := (h.of_dvd (dvd_mul_right (3^wt v) (3^b.toNat))).symm
      rw [Nat.add_modulus_mul_modEq_iff] at hh
      have hc : Nat.Coprime (3^wt v) 2 :=
        (show Nat.Coprime 3 2 by decide).pow_left _
      exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hh.symm
    obtain ⟨n,ho,hw,ha⟩ := ih v hv
    have hb : 2*n ≡ b.toNat [MOD 3^b.toNat] := by
      have hh : 3^wt v*(2*n) + 2*offset v ≡ 3^wt v*b.toNat + 2*offset v
          [MOD 3^wt v * 3^b.toNat] := by
        rw [ha, show 2 * (3^wt v * n + offset v) =
          3^wt v * (2*n) + 2*offset v by ring, Nat.add_comm (2*offset v)] at h
        exact h
      exact Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^wt v ≠ 0)
        (Nat.ModEq.add_right_cancel' _ hh)
    obtain ⟨m,hm,hp,he⟩ := predecessor n b hb
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [orbit_succ_first, hm, ho]
    · rw [odds_first, hm, hw, hp, wt_head]
    · rw [wt_head, offset_head, pow_add (3:ℕ) (wt v) b.toNat, pow_succ (2:ℕ) t,
        show 2^t * 2 * y = 2 * (2^t * y) by ring, ha]
      calc
        _ = 3^wt v * (2*n) + 2*offset v := by ring
        _ = _ := by rw [he]; ring

def exactPay {t : ℕ} (j y : ℕ) (w : Word t) : ℝ :=
  if wt w = j ∧ OnClass j y w then (3:ℝ)^j / 2^t else 0

def arrived {t : ℕ} (j y : ℕ) (w : Word t) : ℝ :=
  if j ≤ wt w ∧ OnClass j y w then (3:ℝ)^j / 2^t else 0

theorem exactPay_le (t j : ℕ) {y : ℕ} (hy : 0 < y) :
    (∑ w : Word t, exactPay j y w) ≤ part t j y := by
  let T := univ.filter (fun w : Word t => wt w = j ∧ OnClass j y w)
  have ex (w : Word t) : ∃ n : ℕ, w ∈ T →
      orbit t n = y ∧ Inverse.odds t n = j ∧ 2^t*y = 3^j*n + offset w := by
    by_cases hw : w ∈ T
    · obtain ⟨hwj,hc⟩ := (mem_filter.mp hw).2
      have hl : Legal y w := by unfold Legal; rw [hwj]; exact hc
      obtain ⟨n,ho,hk,ha⟩ := realize y w hl
      rw [hwj] at hk ha
      exact ⟨n,fun _ => ⟨ho,hk,ha⟩⟩
    · exact ⟨0,fun h => (hw h).elim⟩
  choose f hf using ex
  have hi : Set.InjOn f (↑T : Set (Word t)) := by
    intro w hw v hv he
    have ha := (hf w hw).2.2
    rw [he] at ha
    exact offset_injective w v
      ((mem_filter.mp hw).2.1.trans (mem_filter.mp hv).2.1.symm)
      (Nat.add_left_cancel (ha.symm.trans (hf v hv).2.2))
  have hsub : T.image f ⊆ (fiber t y).filter (fun n => Inverse.odds t n = j) := by
    intro n hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    obtain ⟨ho,hk,ha⟩ := hf w hw
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,ho⟩,hk⟩
    · by_contra hn
      rw [show f w = 0 by omega, CollatzDensity.orbit_zero_input] at ho
      omega
    · calc
        f w = 1 * f w := (one_mul _).symm
        _ ≤ 3^j * f w := Nat.mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^j)
        _ ≤ 3^j * f w + offset w := Nat.le_add_right _ _
        _ = y * 2^t := by rw [← ha, Nat.mul_comm]
  calc
    _ = ∑ _w ∈ T, (3:ℝ)^j / 2^t := by
      unfold exactPay T
      rw [sum_filter]
    _ = ∑ n ∈ T.image f, Inverse.factor t n := by
      rw [sum_image hi]
      refine sum_congr rfl fun w hw => ?_
      rw [Inverse.factor,(hf w hw).2.1]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => Inverse.factor_nonneg _ _)

private theorem arrived_step {t : ℕ} (j y : ℕ) (w : Word t) (b : Bool) :
    arrived j y (firstBit t (b,w)) ≤
      arrived j y w / 2 + exactPay j y (firstBit t (b,w)) := by
  have hp : 0 ≤ arrived j y w := by unfold arrived; split <;> positivity
  have hq : 0 ≤ exactPay j y (firstBit t (b,w)) := by unfold exactPay; split <;> positivity
  by_cases h : j ≤ wt (firstBit t (b,w)) ∧ OnClass j y (firstBit t (b,w))
  · rw [arrived, if_pos h]
    by_cases hw : j ≤ wt w
    · have h₀ := onClass_tail b w hw h.2
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right hq)
      rw [arrived, if_pos (And.intro hw h₀), pow_succ (2:ℝ) t]
      field_simp <;> ring
    · have he : wt (firstBit t (b,w)) = j := by
        have hh := h.1
        rw [wt_head] at hh ⊢
        cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at hh ⊢ <;> omega
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (div_nonneg hp (by norm_num : (0:ℝ) ≤ 2)))
      rw [exactPay, if_pos (And.intro he h.2)]
  · rw [arrived, if_neg h]
    exact add_nonneg (div_nonneg hp (by norm_num)) hq

theorem arrived_bound {j y : ℕ} (hj : 0 < j) (hy : 0 < y) (n : ℕ) :
    (∑ w : Word n, arrived j y w) ≤ ∑ t ∈ Icc j n, part t j y := by
  induction n with
  | zero =>
    have hz (w : Word 0) : ¬ j ≤ wt w := fun hw => (Nat.not_le.mpr hj) (hw.trans (wt_le w))
    simp only [arrived, hz, false_and, if_false, sum_const_zero, Icc_eq_empty_of_lt hj,
      sum_empty, le_refl]
  | succ n ih =>
    have step : (∑ w : Word (n+1), arrived j y w) ≤
        (∑ w : Word n, arrived j y w) + ∑ w : Word (n+1), exactPay j y w := by
      rw [CollatzUniformPrefixBound.sum_cons n (arrived j y),
        CollatzUniformPrefixBound.sum_cons n (exactPay j y), ← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      linarith only [arrived_step j y w false, arrived_step j y w true]
    by_cases h : j ≤ n+1
    · rw [Finset.sum_Icc_succ_top h]
      exact step.trans (add_le_add ih (exactPay_le (n+1) j hy))
    · have hz (w : Word (n+1)) : ¬ j ≤ wt w := fun hw => h (hw.trans (wt_le w))
      simp only [arrived, hz, false_and, if_false, sum_const_zero,
        Icc_eq_empty_of_lt (lt_of_not_ge h), sum_empty, le_refl]

end CollatzDeltaOne.Positive.Single
end
