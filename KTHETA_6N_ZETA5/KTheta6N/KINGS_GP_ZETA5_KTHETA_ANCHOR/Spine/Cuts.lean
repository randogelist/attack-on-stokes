import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Separation
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Stability
import Mathlib.Tactic.FieldSimp

/-! # BX05. Separation and exact comparison at a fixed rational cut -/

open Filter
namespace KThetaAnchor.Cuts
open KThetaAnchor.Anchor KThetaAnchor.Separation
noncomputable section

private theorem signed_cut {x : ℝ} {D B d : ℕ} (a p q : ℤ)
    (hd : 0 < d) (hq : 1 ≤ q) (hqB : q ≤ (B : ℤ))
    (hgap : ∀ r : ℕ, 0 < r → r ≤ d*B^2 → ∀ u : ℤ,
      1 / ((d*B^2 : ℕ) : ℝ)^D < |x - (u : ℝ) / (r : ℝ)|) :
    1 / ((d*B^2 : ℕ) : ℝ)^D <
      |(B : ℝ) * ((q : ℝ)*x - p) - (a : ℝ)/(d : ℝ)| := by
  have hqN : 0 < q.toNat := by omega
  have hqNB : q.toNat ≤ B := by omega
  have hB : 0 < B := hqN.trans_le hqNB
  have hr : d*B*q.toNat ≤ d*B^2 := by
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul_left _ hqNB
  have h := hgap (d*B*q.toNat) (by positivity) hr ((d : ℤ)*B*p+a)
  have hqZ : (q.toNat : ℤ) = q := by omega
  have hqR : (q.toNat : ℝ) = (q : ℝ) := by
    rw [← Int.cast_natCast, hqZ]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B from hB)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hid : (B : ℝ)*((q : ℝ)*x-p) - (a : ℝ)/(d : ℝ) =
      ((B : ℝ)*q) * (x - (((d : ℤ)*B*p+a : ℤ) : ℝ)/((d*B*q.toNat : ℕ) : ℝ)) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hqR]
    field_simp
    <;> ring
  rw [hid, abs_mul, abs_of_pos (mul_pos hBpos hqpos)]
  exact h.trans_le (le_mul_of_one_le_left (abs_nonneg _) (hB1.trans (le_mul_of_one_le_right hBpos.le hq1)))

/-- For the right endpoint reverse the sign of the cut before clearing
the denominator. This keeps both endpoint denominators positive. -/
theorem cut_at {x : ℝ} {D B d : ℕ} (a : ℤ)
    (F : Pair (B : ℤ)) (hi : F.Inside x) (hd : 0 < d)
    (hgap : ∀ r : ℕ, 0 < r → r ≤ d*B^2 → ∀ u : ℤ,
      1 / ((d*B^2 : ℕ) : ℝ)^D < |x - (u : ℝ) / (r : ℝ)|) :
    1 / ((d*B^2 : ℕ) : ℝ)^D < |score (B : ℤ) x - (a : ℝ)/(d : ℝ)| := by
  rw [BX01_min F hi, Int.cast_natCast]
  rcases le_total (F.left x) (F.right x) with h | h
  · rw [min_eq_left h]
    exact signed_cut a F.a F.b hd F.hb F.hbB hgap
  · rw [min_eq_right h]
    have hr := signed_cut (-a) F.c F.d hd F.hd F.hdB hgap
    rw [Int.cast_neg] at hr
    have hid : (B : ℝ) * F.right x - (a : ℝ)/(d : ℝ) =
        -((B : ℝ)*((F.d : ℝ)*x - F.c) - (-(a : ℝ))/(d : ℝ)) := by
      unfold Pair.right
      ring
    rw [hid, abs_neg]
    exact hr

theorem same_side {x y t ρ : ℝ} (h : ρ < |x-t|) (h' : |x-y| ≤ ρ) :
    (t < x ↔ t < y) ∧ (x < t ↔ y < t) := by
  obtain ⟨hl,hu⟩ := abs_le.mp h'
  rcases lt_or_ge x t with hx | hx
  · rw [abs_of_neg (sub_neg.mpr hx)] at h
    constructor <;> constructor <;> intro <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h
    constructor <;> constructor <;> intro <;> linarith

/-- BX05, with arbitrary natural denominator exponent D. The two
comparisons agree whenever the scaled readout error fits the gap. -/
theorem bx05 {x : ℝ} {D : ℕ} (gap : CapGap x D) (a : ℤ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ B : ℕ in atTop, ∀ F : Pair (B : ℤ), F.Inside x →
      1 / ((d*B^2 : ℕ) : ℝ)^D < |score (B : ℤ) x - (a : ℝ)/(d : ℝ)| ∧
      ∀ y : ℝ, (B : ℝ)^2 * |x-y| ≤ 1 / ((d*B^2 : ℕ) : ℝ)^D →
        ((a : ℝ)/(d : ℝ) < score (B : ℤ) x ↔ (a : ℝ)/(d : ℝ) < score (B : ℤ) y) ∧
        (score (B : ℤ) x < (a : ℝ)/(d : ℝ) ↔ score (B : ℤ) y < (a : ℝ)/(d : ℝ)) := by
  unfold CapGap at gap
  obtain ⟨N,hN⟩ := eventually_atTop.1 gap
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with B hB hB1
  intro F hi
  have hbig : N ≤ d*B^2 := by
    refine hB.trans (le_trans ?_ (le_mul_of_one_le_left (Nat.zero_le (B^2)) hd))
    rw [sq]
    exact le_mul_of_one_le_right (Nat.zero_le B) hB1
  have hcut := cut_at a F hi hd (hN _ hbig)
  refine ⟨hcut,?_⟩
  intro y hy
  have hlip := KThetaAnchor.Stability.score_lipschitz (F.hb.trans F.hbB) x y
  rw [Int.cast_natCast] at hlip
  exact same_side hcut (hlip.trans hy)

/-- The gap hypothesis already guarantees a strict Farey bracket at every
late cap, so the end user need not supply any neighbours. -/
theorem late_pair {x : ℝ} {D : ℕ} (gap : CapGap x D) :
    ∀ᶠ B : ℕ in atTop, ∃ F : Pair (B : ℤ), F.Inside x := by
  unfold CapGap at gap
  filter_upwards [gap, eventually_ge_atTop (1 : ℕ)] with B hgap hB
  have hBz : 1 ≤ (B : ℤ) := by exact_mod_cast hB
  have hBr : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  apply bracket_of_positive hBz
  refine lt_of_lt_of_le (show 0 < (B : ℝ) * (1 / (B : ℝ)^D) by positivity) ?_
  apply le_csInf
  · exact ⟨_, 0, 1, le_rfl, hBz, rfl⟩
  rintro _ ⟨p,q,hq,hqB,rfl⟩
  rw [Int.cast_natCast]
  apply mul_le_mul_of_nonneg_left _ hBr.le
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have h := hgap q.toNat (by omega) (by omega) p
  have hqZ : (q.toNat : ℤ) = q := by omega
  have hqR : (q.toNat : ℝ) = (q : ℝ) := by rw [← Int.cast_natCast, hqZ]
  rw [hqR] at h
  have he : (q : ℝ)*(x - (p : ℝ)/q) = (q : ℝ)*x - p := by
    rw [mul_sub, mul_comm (q : ℝ) ((p : ℝ)/q), div_mul_cancel₀ _ hqp.ne']
  rw [← he, abs_mul, abs_of_pos hqp]
  exact h.le.trans (le_mul_of_one_le_left (abs_nonneg _) hq1)

theorem bx05_full {x : ℝ} {D : ℕ} (gap : CapGap x D) (a : ℤ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ B : ℕ in atTop,
      1 / ((d*B^2 : ℕ) : ℝ)^D < |score (B : ℤ) x - (a : ℝ)/(d : ℝ)| ∧
      ∀ y : ℝ, (B : ℝ)^2 * |x-y| ≤ 1 / ((d*B^2 : ℕ) : ℝ)^D →
        ((a : ℝ)/(d : ℝ) < score (B : ℤ) x ↔ (a : ℝ)/(d : ℝ) < score (B : ℤ) y) ∧
        (score (B : ℤ) x < (a : ℝ)/(d : ℝ) ↔ score (B : ℤ) y < (a : ℝ)/(d : ℝ)) := by
  filter_upwards [bx05 gap a hd, late_pair gap] with B hcut hpair
  obtain ⟨F,hi⟩ := hpair
  exact hcut F hi

end
end KThetaAnchor.Cuts
