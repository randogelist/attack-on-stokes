import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Anchor
import Mathlib.Tactic.FieldSimp

/-! BX14, the fixed-lag test. No monotonicity of the score sequence is assumed. -/
namespace KThetaAnchor.Lag
open Anchor
noncomputable section

/-- An approximation at each cap. The denominators and numerators are integers. -/
structure Selection where
  p : ℕ → ℤ
  q : ℕ → ℤ
  pos : ∀ j, 1 ≤ q j
  fits : ∀ j, q j ≤ cap j

def err (s : Selection) (x : ℝ) (j : ℕ) :=
  (cap j : ℝ) * ((s.q j : ℝ)*x - s.p j)

def delta (s : Selection) (j k : ℕ) : ℤ :=
  s.p (j+k) * s.q j - s.p j * s.q (j+k)

def ratio (s : Selection) (j k : ℕ) : ℝ :=
  (s.q j : ℝ) / (4^k * (s.q (j+k) : ℝ))

def testValue (s : Selection) (j k : ℕ) : ℝ :=
  (cap j : ℝ) * |(delta s j k : ℝ)| / (s.q (j+k) : ℝ) - ratio s j k

/-- Inputs about the selected approximants, separated from the lag criterion. -/
def Accurate (s : Selection) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N,
    score (cap j) x ≤ |err s x j| ∧ |err s x j| ≤ score (cap j) x + ε ∧
    |err s x j| ≤ 1 + ε ∧ ∀ l ≥ j, s.q j ≤ s.q l

def Pass (s : Selection) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ t : ℝ, 1/3 < t ∧ ∀ J : ℕ, ∃ j ≥ J, t < testValue s j k

variable (s : Selection)

theorem posQ (i : ℕ) : (0 : ℝ) < s.q i := by
  exact_mod_cast (show 0 < s.q i from s.pos i)

theorem ratioBounds (j k : ℕ) (h : s.q j ≤ s.q (j+k)) :
    0 ≤ ratio s j k ∧ ratio s j k ≤ 1 / 4^k := by
  have hj := posQ s j
  have hl := posQ s (j+k)
  have hc : (s.q j : ℝ) ≤ s.q (j+k) := by exact_mod_cast h
  unfold ratio
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (4 ^ k : ℝ)]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem test_identity (x : ℝ) (j k : ℕ) :
    testValue s j k = |err s x j - ratio s j k * err s x (j+k)| - ratio s j k := by
  have hj : (0 : ℝ) < cap j := by exact_mod_cast (show 0 < cap j from cap_ge_one j)
  have hl := posQ s (j+k)
  have hc : (cap (j+k) : ℝ) = (cap j : ℝ) * 4^k := by
    unfold cap
    push_cast
    rw [pow_add, mul_assoc]
  have hid : err s x j - ratio s j k * err s x (j+k) =
      (cap j : ℝ) * (delta s j k : ℝ) / (s.q (j+k) : ℝ) := by
    unfold err ratio delta
    rw [hc]
    push_cast
    field_simp <;> ring
  rw [testValue, hid, abs_div, abs_mul, abs_of_pos hj, abs_of_pos hl]

theorem lagBounds (x : ℝ) (j k : ℕ) {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1)
    (hmono : s.q j ≤ s.q (j+k))
    (hlo : score (cap j) x ≤ |err s x j|)
    (hhi : |err s x j| ≤ score (cap j) x + ε)
    (hlate : |err s x (j+k)| ≤ 1 + ε) :
    score (cap j) x - 3 / 4^k ≤ testValue s j k ∧
    testValue s j k ≤ score (cap j) x + 2*ε := by
  obtain ⟨hp, hb⟩ := ratioBounds s j k hmono
  have hu : ratio s j k ≤ 1 := by
    refine hb.trans ((div_le_iff₀ (by positivity : 0 < (4:ℝ)^k)).mpr ?_)
    rw [one_mul]
    exact one_le_pow₀ (by norm_num)
  have aux := mul_le_mul_of_nonneg_left hlate hp
  have ha := abs_sub_le (err s x j) 0 (ratio s j k * err s x (j+k))
  have hb' := abs_sub_le (err s x j) (ratio s j k * err s x (j+k)) 0
  simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hp] at ha hb'
  rw [test_identity]
  constructor
  · rw [show (3:ℝ)/4^k = 3*(1/4^k) by ring]
    linarith only [hb', hlo, aux, hb, mul_le_mul_of_nonneg_left h₁ hp]
  · linarith only [ha, hhi, aux, mul_le_mul_of_nonneg_right hu hε.le]

private theorem large_lag {g : ℝ} (hg : 0 < g) : ∃ k : ℕ, 1 ≤ k ∧ (3 : ℝ)/4^k < g := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3/g)
  have h (i : ℕ) : (i : ℝ)+1 ≤ 4^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) i]
  refine ⟨k+1, by omega, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  apply (div_lt_iff₀ hg).mp
  exact hk.trans_le ((by rw [Nat.cast_succ]; linarith : (k : ℝ) ≤ ((k+1 : ℕ) : ℝ)+1).trans
    (h (k+1)))

theorem BX14 {x : ℝ} (h : Accurate s x) : H3 x ↔ Pass s := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨k,hk,hgap⟩ := large_lag (sub_pos.mpr ht)
    obtain ⟨N,hN⟩ := h 1 one_pos
    refine ⟨k,hk,t-3/4^k,by linarith,?_⟩
    intro J
    obtain ⟨j,hj,hscore⟩ := hs (max J N)
    have hnj := (le_max_right J N).trans hj
    obtain ⟨hl,hu,_,hm⟩ := hN j hnj
    have hc := (lagBounds s x j k one_pos le_rfl (hm _ (by omega)) hl hu
      (hN (j+k) (by omega)).2.2.1).1
    exact ⟨j,(le_max_left J N).trans hj,lt_of_lt_of_le (sub_lt_sub_right hscore _) hc⟩
  · rintro ⟨k,_,t,ht,hs⟩
    let ε : ℝ := min 1 ((t-1/3)/4)
    have hp : 0 < ε := lt_min one_pos (div_pos (sub_pos.mpr ht) (by norm_num))
    have hu : ε ≤ 1 := min_le_left _ _
    have hl : ε ≤ (t-1/3)/4 := min_le_right _ _
    obtain ⟨N,hN⟩ := h ε hp
    refine ⟨t-2*ε,by linarith,?_⟩
    intro J
    obtain ⟨j,hj,hscore⟩ := hs (max J N)
    have hnj := (le_max_right J N).trans hj
    obtain ⟨hlo,hhi,_,hm⟩ := hN j hnj
    have hc := (lagBounds s x j k hp hu (hm _ (by omega)) hlo hhi
      (hN (j+k) (by omega)).2.2.1).2
    exact ⟨j,(le_max_left J N).trans hj,by linarith only [hscore,hc]⟩

end
end KThetaAnchor.Lag
