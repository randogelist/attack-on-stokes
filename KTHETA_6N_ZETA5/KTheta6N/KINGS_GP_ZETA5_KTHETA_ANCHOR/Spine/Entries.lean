import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Transport
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Stability

/-!
BX03 and BX04, original schedule. Both intercepts and the upper slope
are taken from the existing rational pole sums. The slope identity,
positivity, and the moment bounds in §4 are explicit inputs.
-/
namespace KThetaAnchor.Entries
open Anchor KTheta.Family
noncomputable section

def lower (n : ℕ) := -constMoment n (3*n-3)
def sigma (n : ℕ) := -slopeMoment n (3*n-2)
def upper (n : ℕ) := constMoment n (3*n-2) / sigma n

def entry (n k : ℕ) (x : ℝ) :=
  x * (slopeMoment n k : ℝ) + (constMoment n k : ℝ)

theorem pencil_entry (n : ℕ) (i j : Fin (6*n)) (y : ℚ) :
    (Transport.M n y i j : ℝ) = entry n (i.val+j.val) y := by
  rw [Transport.M_apply]
  simp [slope, intercept, entry]

def radius (n : ℕ) := (2 : ℝ)^15 / (2^(20*n) * (n : ℝ)^6)

structure Bounds (x : ℝ) : Prop where
  slope_one : ∀ n : ℕ, 1 ≤ n → slopeMoment n (3*n-3) = 1
  positive : ∀ n : ℕ, 1 ≤ n → 0 < sigma n
  first : ∀ n : ℕ, 1 ≤ n → 0 < entry n (3*n-3) x ∧ entry n (3*n-3) x < radius n
  second : ∀ n : ℕ, 1 ≤ n → 0 < entry n (3*n-2) x ∧
    entry n (3*n-2) x < (sigma n : ℝ) * radius n

variable {x : ℝ}

theorem BX03 (h : Bounds x) (n : ℕ) (hn : 1 ≤ n) :
    (lower n : ℝ) < x ∧ x < (upper n : ℝ) ∧
      x - lower n < radius n ∧ (upper n : ℝ) - x < radius n := by
  have he : entry n (3*n-3) x = x - lower n := by
    rw [entry, h.slope_one n hn, lower, Rat.cast_neg, Rat.cast_one, mul_one, sub_neg_eq_add]
  have hs : (0 : ℝ) < sigma n := by exact_mod_cast h.positive n hn
  have hf : entry n (3*n-2) x = (sigma n : ℝ) * ((upper n : ℝ) - x) := by
    rw [entry, upper, Rat.cast_div, mul_sub, mul_div_cancel₀ _ hs.ne', sigma, Rat.cast_neg]
    ring
  obtain ⟨hl,hl'⟩ := h.first n hn
  obtain ⟨hu,hu'⟩ := h.second n hn
  rw [he] at hl hl'
  rw [hf] at hu hu'
  exact ⟨sub_pos.mp hl, sub_pos.mp (pos_of_mul_pos_right hu hs.le), hl',
    (mul_lt_mul_iff_right₀ hs).mp hu'⟩

/-- Ceiling of (4j+31)/20. -/
def order (j : ℕ) := (4*j+50)/20
def U (j : ℕ) := (lower (order j)).num
def V (j : ℕ) : ℤ := (lower (order j)).den

theorem V_pos (j : ℕ) : 0 < V j := by
  unfold V
  exact_mod_cast (lower (order j)).den_pos

theorem order_pos (j : ℕ) : 1 ≤ order j := by unfold order; omega

theorem precision (j : ℕ) :
    (cap j : ℝ)^2 * 2^15 ≤ (2 : ℝ)^(20*order j) := by
  have h : 4*j+16+15 ≤ 20 * order j := by unfold order; omega
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
  rw [pow_add _ (4*j+16) 15]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold cap
  push_cast
  rw [mul_pow, pow_add, pow_mul]
  have hid : ((4 : ℝ)^j)^2 = ((2 : ℝ)^4)^j := by
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
  rw [hid, mul_comm (((2:ℝ)^4) ^ j)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem error (h : Bounds x) (j : ℕ) :
    (cap j : ℝ)^2 * |x - Stability.ratio U V j| < 1 / (order j : ℝ)^6 := by
  have hn : 0 < order j := order_pos j
  have hb : (0 : ℝ) < cap j := by exact_mod_cast (show 0 < cap j from cap_ge_one j)
  have he : Stability.ratio U V j = (lower (order j) : ℝ) := by
    unfold Stability.ratio U V
    rw [Int.cast_natCast, Rat.cast_def]
  obtain ⟨hl,_,hsmall,_⟩ := BX03 h (order j) (order_pos j)
  rw [he, abs_of_pos (sub_pos.mpr hl)]
  refine (mul_lt_mul_of_pos_left hsmall (pow_pos hb 2)).trans_le ?_
  rw [radius, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right (precision j) (by positivity)

theorem accurate (h : Bounds x) : Stability.Accurate x (Stability.ratio U V) := by
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨5*N,?_⟩
  intro j hj
  have hn : (N : ℝ) ≤ order j := by
    exact_mod_cast (show N ≤ order j by unfold order; omega)
  have hp : (1 : ℝ) ≤ order j := by exact_mod_cast order_pos j
  have ho : (0 : ℝ) < order j := zero_lt_one.trans_le hp
  have hh : (order j : ℝ) ≤ (order j : ℝ)^6 := by
    simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 6)
  apply (error h j).trans
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact (div_lt_iff₀ he).mp (hN.trans_le (hn.trans hh))

theorem BX04 (h : Bounds x) : H3 x ↔ Stability.Residues U V :=
  Stability.BX04 V_pos (accurate h)

end
end KThetaAnchor.Entries
