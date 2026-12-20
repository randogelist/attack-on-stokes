import CXFourthConverse.Spine.Arithmetic
import CXFourthConverse.Sharp.Spine.LogWindow

/-! Compare the integer test at a single cutoff and recover the original CX. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open Filter

def Test (m : ℕ) : Prop :=
  (m^2+4)^(m^10) < m^(2*m^10) * primeProduct (m^4)^8

def From (s : ℕ) : Prop :=
  ∀ m : ℕ, s ≤ m → Test m

def DeficitLE (m : ℕ) (d : ℝ) : Prop :=
  (m : ℝ)^8/2 - d*(m : ℝ)^6 ≤ logC (m^4)

/-- The cutoff m=5 is handled separately by the finite upper certificate. -/
def Prefix : Prop :=
  ∀ m : ℕ, 6 ≤ m → m < 32 → DeficitLE m (917/1000)

/-- The product is positive even at the empty prefix. -/
private theorem prod_pos (N : ℕ) : 0 < primeProduct N := by
  unfold primeProduct
  apply Finset.prod_pos
  intro p _
  split_ifs with hp
  · exact pow_pos hp.pos _
  · exact Nat.zero_lt_one

theorem test_iff (m : ℕ) (hm : 1 ≤ m) :
    Test m ↔ (m : ℝ)^10/8 * Real.log (1+4/(m : ℝ)^2) < logC (m^4) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc : (0 : ℝ) < primeProduct (m^4) := Nat.cast_pos.mpr (prod_pos _)
  have he : Real.log (1+4/(m : ℝ)^2) =
      Real.log ((m : ℝ)^2+4) - Real.log ((m : ℝ)^2) := by
    rw [← Real.log_div (by positivity) (pow_ne_zero 2 hm'.ne')]
    congr 1
    field_simp <;> ring
  unfold Test logC
  rw [pow_mul, ← Nat.cast_lt (α := ℝ)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow]
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), he]
  simp only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

theorem test_of_deficit {m : ℕ} (hm : 1 ≤ m) {d : ℝ}
    (low : DeficitLE m d) (cost : (8/3 : ℝ) < (1-d)*(m : ℝ)^2) :
    Test m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply (test_iff m hm).mpr
  refine lt_of_le_of_lt (scaled_window m hm').2 ?_
  unfold DeficitLE at low
  linarith only [low, mul_lt_mul_of_pos_right cost (show 0 < (m : ℝ)^4 by positivity)]

theorem test_of_prefix (h : Prefix) {m : ℕ} (hm : 6 ≤ m) (hm' : m < 32) :
    Test m := by
  apply test_of_deficit (by omega : 1 ≤ m) (h m hm hm')
  have hx : (6 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) hx 2]

/-- Every full tail supplies B = 1, independently of the exponent. -/
theorem cx_of_from {s : ℕ} (h : From s) : CX_PNT_Q_FOURTH := by
  intro a ha _
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (1 : ℕ)] with m hms hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ (m : ℝ)^4 := one_le_pow₀ hm'
  have hp := Real.rpow_le_rpow_of_exponent_le h1 ha.le
  rw [← Real.sqrt_eq_rpow, show (m : ℝ)^4 = ((m : ℝ)^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg (m : ℝ))] at hp
  rw [show ((m : ℝ)^2)^2 = (m : ℝ)^4 by ring] at hp
  have hb := lt_of_le_of_lt (scaled_window m (zero_lt_one.trans_le hm')).1
    ((test_iff m hm).mp (h m hms))
  unfold logC at hb
  rw [Nat.cast_pow, one_mul]
  have h4 : 0 < (m : ℝ)^4 := zero_lt_one.trans_le (one_le_pow₀ hm')
  apply (le_div_iff₀ h4).mpr
  linarith only [hb, mul_le_mul_of_nonneg_right hp h4.le]

theorem rh_of_from {s : ℕ} (h : From s) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_CX_PNT_Q_FOURTH (cx_of_from h)

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
