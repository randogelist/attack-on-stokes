import FourierPair

/-! Every unordered pair leaves a nonnegative remainder. The diagonal
leaves an explicit multiple of the cube. -/
noncomputable section
namespace Peng.Fourier
open Finset

def outgoing (h : ℝ → ℝ) (a b : ℕ) :=
  if a < b then h (ratio a b) else 2

def spent (h : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  outgoing h a b * (q x a b)^2 +
    (2-h (1+ratio a b)) * (q x a (a+b))^2

def gap (rows : Rows) (h : ℝ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  spent h x a b - 2 * corr rows x a b - cubic x a b / scale

variable {rows : Rows} {h : ℝ → ℝ} {x : ℕ → ℝ} {a b : ℕ}

theorem ratio_gt (ha : 1 ≤ a) (hlt : a < b) : 1 < ratio a b :=
  (one_lt_div (by positivity : 0 < (a:ℝ))).mpr (by exact_mod_cast hlt)

theorem spent_nonneg (hh : ∀ r : ℝ, 1 < r → 0 ≤ h r ∧ h r < 2)
    (x : ℕ → ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 0 ≤ spent h x a b := by
  have ho : 0 ≤ outgoing h a b := by
    unfold outgoing
    split
    · exact (hh _ (ratio_gt ha (by assumption))).1
    · norm_num
  have hu := sub_pos.mpr (hh (1+ratio a b) (lt_add_of_pos_right _ (ratio_pos ha hb))).2
  exact add_nonneg (mul_nonneg ho (sq_nonneg _)) (mul_nonneg hu.le (sq_nonneg _))

theorem gap_zero (hh : ∀ r : ℝ, 1 < r → 0 ≤ h r ∧ h r < 2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hz : x a = 0 ∨ x b = 0) :
    0 ≤ gap rows h x a b := by
  have hs := spent_nonneg hh x ha hb
  rcases hz with h0 | h0 <;> simpa [gap,corr,cubic,mass,h0] using hs

private theorem factor_bound {D d X Y A B : ℝ}
    (hy : 0 < Y) (hd : 0 ≤ D) (hxy : D ≤ X*Y)
    (he : d^2 = D*A^2*B^2) :
    2*d ≤ X*A^2+Y*B^2 := by
  have hx : 0 ≤ X := nonneg_of_mul_nonneg_left (hd.trans hxy) hy
  apply square_le_sum (mul_nonneg hx (sq_nonneg _)) (mul_nonneg hy.le (sq_nonneg _))
  rw [he]
  calc
    _ ≤ X*Y*A^2*B^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

theorem gap_diag (hh : ∀ r : ℝ, 1 < r → 0 ≤ h r ∧ h r < 2)
    (hd : Diagonal rows h) (hx : ∀ i, 0 ≤ x i) (ha : 1 ≤ a) :
    2*(406/1000)*(y x a)^3 ≤ gap rows h x a a := by
  have hr : ratio a a = 1 := div_self (by positivity : (a:ℝ) ≠ 0)
  have he := cubic_scale_sq ha ha hx
  rw [hr] at he
  have hpos : 0 < 2*(2-h 2) := mul_pos (by norm_num)
    (sub_pos.mpr (hh 2 (by norm_num)).2)
  have hxy : demandSq 1 ≤ 4*(1-F rows 0 0-406/1000)*(2*(2-h 2)) := by
    unfold Diagonal at hd
    linarith only [hd]
  have hb := factor_bound hpos (by unfold demandSq; positivity) hxy he
  have hy : (y x a)^3 = (q x a a)^2 := (mass_sq hx a).symm
  have hc : corr rows x a a = (q x a a)^2*F rows 0 0 := by
    unfold corr
    rw [sub_self,sub_self,sq]
    rfl
  unfold gap spent outgoing
  rw [if_neg (lt_irrefl a),hr,show (1:ℝ)+1=2 by norm_num,hc,hy]
  linarith only [hb]

theorem gap_positive (hh : ∀ r : ℝ, 1 < r → 0 ≤ h r ∧ h r < 2)
    (ht : ∀ r z : ℝ, 1 < r → 0 < z → Test rows h r z)
    (hx : ∀ i, 0 ≤ x i) (ha : 1 ≤ a) (hlt : a < b)
    (hxa : 0 < x a) (hxb : 0 < x b) :
    0 ≤ gap rows h x a b + gap rows h x b a := by
  have hb : 1 ≤ b := by omega
  let r := ratio a b
  let z := q x b a / q x a b
  let G := F rows (Real.log r) (Real.log (r*z))
  have hr : 0 < r := ratio_pos ha hb
  have hq := q_pos hb hxa hxb
  have hz : 0 < z := div_pos (q_pos ha hxb hxa) hq
  have hy : 0 < (2-h (1+r))+(2-h (1+1/r))/(r^3*z^2) := by
    have hu := sub_pos.mpr (hh (1+r) (lt_add_of_pos_right _ hr)).2
    have hv := sub_pos.mpr (hh (1+1/r) (lt_add_of_pos_right _ (by positivity))).2
    exact add_pos hu (div_pos hv (by positivity))
  have hd : 0 ≤ demandSq r := by unfold demandSq; positivity
  have hv : 2*(cubic x a b / scale) ≤
      (h r + 2*z^2 - 4*z*G)*(q x a b)^2 +
      ((2-h (1+r))+(2-h (1+1/r))/(r^3*z^2))*(q x a (a+b))^2 :=
    factor_bound hy hd (ht r z (ratio_gt ha hlt) hz) (cubic_scale_sq ha hb hx)
  have he : (q x b (b+a))^2 = (q x a (a+b))^2 / (r^3*z^2) := by
    rw [add_comm b a, q_sq hx, q_sq hx, eq_div_iff (by positivity)]
    calc
      _ = (r^3*z^2*x b) * (v x (a+b))^2 := by ring
      _ = _ := by rw [show r^3*z^2*x b = x a from z_sq hx ha hb hxa hxb]
  have zq : q x b a = z * q x a b := (div_mul_cancel₀ _ hq.ne').symm
  have hc : corr rows x a b = q x a b * q x b a * G :=
    z_corr hx ha hb hxa hxb
  have hcub : cubic x b a = cubic x a b := by
    unfold cubic kernel
    rw [add_comm b a]
    ring
  unfold gap spent outgoing
  rw [hcub, corr_swap rows x a b, hc, if_pos hlt, if_neg (not_lt.mpr hlt.le),
    ratio_swap a b, he, zq]
  change 0 ≤ (h r * _ + (2-h (1+r)) * _ - _ - _) +
    (2 * _ + (2-h (1+1/r)) * _ - _ - _)
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

theorem gap_offdiag (hh : ∀ r : ℝ, 1 < r → 0 ≤ h r ∧ h r < 2)
    (ht : ∀ r z : ℝ, 1 < r → 0 < z → Test rows h r z)
    (hx : ∀ i, 0 ≤ x i) (ha : 1 ≤ a) (hlt : a < b) :
    0 ≤ gap rows h x a b + gap rows h x b a := by
  have hb : 1 ≤ b := by omega
  by_cases p : x a = 0 ∨ x b = 0
  · exact add_nonneg (gap_zero hh ha hb p) (gap_zero hh hb ha p.symm)
  push Not at p
  exact gap_positive hh ht hx ha hlt ((hx a).lt_of_ne p.1.symm) ((hx b).lt_of_ne p.2.symm)

end Peng.Fourier
