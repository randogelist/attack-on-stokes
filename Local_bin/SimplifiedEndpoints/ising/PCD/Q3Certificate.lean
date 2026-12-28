import PCD.Q3BaseBounds

/-! One interval argument for the nine square-loop certificates. Each row supplies
its root interval, two rounded exponent bounds, two exponential bounds, and the
requested final interval. All remaining obligations are rational inequalities. -/

namespace PCD.SquareLoop

noncomputable section

/-- Evaluating at `c = 2` gives the bond variable; `c = 4` gives its transform. -/
def bond (c x : ℝ) : ℝ := 2 * (x - 1) / (c - x)

def exponentAt (d : ℕ) (logValue root anchor : ℝ) : ℝ :=
  (((d - 1 : ℕ) : ℝ) / 2) * logValue * (bond 4 root / anchor) ^ 4

def probability (v : ℝ) : ℝ := v / (1 + v)

def taylor7 (x : ℝ) : ℝ := ∑ m ∈ Finset.range 7, x ^ m / m.factorial

private theorem bond_pos {c x : ℝ} (h1 : 1 < x) (hc : x < c) : 0 < bond c x :=
  div_pos (mul_pos (by norm_num) (sub_pos.mpr h1)) (sub_pos.mpr hc)

private theorem bond_lt {c x y : ℝ} (h1 : 1 < x) (hxy : x < y) (hc : y < c) :
    bond c x < bond c y := by
  unfold bond
  exact div_lt_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

private theorem product_lt {a b u v : ℝ} (ha : 0 < a) (hab : a < b)
    (hu : 0 < u) (huv : u < v) : a * u < b * v :=
  (mul_lt_mul_of_pos_right hab hu).trans (mul_lt_mul_of_pos_left huv (ha.trans hab))

/-- Increasing the log and root and decreasing the denominator increases the exponent. -/
private theorem exponent_lt {d : ℕ} {l l' x y a b : ℝ}
    (hd : 0 < ((d - 1 : ℕ) : ℝ) / 2) (hl : 0 < l) (hlog : l < l')
    (hx : 1 < x) (hxy : x < y) (hy : y < 4) (ha : 0 < a) (hab : a < b) :
    exponentAt d l x b < exponentAt d l' y a := by
  have hr : 0 < bond 4 x / b :=
    div_pos (bond_pos hx (hxy.trans hy)) (ha.trans hab)
  have hratio : bond 4 x / b < bond 4 y / a :=
    div_lt_div₀ (bond_lt hx hxy hy) hab.le (bond_pos (hx.trans hxy) hy).le ha
  exact product_lt (mul_pos hd hl) (mul_lt_mul_of_pos_left hlog hd)
    (pow_pos hr 4) (pow_lt_pow_left₀ hratio hr.le (by decide : 4 ≠ 0))

private theorem probability_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    probability x < probability y := by
  unfold probability
  apply (div_lt_div_iff₀ (by linarith : 0 < 1 + x) (by linarith : 0 < 1 + y)).2
  nlinarith

theorem enclosure {d : ℕ} {xL xU deltaLo deltaHi eL eU pL pU : ℝ}
    (hroot : xL < root2 d ∧ root2 d < xU)
    (hd : 0 < ((d - 1 : ℕ) : ℝ) / 2) (hx : 1 < xL) (hxU : xU < 2)
    (hdeltaLo : deltaLo < exponentAt d (rat 4054651081 10000000000) xL (rat 3203772411 10000000000))
    (hdeltaHi : exponentAt d (rat 40546510811 100000000000) xU (rat 320377241 1000000000) < deltaHi)
    (hdeltaLo0 : 0 ≤ deltaLo) (hdeltaHi0 : 0 ≤ deltaHi) (hdeltaHi1 : deltaHi ≤ 1) (heL0 : 0 < eL)
    (hseriesL : eL < taylor7 deltaLo)
    (hseriesU : taylor7 deltaHi + deltaHi ^ 7 * (7 + 1) / (Nat.factorial 7 * 7) < eU)
    (hpL : pL < probability (bond 2 xL * eL))
    (hpU : probability (bond 2 xU * eU) < pU) :
    pL < pSquare d ∧ pSquare d < pU := by
  obtain ⟨hl, hu⟩ := hroot
  have hroot1 := hx.trans hl
  have hroot2 := hu.trans hxU
  obtain ⟨hlogL, hlogU⟩ := log_three_halves_bounds
  obtain ⟨htL, htU⟩ := tB2_bounds
  have hlog0 : 0 < rat 4054651081 10000000000 := by norm_num [rat]
  have ht0 : 0 < rat 320377241 1000000000 := by norm_num [rat]
  have hlower : deltaLo < deltaSquare d :=
    hdeltaLo.trans (exponent_lt hd hlog0 hlogL hx hl (by linarith) (ht0.trans htL) htU)
  have hupper : deltaSquare d < deltaHi :=
    (exponent_lt hd (hlog0.trans hlogL) hlogU hroot1 hu (by linarith) ht0 htL).trans hdeltaHi
  have hexpL : eL < Real.exp (deltaSquare d) :=
    (hseriesL.trans_le (Real.sum_le_exp_of_nonneg hdeltaLo0 7)).trans (Real.exp_strictMono hlower)
  have hexpU : Real.exp (deltaSquare d) < eU :=
    ((Real.exp_strictMono hupper).trans_le (Real.exp_bound' hdeltaHi0 hdeltaHi1 (by decide : 0 < 7))).trans hseriesU
  have hbondL := bond_lt hx hl hroot2
  have hbondU := bond_lt hroot1 hu hxU
  have hbond0 := bond_pos hx (hl.trans hroot2)
  have hexp0 := Real.exp_pos (deltaSquare d)
  exact ⟨hpL.trans (probability_lt (mul_pos hbond0 heL0)
      (product_lt hbond0 hbondL heL0 hexpL)),
    (probability_lt (mul_pos (hbond0.trans hbondL) hexp0)
      (product_lt (hbond0.trans hbondL) hbondU hexp0 hexpU)).trans hpU⟩

theorem rounds_of_enclosure {x pL pU : ℝ} {n : ℕ} (h : pL < x ∧ x < pU)
    (hl : (n : ℝ) / 100000000 - 1 / 200000000 < pL)
    (hu : pU < (n : ℝ) / 100000000 + 1 / 200000000) : roundsTo8Real x n :=
  ⟨hl.trans h.1, h.2.trans hu⟩

end
end PCD.SquareLoop
