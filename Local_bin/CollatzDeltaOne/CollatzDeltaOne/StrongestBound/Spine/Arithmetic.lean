import CollatzDeltaOne.StrongestBound.Spine.Rows

/-!
Directed rational comparisons for the selected schedule.
All integer inequalities below use ordinary kernel reduction.
This is source for a future worker check, not a check receipt.
-/
namespace CollatzDeltaOne.StrongestBound
noncomputable section

set_option exponentiation.threshold 100000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Only use positive denominators when comparing these pairs. -/
structure Quote where
  n : ℕ
  d : ℕ

namespace Quote
def val (x : Quote) : ℝ := (x.n : ℝ) / (x.d : ℝ)
def times (x y : Quote) : Quote := ⟨x.n * y.n, x.d * y.d⟩
def power (x : Quote) (k : ℕ) : Quote := ⟨x.n ^ k, x.d ^ k⟩

theorem times_val (x y : Quote) : (times x y).val = x.val * y.val := by
  simp only [times, val, Nat.cast_mul, div_mul_div_comm]

theorem power_val (x : Quote) (k : ℕ) : (power x k).val = x.val ^ k := by
  simp only [power, val, Nat.cast_pow, div_pow]

theorem compareLE (x y : Quote) (hx : 0 < x.d) (hy : 0 < y.d)
    (h : x.n * y.d ≤ y.n * x.d) : x.val ≤ y.val := by
  unfold val
  apply (div_le_div_iff₀ (show (0 : ℝ) < x.d from Nat.cast_pos.mpr hx)
    (show (0 : ℝ) < y.d from Nat.cast_pos.mpr hy)).mpr
  exact_mod_cast h

theorem compareLT (x y : Quote) (hx : 0 < x.d) (hy : 0 < y.d)
    (h : x.n * y.d < y.n * x.d) : x.val < y.val := by
  unfold val
  apply (div_lt_div_iff₀ (show (0 : ℝ) < x.d from Nat.cast_pos.mpr hx)
    (show (0 : ℝ) < y.d from Nat.cast_pos.mpr hy)).mpr
  exact_mod_cast h

theorem positive (x : Quote) (hn : 0 < x.n) (hd : 0 < x.d) : 0 < x.val :=
  div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
end Quote

namespace Schedule
open Quote

def budget : ℕ := 2935
def headerUnits : ℕ := 228265949329
def terminalPower : ℕ := 74714
def routePrice : Quote := ⟨6510040756544801646324413358281092550532484535416771907266469931721122687068667904, 2^296⟩
def kappa : Quote := ⟨999999999999999, 10^15⟩
def ticket : Quote := ⟨342000000, 2^753 * 105348130897⟩
def bid (c j : ℕ) : Quote := ⟨525328551892 * 49999999, c * (49999999 - j)⟩
def b₁ := bid 424042656774 4455
def b₂ := bid 395407722891 5967
def b₃ := bid 343008254704 7977
def b₄ := bid 325430858683 10654
def b₅ := bid 356187166892 14225
def rhoN : ℕ := 441570504007332173208914199081991947
def rho : Quote := ⟨rhoN, 10^36⟩
def gap : Quote := ⟨10^36 - rhoN, 10^36⟩

def rowNumeral : Quote :=
  times (times (times (times (times (power routePrice 32)
    (power b₁ 16)) (power b₂ 8)) (power b₃ 4)) (power b₄ 2)) b₅
def allowance := times (times ticket rho) (power kappa 31)

theorem rowOK :
    rowPrice routePrice.val b₁.val b₂.val b₃.val b₄.val b₅.val ≤
      ticket.val * rho.val * kappa.val ^ 31 := by
  have h := compareLE rowNumeral allowance
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [rowNumeral, allowance, times_val, power_val, rowPrice] using h

theorem gap_eq : gap.val = 1 - rho.val := by
  norm_num [gap, rho, rhoN, val]

theorem rho_le : rho.val ≤ 1 := by
  norm_num [rho, rhoN, val]

def chainProduct : ℕ :=
  365467146126082 * 485530465776502 * 644967950906454 *
  858285793294529 * 1144112810979796
def inverseCharges : Quote :=
  ⟨(6374476862193770214 * 10^12)^5, 5968912166115666533^5 * chainProduct⟩
def meanBound := times (times (power kappa 165) (power gap 33)) inverseCharges
def cProduct : ℕ := 424042656774 * 395407722891 * 343008254704 * 325430858683 * 356187166892
def vProduct : ℕ := 34452295557 * 58900905229 * 90651990772 * 135214522107 * 209219475168
def armProduct : ℕ :=
  5681228827259315 * 5681373418341301 * 5681518013103227 * 5209092197010021 * 5210060668504021

/-- Prefix price per unit of header weight before the mean power. -/
def sourcePrice : Quote :=
  ⟨3^531 * armProduct * cProduct^33 * 342000000,
   2^55028 * 10^75 * vProduct^33 * 1124847074838⟩
def weightTotal : Quote := ⟨headerUnits * 2^(1141 + 8*(3470-budget)), 1⟩
def room : Quote := ⟨2^55 * 362602181495658842876, 3 * 10^24⟩
def logCeil : Quote := ⟨693147180559945309417234, 10^24⟩
def shellLower := times room (times (times sourcePrice meanBound) weightTotal)
def decimalQuote : Quote := ⟨243322483044101087644460, 10^14598⟩
def binaryQuote : Quote := ⟨1, 2^48416⟩
def halfQuote : Quote := ⟨243322483044101087644460, 2 * 10^14598⟩

theorem binary_lt_decimal : binaryQuote.val < decimalQuote.val :=
  compareLT binaryQuote decimalQuote (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem strictComparison :
    decimalQuote.val * (logCeil.val / 4) < shellLower.val := by
  have h := compareLT (times decimalQuote (times logCeil ⟨1,4⟩)) shellLower
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [times_val, times_val] at h
  have e : (Quote.mk 1 4).val = 1 / 4 := by norm_num [val]
  rw [e, ← mul_div_assoc, mul_one] at h
  exact h

theorem halfComparison :
    halfQuote.val * (logCeil.val / 2) < shellLower.val := by
  have h := compareLT (times halfQuote (times logCeil ⟨1,2⟩)) shellLower
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [times_val, times_val] at h
  have e : (Quote.mk 1 2).val = 1 / 2 := by norm_num [val]
  rw [e, ← mul_div_assoc, mul_one] at h
  exact h

end Schedule
end
end CollatzDeltaOne.StrongestBound
