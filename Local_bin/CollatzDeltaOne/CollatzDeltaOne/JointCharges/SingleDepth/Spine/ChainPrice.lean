import CollatzDeltaOne.PrimeTransfer.Prices.RefinedDensity

/-!
Use the full exponent range of the inverse chain.  Its final factor q
already pays for the extra ternary digit needed to cover all units.
Keep the large powers symbolic throughout.
-/
namespace CollatzDeltaOne.JointCharges.SingleDepth
open CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private def priceS : ℕ := 540000000000000000001
private def priceB : ℕ := 23237900078
private def priceD : ℕ := 23237900076
private def priceT : ℕ := 3^priceS
private def priceQ : ℕ := 3^priceB + 4

def pathBudget : ℕ := 6 * 3^priceD * priceT * priceQ

private theorem unit_paths {s b d y : ℕ} (hs : 0 < s) (hb : 0 < b)
    (hbd : s+1 ≤ b*(d+1)) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^(2*s+1)] ∧
      ∃ k : ℕ, k < 6*3^d*3^s*(3^b+4) ∧ orbit k z = 4 := by
  let T := 3^s
  let q := 3^b+4
  have h3 : 3 ∣ 3^b := dvd_pow_self 3 hb.ne'
  have ha : (3^b+1) % 3 ≠ 0 := by omega
  have hq : q = (3^b+1)+3 := by unfold q; omega
  obtain ⟨x,hx,h⟩ := Positive.Shortcut.chain d (show T = 3^s from rfl) hs hq ha
  obtain ⟨j,hj,hjy⟩ := Positive.Shortcut.from_unit hx hy (show T = 3^s from rfl)
  have hlo : 3*T ≤ q^(d+1) := by
    calc
      3*T = 3^(s+1) := (pow_succ' (3:ℕ) s).symm
      _ ≤ 3^(b*(d+1)) := Nat.pow_le_pow_right (by decide) hbd
      _ = (3^b)^(d+1) := pow_mul (3:ℕ) b (d+1)
      _ ≤ q^(d+1) := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  have hlim : 4*T*T ≤ 2*T*q^(d+1) := by
    calc
      4*T*T = 2*T*(2*T) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right T (by decide : 2 ≤ 3)).trans hlo)
  obtain ⟨z,k,hk,hz,ho⟩ := h j (hj.trans_le hlim)
  refine ⟨z, ?_, k, lt_of_le_of_lt (Nat.le_add_right k _) hk, ho⟩
  rw [two_mul s, pow_succ, pow_add (3:ℕ) s s,
      show 3^s * 3^s * 3 = 3*T*T by unfold T; ring]
  exact hz.trans hjy

theorem cover (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^Positive.Windows.ChainBound.estimate.rank] ∧
      ∃ k : ℕ, k < pathBudget ∧ CollatzAP.orbit k z = 4 := by
  rw [show Positive.Windows.ChainBound.estimate.rank = 2*priceS+1 by decide]
  unfold pathBudget priceT priceQ
  exact unit_paths (s := priceS) (b := priceB) (d := priceD)
    (by decide) (by decide) (by decide) hy

private theorem price_saving (s d b : ℕ) (hb : 4 ≤ b) :
    8 * (6*3^d*3^s*(3^b+4)) ≤ 2 * 3^(s+d+b+3) := by
  have h32 : 32 ≤ (3:ℕ)^b :=
    (by decide : 32 ≤ (3:ℕ)^4).trans (Nat.pow_le_pow_right (by decide) hb)
  have hq : 8*(3^b+4) ≤ 9*3^b := by omega
  calc
    8 * (6*3^d*3^s*(3^b+4)) = 6*3^d*3^s*(8*(3^b+4)) := by ring
    _ ≤ 6*3^d*3^s*(9*3^b) := Nat.mul_le_mul_left _ hq
    _ = 2 * 3^(s+d+b+3) := by
      rw [pow_add (3:ℕ) (s+d+b) 3, pow_add (3:ℕ) (s+d) b, pow_add (3:ℕ) s d]
      ring

theorem saving :
    8 * pathBudget ≤ 2 * 3^(Positive.Windows.ChainBound.rank-1) := by
  rw [show Positive.Windows.ChainBound.rank-1 = priceS+priceD+priceB+3 by decide]
  unfold pathBudget priceT priceQ
  exact price_saving priceS priceD priceB (by decide)

end CollatzDeltaOne.JointCharges.SingleDepth
