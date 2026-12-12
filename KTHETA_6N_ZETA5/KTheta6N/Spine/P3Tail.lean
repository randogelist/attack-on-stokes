import KTheta6N.Spine.P2Small
import KTheta6N.Spine.P2High

/-!
# Tail prime geometry and pole values

These candidate lemmas reduce two local tail estimates. Their native Lean
build and theorem-level axiom reports are still required. They do not prove
the tail determinant bound: residues and polynomial-part denominators must
still be handled, especially in the range 12n < p ≤ 16n.
-/

open Polynomial

namespace KTheta.P3Tail

noncomputable section

/-- For a prime beyond the full signed-pole diameter, reduction mod p is
injective on the actual signed poles. -/
theorem signed_poles_injective (n p : ℕ) [Fact p.Prime]
    (hp : 16*n < p) {r s : ℤ}
    (hr : r ∈ Apery.PlK (8*n)) (hs : s ∈ Apery.PlK (8*n))
    (he : (r : ZMod p) = (s : ZMod p)) : r = s := by
  have hr' := Phase2Small.signed_pole_bounds n r hr
  have hs' := Phase2Small.signed_pole_bounds n s hs
  have hpz : (16 : ℤ) * (n : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hd : (p : ℤ) ∣ r - s := (Apery.zmod_eq_iff_dvd (p := p)).mp he
  have hlt : |r-s| < (p : ℤ) := by rw [abs_lt]; constructor <;> omega
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hlt)

/-- Every positive pole value is p-integral throughout the entire tail range.
This concerns the pole functional, not the corresponding residue weight. -/
theorem pole_value_integral (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (ha : 1 ≤ a) (ha8 : a ≤ 8*n) :
    Apery.GV p (Apery.poleValue a) 0 := by
  apply CustomHigh.lowPole_integral n p a hn (by omega) ha
  omega

/-- If two pole indices are complementary modulo a tail prime, the pair
lies above 4n and the prime lies in the only possible collision strip. -/
theorem complementary_pair_location (n p a b : ℕ)
    (hp : 12*n < p) (ha : a ≤ 8*n) (hb : b ≤ 8*n)
    (hpair : a+b = p) :
    4*n < a ∧ 4*n < b ∧ p ≤ 16*n := by
  omega

end
end KTheta.P3Tail
