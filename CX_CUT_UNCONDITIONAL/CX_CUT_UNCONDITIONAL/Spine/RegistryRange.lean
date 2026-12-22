import CX_CUT_UNCONDITIONAL.E05

/-! The digit list in each cell raises the first possible registry slot to 724. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment

private theorem pair_right_sq_add (a b : ℕ) : b * b + a ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · exact le_rfl
  · have hs : b * b ≤ a * a := Nat.mul_le_mul (le_of_not_gt h) (le_of_not_gt h)
    omega

private theorem pair_right_sq (a b : ℕ) : b * b ≤ Nat.pair a b :=
  (Nat.le_add_right _ _).trans (pair_right_sq_add a b)

private theorem atom_code_ge361 (x : Atom) (k : ℕ) : 361 ≤ code x.data.row k := by
  let r := x.data.row
  let digits := (List.range (2^k + 1)).map (digit r k)
  have hd : 2 ≤ Encodable.encode digits := by
    apply le_trans _ (Encodable.length_le_encode digits)
    unfold digits
    rw [List.length_map, List.length_range]
    have h : 0 < (2 : ℕ)^k := by positivity
    omega
  have hb : 4 ≤ Encodable.encode (r.pole, digits) := by
    rw [Encodable.encode_prod_val]
    exact (Nat.mul_le_mul hd hd).trans (pair_right_sq _ _)
  have hc : 19 ≤ Encodable.encode (cell r k) := by
    rw [cell, Encodable.encode_prod_val, Encodable.encode_nat]
    exact (Nat.add_le_add (Nat.mul_le_mul hb hb) (atom_cost_ge_three x)).trans
      (pair_right_sq_add _ _)
  rw [code, Encodable.encode_prod_val]
  exact (Nat.mul_le_mul hc hc).trans (pair_right_sq _ _)

private theorem pick_prefix361 (S : Registry) (u : ℕ) (hu : u < 361) :
    pick S u = rationalRow := by
  classical
  unfold pick
  apply dif_neg
  rintro ⟨x, _, k, e⟩
  have h := atom_code_ge361 x k
  omega

theorem universal_slot_eq724 (S T : Registry) (j : ℕ) (hj : j < 724 ∨ j % 2 = 1) :
    UniversalRows S j = UniversalRows T j := by
  unfold UniversalRows joined
  split_ifs with h
  · rfl
  · have hu : j/2-1 < 361 := by omega
    rw [pick_prefix361 S _ hu, pick_prefix361 T _ hu]

end CutConstruction
end
