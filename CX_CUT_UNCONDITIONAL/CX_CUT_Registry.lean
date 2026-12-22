import UniversalRows

/-! Registry invariance from the cost, the pairing function and divisor support. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment Finset

theorem atom_cost_ge_three (x : Atom) : 3 ≤ x.data.row.cost := by
  let f := fun i : Fin x.data.degree => (2 : ℝ) + ‖x.data.shifts i‖
  have hp : (2 : ℝ)^x.data.degree ≤ ∏ i : Fin x.data.degree, f i := by
    have le : (∏ _i : Fin x.data.degree, (2 : ℝ)) ≤ ∏ i : Fin x.data.degree, f i :=
      Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => by
        exact le_add_of_nonneg_right (norm_nonneg _))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using le
  have hd := x.degree_pos
  have hq : (1 : ℝ) ≤ x.data.conductor := by exact_mod_cast x.conductor_pos
  have ht : 1 < (x.data.conductor : ℝ) * ∏ i : Fin x.data.degree, f i := by
    have h : (1 : ℝ) < 2^x.data.degree :=
      one_lt_pow₀ (by norm_num) (by omega)
    have p := h.trans_le hp
    exact p.trans_le (le_mul_of_one_le_left (by linarith only [p]) hq)
  have hc : 0 < ⌈Real.log ((x.data.conductor : ℝ) * ∏ i : Fin x.data.degree, f i) /
      Real.log 2⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (Real.log_pos ht) (Real.log_pos (by norm_num)))
  change 3 ≤ 1 + x.data.degree +
    ⌈Real.log ((x.data.conductor : ℝ) * ∏ i : Fin x.data.degree, f i) / Real.log 2⌉₊
  omega

private theorem left_square (a b : ℕ) : a*a + a ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · have l : a * a ≤ b * b := Nat.mul_le_mul h.le h.le
    omega
  · omega

private theorem right_square (a b : ℕ) : b*b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · omega
  · have l : b * b ≤ a * a := Nat.mul_le_mul (le_of_not_gt h) (le_of_not_gt h)
    omega

theorem cost_code_lower (r : Row) (k : ℕ) :
    (r.cost*r.cost + r.cost)^2 ≤ code r k := by
  rw [code, Encodable.encode_prod_val, pow_two]
  have low : r.cost*r.cost + r.cost ≤ Encodable.encode (cell r k) := by
    rw [cell, Encodable.encode_prod_val, Encodable.encode_nat]
    exact left_square _ _
  exact (Nat.mul_le_mul low low).trans (right_square _ _)

theorem atom_code_lower (x : Atom) (k : ℕ) : 144 ≤ code x.data.row k := by
  have h := atom_cost_ge_three x
  have t : 12 ≤ x.data.row.cost * x.data.row.cost + x.data.row.cost :=
    Nat.add_le_add (Nat.mul_le_mul h h) h
  apply le_trans _ (cost_code_lower x.data.row k)
  rw [pow_two]
  exact Nat.mul_le_mul t t

theorem pick_prefix (S : Registry) (u : ℕ) (hu : u < 144) :
    pick S u = rationalRow := by
  classical
  unfold pick
  apply dif_neg
  rintro ⟨x, _, k, e⟩
  have h := atom_code_lower x k
  omega

theorem universal_slot_eq (S T : Registry) (j : ℕ) (hj : j < 290 ∨ j % 2 = 1) :
    UniversalRows S j = UniversalRows T j := by
  unfold UniversalRows joined
  split_ifs with h
  · rfl
  · have hu : j/2-1 < 144 := by omega
    rw [pick_prefix S _ hu, pick_prefix T _ hu]

def registryTotal (S : Registry) (m : ℕ) : ℝ := total (cut (UniversalRows S)) m

/-- An unconditional identity for all registries and infinitely many indices. -/
theorem registryTotal_eq (S T : Registry) (m : ℕ) (hm : m < 290 ∨ m % 2 = 1) :
    registryTotal S m = registryTotal T m := by
  unfold registryTotal total
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hlt : i < m := Finset.mem_range.mp hi
  unfold term
  split_ifs with hd
  · have good : i + 1 < 290 ∨ (i + 1) % 2 = 1 := by
      rcases hm with hs | ho
      · exact Or.inl (by omega)
      · right
        by_contra he
        have h₂ : 2 ∣ i+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have h₀ := Nat.mod_eq_zero_of_dvd (dvd_trans h₂ hd)
        omega
    have ce : cut (UniversalRows S) (i+1) = cut (UniversalRows T) (i+1) := by
      change oneCut (UniversalRows S (i+1)) = oneCut (UniversalRows T (i+1))
      rw [universal_slot_eq S T _ good]
    rw [ce]
  · rfl

theorem registryTotal_odd (S T : Registry) (n : ℕ) :
    registryTotal S (2*n+1) = registryTotal T (2*n+1) :=
  registryTotal_eq S T _ (Or.inr (by omega))

end CutConstruction
end
