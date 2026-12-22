import CX_CUT_UNCONDITIONAL.Spine.Registry
import Mathlib.Logic.Equiv.List

/-! The code uses an order to select an atom. This order is independent
of the cofactor at which that atom is later evaluated. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment

def possibleSlots : List ℕ :=
  [724, 1154, 1570, 1684, 2314, 2452, 4234, 4420, 7202, 7444,
    11554, 11860, 17674, 18052, 25994, 26452]

def touched (m : ℕ) : Prop := ∃ j ∈ possibleSlots, j ∣ m

private theorem pair_right_sq (a b : ℕ) : b*b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · omega
  · have l : b * b ≤ a * a := Nat.mul_le_mul (le_of_not_gt h) (le_of_not_gt h)
    omega

private theorem list_length_code (l : List ℤ) : l.length ≤ Encodable.encode l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Encodable.encode_list_cons]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair _ _))

private theorem list_code_five (l : List ℤ) (hl : 3 ≤ l.length) :
    5 ≤ Encodable.encode l := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    rw [List.length_cons] at hl
    have low : 2 ≤ Encodable.encode l := (show 2 ≤ l.length by omega).trans
      (list_length_code l)
    rw [Encodable.encode_list_cons]
    have h : 4 ≤ Nat.pair (Encodable.encode x) (Encodable.encode l) :=
      (Nat.mul_le_mul low low).trans (pair_right_sq _ _)
    omega

/-- A code selected at any positive order is outside the E06 range. -/
theorem code_positive_order (r : Row) (k : ℕ) (hk : 1 ≤ k) :
    390625 ≤ code r k := by
  let l := (List.range (2^k+1)).map (digit r k)
  have hl : 3 ≤ l.length := by
    have h : 2 ≤ (2:ℕ)^k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
    simp only [l, List.length_map, List.length_range]
    omega
  have q := list_code_five l hl
  have t : 25 ≤ Encodable.encode (r.pole, l) := by
    rw [Encodable.encode_prod_val]
    exact (Nat.mul_le_mul q q).trans (pair_right_sq _ _)
  have u : 625 ≤ Encodable.encode (cell r k) := by
    change 625 ≤ Encodable.encode (r.cost, (r.pole, l))
    rw [Encodable.encode_prod_val]
    exact (Nat.mul_le_mul t t).trans (pair_right_sq _ _)
  rw [code, Encodable.encode_prod_val]
  exact (Nat.mul_le_mul u u).trans (pair_right_sq _ _)

def zeroSlot (c : ℕ) (b : Bool) : ℕ :=
  2 * (Encodable.encode ((0 : ℕ), c, b, ([0,0] : List ℤ)) + 1)

private theorem zero_code (r : Row) : 2 * (code r 0 + 1) = zeroSlot r.cost r.pole := by
  have dz (n : ℕ) : digit r 0 n = 0 := by
    simp [digit, part, lag]
  have h : cell r 0 = (r.cost, r.pole, ([0,0] : List ℤ)) := by
    unfold cell
    rw [show List.range (2^0+1) = [0,1] from rfl]
    simp [dz]
  simp only [code, h, zeroSlot]

private theorem zero_slot_mem (c : ℕ) (b : Bool) (hc : 3 ≤ c) (hu : c ≤ 10) :
    zeroSlot c b ∈ possibleSlots := by
  interval_cases c <;> cases b <;> decide

theorem atom_slot_mem (x : Atom) (k : ℕ)
    (hu : 2 * (code x.data.row k + 1) ≤ 29869) :
    2 * (code x.data.row k + 1) ∈ possibleSlots := by
  have hk : k = 0 := by
    by_contra hn
    have h := code_positive_order x.data.row k (by omega)
    omega
  have hc : x.data.row.cost ≤ 10 := by
    by_contra hn
    have h : 11 ≤ x.data.row.cost := by omega
    have u : 132 ≤ x.data.row.cost*x.data.row.cost + x.data.row.cost :=
      Nat.add_le_add (Nat.mul_le_mul h h) h
    have lb := cost_code_lower x.data.row k
    rw [pow_two] at lb
    have hh : 17424 ≤ code x.data.row k := (Nat.mul_le_mul u u).trans lb
    omega
  rw [hk, zero_code]
  exact zero_slot_mem _ _ (atom_cost_ge_three x) hc

theorem universal_same_unlisted (S T : Registry) (j : ℕ)
    (hj : 1 ≤ j) (hu : j ≤ 29869) (miss : j ∉ possibleSlots) :
    UniversalRows S j = UniversalRows T j := by
  classical
  by_cases odd : j % 2 = 1
  · exact universal_slot_eq S T j (Or.inr odd)
  have empty (A : Registry) : pick A (j/2-1) = rationalRow := by
    unfold pick
    rw [dif_neg]
    rintro ⟨x, _, k, e⟩
    have he : 2 * (code x.data.row k + 1) = j := by omega
    apply miss
    rw [← he]
    exact atom_slot_mem x k (by omega)
  simp only [UniversalRows, joined, if_neg odd, empty]

theorem registryTotal_eq_untouched (S T : Registry) (m : ℕ)
    (hu : m ≤ 29869) (miss : ¬ touched m) : registryTotal S m = registryTotal T m := by
  unfold registryTotal total
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hlt : i < m := Finset.mem_range.mp hi
  unfold term
  split_ifs with hd
  · have no : i + 1 ∉ possibleSlots := fun hit => miss ⟨i+1, hit, hd⟩
    have ce : cut (UniversalRows S) (i+1) = cut (UniversalRows T) (i+1) := by
      change oneCut (UniversalRows S (i+1)) = oneCut (UniversalRows T (i+1))
      rw [universal_same_unlisted S T _ (by omega) (by omega) no]
    rw [ce]
  · rfl

theorem registryTotal_eq_below724 (S T : Registry) (m : ℕ) (hm : m < 724) :
    registryTotal S m = registryTotal T m := by
  by_cases z : m = 0
  · exact registryTotal_eq S T m (Or.inl (by omega))
  apply registryTotal_eq_untouched S T m (by omega)
  rintro ⟨j,hj,hd⟩
  have h := Nat.le_of_dvd (by omega : 0 < m) hd
  simp [possibleSlots] at hj
  omega

def SparseDifferenceTarget : Prop :=
  ∀ (S T : Registry) (m : ℕ), 1 ≤ m → m ≤ 29869 → touched m →
    |registryTotal S m - registryTotal T m| <
      (if m ≤ 28129 then (64 : ℝ) else 320) * (m : ℝ)^3

theorem difference_iff_sparse : RegistryDifferenceTarget ↔ SparseDifferenceTarget := by
  constructor
  · exact fun h S T m lo hi _ => h S T m lo hi
  · intro h S T m lo hi
    by_cases hit : touched m
    · exact h S T m lo hi hit
    · rw [registryTotal_eq_untouched S T m hi hit, sub_self, abs_zero]
      have hp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr lo
      split_ifs <;> positivity

end CutConstruction
end
