import Spine.Poles
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
BX04. Integer coefficients in the finite part of the partial fraction
formula. The shifts in each grid are any finite subset of (0, 1).
-/

namespace OddZetaTwoThirds.Poles

private theorem sum_int {ι : Type*} {S : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ S, ∃ z : ℤ, f i = (z : ℚ)) :
    ∃ z : ℤ, (∑ i ∈ S, f i) = (z : ℚ) := by
  refine Finset.sum_induction (s := S) f (fun q => ∃ z : ℤ, q = (z : ℚ))
    ?_ ⟨0, by simp⟩ h
  rintro x y ⟨u, hu⟩ ⟨v, hv⟩
  exact ⟨u + v, by rw [hu, hv, Int.cast_add]⟩

private theorem neg_int {x : ℚ} (h : ∃ z : ℤ, x = (z : ℚ)) :
    ∃ z : ℤ, -x = (z : ℚ) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, by rw [hz, Int.cast_neg]⟩

/-- Every shifted argument stays away from every integer pole. -/
theorem shift_ne_zero {θ : ℚ} (hθ : 0 < θ ∧ θ < 1) (l k j : ℕ) :
    (l : ℚ) + θ - k + j ≠ 0 := by
  intro hz
  have he : ((l + j : ℕ) : ℚ) + θ = (k : ℚ) := by
    rw [← sub_eq_zero, Nat.cast_add]
    calc
      _ = (l : ℚ) + θ - k + j := by ring
      _ = 0 := hz
  rcases lt_or_ge (l + j) k with h | h
  · have hq : ((l + j : ℕ) : ℚ) + 1 ≤ (k : ℚ) := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt h)
    exact (ne_of_lt ((add_lt_add_right hθ.2 _).trans_le hq)) he
  · have hq : (k : ℚ) ≤ ((l + j : ℕ) : ℚ) := Nat.cast_le.mpr h
    exact (ne_of_gt (lt_of_le_of_lt hq (lt_add_of_pos_right _ hθ.1))) he

/-- The sign is the subtraction of the initial blocks in the shifted series.
The block indexed by k = 0 contributes the empty sum. -/
def constantTerm (n d s : ℕ) (B : Finset ℕ) (sh : ℕ → Finset ℚ)
    (a : ℕ → ℕ → ℕ → ℚ) : ℚ :=
  -(∑ b ∈ B, ∑ θ ∈ sh b, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
    correction d s (a b) ((l : ℚ) + θ - k) k)

/-- Each integer summand here is a group over all orders at a single pole. -/
theorem constantTerm_int {n d s : ℕ} {B : Finset ℕ} {sh : ℕ → Finset ℚ}
    {a : ℕ → ℕ → ℕ → ℚ}
    (hd : ∀ u : ℕ, 0 < u → u ≤ n → u ∣ d)
    (hθ : ∀ b ∈ B, ∀ θ ∈ sh b, 0 < θ ∧ θ < 1)
    (hV : ∀ b ∈ B, ∀ j ≤ n, ∀ i ∈ Finset.Icc 1 s, ∃ z : ℤ,
      (d : ℚ) ^ (s - i) * a b i j = (z : ℚ))
    (hz : ∀ b ∈ B, ∀ θ ∈ sh b, ∀ k ≤ n, ∀ l < k,
      (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s,
        a b i j / ((l : ℚ) + θ - k + j) ^ i) = 0) :
    ∃ z : ℤ, constantTerm n d s B sh a = (z : ℚ) := by
  unfold constantTerm
  apply neg_int
  apply sum_int
  intro b hb
  apply sum_int
  intro θ hθb
  apply sum_int
  intro k hk
  apply sum_int
  intro l hl
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact grouped_correction_integral hd
    (fun j _ => shift_ne_zero (hθ b hb θ hθb) l k j)
    (hV b hb) (hz b hb θ hθb k hkn l (Finset.mem_range.mp hl)) hkn

/-- Coefficient at order i, with arbitrary integer grid weights. -/
def coeff (n d s : ℕ) (B : Finset ℕ) (w : ℕ → ℕ → ℤ)
    (a : ℕ → ℕ → ℕ → ℚ) (i : ℕ) : ℚ :=
  ∑ b ∈ B, (w b i : ℚ) * ∑ k ∈ Finset.range (n + 1), (d : ℚ) ^ s * a b i k

/-- The bound on the order lets us factor out the remaining integer power
of d from each scaled coefficient. -/
theorem coeff_int {n d s : ℕ} {B : Finset ℕ} {a : ℕ → ℕ → ℕ → ℚ} {i : ℕ}
    (w : ℕ → ℕ → ℤ)
    (hV : ∀ b ∈ B, ∀ j ≤ n, ∀ i ∈ Finset.Icc 1 s, ∃ z : ℤ,
      (d : ℚ) ^ (s - i) * a b i j = (z : ℚ))
    (hi : i ∈ Finset.Icc 1 s) :
    ∃ z : ℤ, coeff n d s B w a i = (z : ℚ) := by
  have hs : (d : ℚ) ^ s = (d : ℚ) ^ i * (d : ℚ) ^ (s - i) := by
    rw [← pow_add, Nat.add_comm i, Nat.sub_add_cancel (Finset.mem_Icc.mp hi).2]
  unfold coeff
  apply sum_int
  intro b hb
  rw [Finset.mul_sum]
  apply sum_int
  intro k hk
  obtain ⟨z, hz⟩ := hV b hb k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) i hi
  refine ⟨w b i * ((d : ℤ) ^ i * z), ?_⟩
  rw [hs, mul_assoc ((d : ℚ) ^ i), hz]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]

end OddZetaTwoThirds.Poles
