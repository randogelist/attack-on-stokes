import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.main
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational cell energies and ordered distinct pairs

The cell weights are the exact ones in (111). For the diagonal bound only
the sum of squares at each endpoint is needed, including the endpoint L.
-/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

def window (N L : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ m ∈ Finset.Ico N L,
    (f m ^ 2 + f m * f (m+1) + f (m+1) ^ 2) / (3 * (m : ℚ) * ((m : ℚ) + 1))

theorem window_nonneg (N L : ℕ) (f : ℕ → ℚ) : 0 ≤ window N L f := by
  unfold window
  refine Finset.sum_nonneg fun m _ => div_nonneg ?_ (by positivity)
  nlinarith only [sq_nonneg (f m + f (m+1)), sq_nonneg (f m), sq_nonneg (f (m+1))]

/-- Symmetric bilinear form of the two affine interpolants. -/
def windowPair (N L : ℕ) (f g : ℕ → ℚ) : ℚ :=
  ∑ m ∈ Finset.Ico N L,
    (f m * g m + (f m * g (m+1) + f (m+1) * g m) / 2 + f (m+1) * g (m+1)) /
      (3 * (m : ℚ) * ((m : ℚ) + 1))

theorem windowPair_self (N L : ℕ) (f : ℕ → ℚ) :
    windowPair N L f f = window N L f := by
  unfold windowPair window
  exact Finset.sum_congr rfl fun m _ => by ring

theorem windowPair_comm (N L : ℕ) (f g : ℕ → ℚ) :
    windowPair N L f g = windowPair N L g f := by
  unfold windowPair
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem windowPair_sum_left {ι : Type*} (s : Finset ι) (v : ι → ℕ → ℚ)
    (N L : ℕ) (g : ℕ → ℚ) :
    windowPair N L (fun m => ∑ i ∈ s, v i m) g = ∑ i ∈ s, windowPair N L (v i) g := by
  unfold windowPair
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib]

/-- The cross term is signed. Both orientations of each distinct pair occur. -/
theorem window_cross {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℕ → ℚ)
    (N L : ℕ) :
    window N L (fun m => ∑ i ∈ s, v i m) - (∑ i ∈ s, window N L (v i)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, windowPair N L (v i) (v j) := by
  rw [← windowPair_self N L (fun m => ∑ i ∈ s, v i m),
    windowPair_sum_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [windowPair_comm, windowPair_sum_left,
    ← Finset.sum_erase_add s (fun j => windowPair N L (v j) (v i)) hi,
    windowPair_self, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun j _ => windowPair_comm N L (v j) (v i)

private theorem numerator_le {ι : Type*} (s : Finset ι) (x y : ι → ℚ) (B : ℚ)
    (hx : (∑ i ∈ s, x i ^ 2) ≤ B) (hy : (∑ i ∈ s, y i ^ 2) ≤ B) :
    (∑ i ∈ s, (x i ^ 2 + x i * y i + y i ^ 2)) ≤ 3 * B := by
  calc
    _ ≤ ∑ i ∈ s, ((3/2 : ℚ) * x i ^ 2 + (3/2 : ℚ) * y i ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (x i - y i)]
    _ ≤ 3 * B := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [hx, hy]

/-- Keep the terminal reciprocal in the telescoping bound. -/
theorem window_diagonal_le {ι : Type*} (s : Finset ι) (v : ι → ℕ → ℚ)
    {N L : ℕ} (hN : 0 < N) (hL : N ≤ L)
    (h : ∀ m : ℕ, N ≤ m → m ≤ L → (∑ i ∈ s, v i m ^ 2) ≤ (N : ℚ) / 4) :
    (∑ i ∈ s, window N L (v i)) ≤ 1 / 4 - (N : ℚ) / (4 * (L : ℚ)) := by
  let F : ℕ → ℚ := fun m => -(N : ℚ) / (4 * (m : ℚ))
  have hF : F N = -(1 / 4 : ℚ) := by
    have hn : 0 < (N : ℚ) := Nat.cast_pos.mpr hN
    dsimp [F]
    field_simp [hn.ne'] <;> ring
  unfold window
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ m ∈ Finset.Ico N L, (F (m+1) - F m) := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hm
      have hm' : 0 < (m : ℚ) := Nat.cast_pos.mpr (hN.trans_le hl)
      have hs : 0 < (m : ℚ) + 1 := add_pos hm' zero_lt_one
      have hb := numerator_le s (fun i => v i m) (fun i => v i (m+1)) ((N : ℚ) / 4)
        (h m hl hu.le) (h (m+1) (hl.trans (Nat.le_succ m)) hu)
      rw [← Finset.sum_div]
      calc
        _ ≤ 3 * ((N : ℚ) / 4) / (3 * (m : ℚ) * ((m : ℚ) + 1)) :=
          div_le_div_of_nonneg_right hb (by positivity)
        _ = F (m+1) - F m := by
          dsimp [F]
          rw [Nat.cast_add, Nat.cast_one]
          field_simp [hm'.ne', hs.ne'] <;> ring
    _ = F L - F N := Finset.sum_Ico_sub F hL
    _ = 1 / 4 - (N : ℚ) / (4 * (L : ℚ)) := by
      rw [hF]
      dsimp [F]
      ring

theorem window_diagonal {ι : Type*} (s : Finset ι) (v : ι → ℕ → ℚ)
    {N L : ℕ} (hN : 0 < N) (hL : N ≤ L)
    (h : ∀ m : ℕ, N ≤ m → m ≤ L → (∑ i ∈ s, v i m ^ 2) ≤ (N : ℚ) / 4) :
    (∑ i ∈ s, window N L (v i)) < 1 / 4 := by
  have hn : 0 < (N : ℚ) := Nat.cast_pos.mpr hN
  have hl : 0 < (L : ℚ) := Nat.cast_pos.mpr (hN.trans_le hL)
  exact (window_diagonal_le s v hN hL h).trans_lt
    (sub_lt_self _ (div_pos hn (mul_pos (by norm_num) hl)))

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal
