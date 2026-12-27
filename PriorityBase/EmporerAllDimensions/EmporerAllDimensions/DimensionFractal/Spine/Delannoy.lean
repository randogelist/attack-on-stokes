import EmporerAllDimensions.DimensionFractal.Spine.Core
import Mathlib.Tactic.Ring

/-!
# Ternary factorization of the fixed-basis rows

The Delannoy recurrence transports a 3 by 3 tile across either boundary.
Its far corner reproduces the initial value and its two adjacent entries
are the negatives of that value. These signs cancel in the next tile.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

private theorem three_copies (x : ZMod 3) : x + x + x = 0 := by
  calc
    x + x + x = (3 : ZMod 3) * x := by ring
    _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]

private theorem two_copies (x : ZMod 3) : x + x = -x := by
  calc
    x + x = x + x + x - x := by ring
    _ = -x := by rw [three_copies, zero_sub]

/-- The recurrence with explicit coordinates on both sides of a tile boundary. -/
private theorem step_at (a b x y : ℕ) (hx : x = a + 1) (hy : y = b + 1) :
    D x y = D x b + D a y + D a b := by
  subst x
  subst y
  exact D_succ_succ a b

private structure Tile (a b : ℕ) : Prop where
  c00 : D (3*a)     (3*b)     = D a b
  c10 : D (3*a + 1) (3*b)     = D a b
  c20 : D (3*a + 2) (3*b)     = D a b
  c01 : D (3*a)     (3*b + 1) = D a b
  c02 : D (3*a)     (3*b + 2) = D a b
  c11 : D (3*a + 1) (3*b + 1) = 0
  c12 : D (3*a + 1) (3*b + 2) = -D a b
  c21 : D (3*a + 2) (3*b + 1) = -D a b
  c22 : D (3*a + 2) (3*b + 2) = D a b

private theorem build_tile (a b : ℕ) (prev : ∀ i j, i + j < a + b → Tile i j) :
    Tile a b := by
  -- Three neighbouring tiles give the coarse recurrence at the origin.
  have h00 : D (3*a) (3*b) = D a b := by
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        change D (3*(a+1)) (3*(b+1)) = D (a+1) (b+1)
        have hleft := prev (a+1) b (by omega)
        have habove := prev a (b+1) (by omega)
        have hdiag := prev a b (by omega)
        rw [step_at (3*a + 2) (3*b + 2) (3*(a+1)) (3*(b+1)) (by omega) (by omega),
          hleft.c02, habove.c20, hdiag.c22]
        exact (D_succ_succ a b).symm
  -- The outer rows of the adjacent tiles have alternating signs.
  have hedge₁ : D (3*a + 1) (3*b) = D a b ∧ D (3*a + 2) (3*b) = D a b := by
    cases b with
    | zero => simp
    | succ b =>
      change D (3*a) (3*(b+1)) = D a (b+1) at h00
      have hleft := prev a b (by omega)
      have h10 : D (3*a + 1) (3*(b+1)) = D a (b+1) := by
        rw [step_at (3*a) (3*b + 2) (3*a + 1) (3*(b+1)) rfl (by omega),
          hleft.c12, h00, hleft.c02]
        ring
      refine ⟨h10, ?_⟩
      change D (3*a + 2) (3*(b+1)) = D a (b+1)
      rw [step_at (3*a + 1) (3*b + 2) (3*a + 2) (3*(b+1)) rfl (by omega),
        hleft.c22, h10, hleft.c12]
      ring
  have hedge₂ : D (3*a) (3*b + 1) = D a b ∧ D (3*a) (3*b + 2) = D a b := by
    cases a with
    | zero => simp
    | succ a =>
      change D (3*(a+1)) (3*b) = D (a+1) b at h00
      have habove := prev a b (by omega)
      have h01 : D (3*(a+1)) (3*b + 1) = D (a+1) b := by
        rw [step_at (3*a + 2) (3*b) (3*(a+1)) (3*b + 1) (by omega) rfl,
          h00, habove.c21, habove.c20]
        ring
      refine ⟨h01, ?_⟩
      change D (3*(a+1)) (3*b + 2) = D (a+1) b
      rw [step_at (3*a + 2) (3*b + 1) (3*(a+1)) (3*b + 2) (by omega) rfl,
        h01, habove.c22, habove.c21]
      ring
  -- The remaining four values use only the current tile.
  have h11 : D (3*a + 1) (3*b + 1) = 0 := by
    rw [D_succ_succ (3*a) (3*b), hedge₁.1, hedge₂.1, h00, three_copies]
  have h12 : D (3*a + 1) (3*b + 2) = -D a b := by
    rw [step_at (3*a) (3*b + 1) (3*a + 1) (3*b + 2) rfl rfl,
      h11, hedge₂.2, hedge₂.1, zero_add, two_copies]
  have h21 : D (3*a + 2) (3*b + 1) = -D a b := by
    rw [step_at (3*a + 1) (3*b) (3*a + 2) (3*b + 1) rfl rfl,
      hedge₁.2, h11, hedge₁.1, add_zero, two_copies]
  have h22 : D (3*a + 2) (3*b + 2) = D a b := by
    rw [step_at (3*a + 1) (3*b + 1) (3*a + 2) (3*b + 2) rfl rfl,
      h21, h12, h11, add_zero, two_copies, neg_neg]
  exact ⟨h00, hedge₁.1, hedge₁.2, hedge₂.1, hedge₂.2, h11, h12, h21, h22⟩

private theorem all_tiles (a b : ℕ) : Tile a b := by
  have aux (n : ℕ) : ∀ i j, i + j < n → Tile i j := by
    induction n with
    | zero => intro i j h; omega
    | succ n ih =>
      intro i j hij
      exact build_tile i j (fun x y hxy => ih x y (by omega))
  exact aux (a + b + 1) a b (by omega)

/-- Each new ternary digit pair multiplies the coarse coefficient by the
corresponding entry in the first tile. -/
theorem D_ternary (a b : ℕ) (i j : Fin 3) :
    D (3*a + i.val) (3*b + j.val) = D a b * D i.val j.val := by
  have tile := all_tiles a b
  have hbase := all_tiles 0 0
  have d11 : D 1 1 = 0 := by simpa only [Nat.mul_zero, zero_add] using hbase.c11
  have d12 : D 1 2 = -1 := by
    simpa only [Nat.mul_zero, zero_add, D_zero_left] using hbase.c12
  have d21 : D 2 1 = -1 := by
    simpa only [Nat.mul_zero, zero_add, D_zero_left] using hbase.c21
  have d22 : D 2 2 = 1 := by
    simpa only [Nat.mul_zero, zero_add, D_zero_left] using hbase.c22
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    simp only [hi, hj, Nat.add_zero, tile.c00, tile.c10, tile.c20, tile.c01, tile.c02,
      tile.c11, tile.c12, tile.c21, tile.c22, D_zero_left, D_zero_right,
      d11, d12, d21, d22, mul_zero, mul_one, mul_neg]

end EmporerAllDimensions.DimensionFractal
