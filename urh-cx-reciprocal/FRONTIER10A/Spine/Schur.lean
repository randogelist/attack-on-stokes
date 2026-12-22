import FRONTIER10A.Spine.Limiting

/-! C05. Rational entries embedded into the reals for the positivity test. -/
set_option autoImplicit false
namespace URHConditional.FRONTIER10A.C05
open S01Core Matrix

def pole (i : ℕ) : ℚ := 1 / (5 + (i : ℚ))
def cauchy (i j : ℕ) : ℚ := 1 / (11 + (i : ℚ) + (j : ℚ))

theorem pole_identity (i j : ℕ) :
    (pole i + pole j) * cauchy i j =
      (pole i + 2) * cauchy i j * (pole j + 2) -
      4 * cauchy i j - pole i * pole j := by
  have hi : 0 < 5 + (i : ℚ) := by positivity
  have hj : 0 < 5 + (j : ℚ) := by positivity
  have hij : 0 < 11 + (i : ℚ) + (j : ℚ) := by positivity
  unfold cauchy pole
  field_simp <;> ring

theorem two_squares (x y u v : ℚ) :
    (x-y)*(u-v)/2 - (x+y)*(u+v)/2 = -(x*v+y*u) := by ring

/-- N is the digit cutoff. L counts the retained sample coordinates. -/
def q (c : Code) (N L i : ℕ) : ℚ :=
  if i < L then
    ∑ n ∈ Finset.Icc 2 N, (c.digit N n : ℚ) / ((N : ℚ)^4 * (n : ℚ)^(6+i))
  else 0

def row (c : Code) (N L i : ℕ) : ℚ :=
  (c.bias : ℚ) * harmonic (6+i) + (c.pole : ℚ) * pole i - q c N L i

def targetEntry (c : Code) (m N L i j : ℕ) : ℚ :=
  (row c N L i + row c N L j - 1/10) * cauchy i j +
    if i = j then 1 / (2 * (m : ℚ)^2) else 0

/-- A zero pole adds just an isolated positive pivot. -/
def col (c : Code) (N L i : ℕ) : Option (Fin L) → ℚ
  | none => if c.pole = 0 then 0 else pole i
  | some k => (if i = k.val then q c N L k.val else 0) + cauchy i k.val

def weight (c : Code) (L : ℕ) : Option (Fin L) → ℚ
  | none => if c.pole = 0 then 1 else (c.pole : ℚ)
  | some _ => 1/2

theorem weight_pos (c : Code) (L : ℕ) (j : Option (Fin L)) : 0 < weight c L j := by
  cases j with
  | none =>
      by_cases h : c.pole = 0
      · norm_num [weight, h]
      · simp only [weight, if_neg h]
        exact_mod_cast Nat.pos_of_ne_zero h
  | some k => norm_num [weight]

noncomputable section

def T (c : Code) (m N L : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (targetEntry c m N L i.val j.val : ℝ)

def W (c : Code) (m N L : ℕ) : Matrix (Fin m) (Option (Fin L)) ℝ :=
  Matrix.of fun i j => (col c N L i.val j : ℝ)

def D (c : Code) (L : ℕ) : Matrix (Option (Fin L)) (Option (Fin L)) ℝ :=
  Matrix.diagonal fun j => (weight c L j : ℝ)

theorem weight_pd (c : Code) (L : ℕ) : (D c L).PosDef := by
  unfold D
  apply Matrix.PosDef.diagonal
  intro j
  exact_mod_cast weight_pos c L j

/-- Assemble R by adding the omitted low-rank term back to the target. -/
def R (c : Code) (m N L : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  T c m N L + W c m N L * D c L * (W c m N L)ᴴ

def short (c : Code) (m N L : ℕ) :
    Matrix (Option (Fin L)) (Option (Fin L)) ℝ :=
  (D c L)⁻¹ - (W c m N L)ᴴ * (R c m N L)⁻¹ * W c m N L

theorem schur {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℝ} (B : Matrix I J ℝ) {D₀ : Matrix J J ℝ}
    (hA : A.PosDef) (hD : D₀.PosDef) :
    (D₀⁻¹ - Bᴴ * A⁻¹ * B).PosSemidef ↔ (A - B * D₀ * Bᴴ).PosSemidef := by
  letI : Invertible A := hA.isUnit.invertible
  letI : Invertible D₀ := hD.isUnit.invertible
  have hinv : (D₀⁻¹).PosDef := hD.inv
  have e := (Matrix.PosDef.fromBlocks₁₁ (A := A) B (D₀⁻¹) hA).symm.trans
    (Matrix.PosDef.fromBlocks₂₂ (D := D₀⁻¹) A B hinv)
  rw [Matrix.inv_inv_of_invertible D₀] at e
  exact e

theorem main (c : Code) (m N L : ℕ) (hR : (R c m N L).PosDef) :
    (short c m N L).PosSemidef ↔ (T c m N L).PosSemidef := by
  unfold short
  rw [schur (W c m N L) hR (weight_pd c L)]
  unfold R
  rw [add_sub_cancel_right]

def extendVec {n : ℕ} (m : ℕ) (v : Fin n → ℚ) (i : Fin m) : ℝ :=
  if hi : i.val < n then (v ⟨i.val,hi⟩ : ℝ) else 0

/-- Truncation on the actual embedded leading block. -/
def Truncation (x : Registry.Row) (m N L n : ℕ) : Prop :=
  ∀ v : Fin n → ℚ,
    star (extendVec m v) ⬝ᵥ ((T x.code m N L) *ᵥ extendVec m v) ≤
      Q (limiting x) v + 3 / (5 * (m : ℝ)^2) * (∑ i, (v i : ℝ)^2)

/-- The two comparison inputs are separated from Schur elimination. -/
theorem pass_of_short (x : Registry.Row) (m N L n : ℕ) (hn : 0 < n) (hnm : n ≤ m)
    (hR : (R x.code m N L).PosDef) (hshort : (short x.code m N L).PosSemidef)
    (ht : Truncation x m N L n) (hr : Rounding x n) :
    Pass x.code n := by
  have hT := (main x.code m N L hR).mp hshort
  refine (pass_iff_strict x.code n).mpr ⟨hn, ?_⟩
  intro v hv
  have hpos := le_trans (hT.dotProduct_mulVec_nonneg (extendVec m v)) (ht v)
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have mp : 0 < (m : ℝ) := np.trans_le hle
  have hc : 3 / (5 * (m : ℝ)^2) < 17 / (22 * (n : ℝ)^2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ np.le hle 2, pow_pos np 2]
  have hv' : (0 : ℝ) < ∑ i : Fin n, (v i : ℝ)^2 := by
    exact_mod_cast squares_pos v hv
  have hform : 0 < (form x.code n v : ℝ) := by
    linarith only [hpos, mul_lt_mul_of_pos_right hc hv', rounding_margin x hn hr v]
  exact_mod_cast hform

end
end URHConditional.FRONTIER10A.C05
