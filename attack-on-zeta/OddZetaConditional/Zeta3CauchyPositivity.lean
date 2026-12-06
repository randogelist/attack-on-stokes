import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# Finite Cauchy positivity for the cubic difference matrix

The proof uses finite sums, completion of a square, and the Schur product
theorem. It has no zeta value, integral representation, prime estimate,
irrationality hypothesis, or research axiom.

The Cauchy induction gives positivity for all sizes. The entrywise
factorization then gives positivity of
`1/(i+j+1)^3 - 1/(i+j+2)^3`, the matrix that occurs after taking adjacent
row and column differences of the zeta-three determinant.

PREPARED_SOURCE: revised after native compiler diagnostics. No successful
native work result or certification is claimed for this revision.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.Zeta3CauchyPositivity

open scoped BigOperators Matrix

/-- The finite quadratic form of a symmetric Cauchy matrix. -/
def cauchyForm {n : ℕ} (x u : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * u j / (x i + x j)

private theorem double_sum_mul {n : ℕ} (a : ℝ) (f : Fin n → ℝ) :
    (∑ i, ∑ j, a * f i * f j) = a * (∑ i, f i) ^ 2 := by
  calc
    _ = ∑ i, (a * f i) * (∑ j, f j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = (∑ i, a * f i) * (∑ j, f j) := by
      rw [Finset.sum_mul]
    _ = (a * (∑ i, f i)) * (∑ j, f j) := by
      rw [← Finset.mul_sum]
    _ = _ := by ring

/-- One scalar Schur-complement identity. -/
private theorem cauchy_entry_split (s x y u v : ℝ)
    (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    u * v / (x + y) =
      (((x - s) / (x + s)) * u) *
          (((y - s) / (y + s)) * v) / (x + y) +
        (2 * s) * (u / (s + x)) * (v / (s + y)) := by
  have hxy : x + y ≠ 0 := (add_pos hx hy).ne'
  have hxs : x + s ≠ 0 := (add_pos hx hs).ne'
  have hys : y + s ≠ 0 := (add_pos hy hs).ne'
  have hsx : s + x ≠ 0 := (add_pos hs hx).ne'
  have hsy : s + y ≠ 0 := (add_pos hs hy).ne'
  field_simp [hxy, hxs, hys, hsx, hsy] <;> ring

/-- Exact completion of the square at the first Cauchy pivot. -/
private theorem cauchyForm_succ_split {n : ℕ} (x u : Fin (n + 1) → ℝ)
    (hx : ∀ i, 0 < x i) :
    cauchyForm x u =
      (u 0 + 2 * x 0 * (∑ i : Fin n, u i.succ / (x 0 + x i.succ))) ^ 2 /
          (2 * x 0) +
        cauchyForm (fun i : Fin n => x i.succ)
          (fun i : Fin n =>
            ((x i.succ - x 0) / (x i.succ + x 0)) * u i.succ) := by
  let s : ℝ := x 0
  let y : Fin n → ℝ := fun i => x i.succ
  let t : Fin n → ℝ := fun i => u i.succ
  let a : ℝ := ∑ i, t i / (s + y i)
  let w : Fin n → ℝ := fun i => ((y i - s) / (y i + s)) * t i
  have hs : 0 < s := hx 0
  have hy : ∀ i, 0 < y i := fun i => hx i.succ
  have hcross₁ : (∑ i : Fin n, u 0 * t i / (s + y i)) = u 0 * a := by
    dsimp [a]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcross₂ : (∑ i : Fin n, t i * u 0 / (y i + s)) = u 0 * a := by
    dsimp [a]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm (y i) s]
    ring
  have hborder : cauchyForm x u =
      (u 0) ^ 2 / (2 * s) + 2 * u 0 * a + cauchyForm y t := by
    unfold cauchyForm
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    change u 0 * u 0 / (s + s) +
        (∑ i : Fin n, u 0 * t i / (s + y i)) +
        (∑ i : Fin n, (t i * u 0 / (y i + s) +
          ∑ j : Fin n, t i * t j / (y i + y j))) = _
    rw [Finset.sum_add_distrib, hcross₁, hcross₂]
    rw [show s + s = 2 * s by ring]
    ring
  have htail : cauchyForm y t = cauchyForm y w + (2 * s) * a ^ 2 := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (w i * w j / (y i + y j) +
            (2 * s) * (t i / (s + y i)) * (t j / (s + y j))) := by
        unfold cauchyForm
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact cauchy_entry_split s (y i) (y j) (t i) (t j) hs (hy i) (hy j)
      _ = cauchyForm y w +
          ∑ i : Fin n, ∑ j : Fin n,
            (2 * s) * (t i / (s + y i)) * (t j / (s + y j)) := by
        simp only [cauchyForm, Finset.sum_add_distrib]
      _ = _ := by
        rw [double_sum_mul]
  change cauchyForm x u = (u 0 + 2 * s * a) ^ 2 / (2 * s) + cauchyForm y w
  rw [hborder, htail]
  field_simp [hs.ne'] <;> ring

/-- A Cauchy quadratic form on distinct positive nodes is strictly positive.
The proof is induction by the explicit algebraic Schur complement. -/
theorem cauchyForm_pos :
    ∀ n : ℕ, ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → Function.Injective x →
      ∀ u : Fin n → ℝ, u ≠ 0 → 0 < cauchyForm x u := by
  classical
  intro n
  induction n with
  | zero =>
      intro x hx hinj u hu
      exact (hu (by funext i; exact Fin.elim0 i)).elim
  | succ n ih =>
      intro x hx hinj u hu
      let y : Fin n → ℝ := fun i => x i.succ
      let t : Fin n → ℝ := fun i => u i.succ
      let w : Fin n → ℝ := fun i =>
        ((x i.succ - x 0) / (x i.succ + x 0)) * u i.succ
      have hy : ∀ i, 0 < y i := fun i => hx i.succ
      have hyinj : Function.Injective y := by
        intro i j hij
        have he : i.succ = j.succ := hinj hij
        simpa using he
      have hd (i : Fin n) :
          (x i.succ - x 0) / (x i.succ + x 0) ≠ 0 := by
        apply div_ne_zero
        · apply sub_ne_zero.mpr
          intro he
          have hindex : i.succ = (0 : Fin (n + 1)) := hinj he
          have hval := congrArg Fin.val hindex
          simp at hval
        · exact (add_pos (hx i.succ) (hx 0)).ne'
      rw [cauchyForm_succ_split x u hx]
      by_cases ht : t = 0
      · have hu0 : u 0 ≠ 0 := by
          intro hz
          apply hu
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hz
          · exact congrFun ht j
        have ha : (∑ i : Fin n, u i.succ / (x 0 + x i.succ)) = 0 := by
          change (∑ i : Fin n, t i / (x 0 + x i.succ)) = 0
          simp [ht]
        have hw : w = 0 := by
          funext i
          change ((x i.succ - x 0) / (x i.succ + x 0)) * t i = 0
          simp [ht]
        change 0 < (u 0 + 2 * x 0 * _) ^ 2 / (2 * x 0) + cauchyForm y w
        simpa [ha, hw, cauchyForm] using
          div_pos (sq_pos_of_ne_zero hu0) (mul_pos (by norm_num) (hx 0))
      · have hw : w ≠ 0 := by
          intro hw0
          apply ht
          funext i
          have hi : ((x i.succ - x 0) / (x i.succ + x 0)) * t i = 0 :=
            congrFun hw0 i
          exact (mul_eq_zero.mp hi).resolve_left (hd i)
        have htail : 0 < cauchyForm y w := ih y hy hyinj w hw
        change 0 < (u 0 + 2 * x 0 * _) ^ 2 / (2 * x 0) + cauchyForm y w
        exact add_pos_of_nonneg_of_pos
          (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (hx 0)).le) htail

def cauchyMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => 1 / (x i + x j)

/-- Integral-free positive definiteness of the finite Cauchy matrix. -/
theorem cauchyMatrix_posDef {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (hinj : Function.Injective x) :
    (cauchyMatrix x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (cauchyMatrix x)ᴴ = cauchyMatrix x
    ext i j
    simp [cauchyMatrix, Matrix.conjTranspose_apply, add_comm]
  · intro u hu
    have he : star u ⬝ᵥ ((cauchyMatrix x) *ᵥ u) = cauchyForm x u := by
      simp only [dotProduct, Matrix.mulVec, cauchyMatrix, cauchyForm,
        star_trivial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    exact cauchyForm_pos n x hx hinj u hu

def shiftedHilbert (n : ℕ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => 1 / ((i.val : ℝ) + (j.val : ℝ) + c)

theorem shiftedHilbert_posDef (n : ℕ) (c : ℝ) (hc : 0 < c) :
    (shiftedHilbert n c).PosDef := by
  let x : Fin n → ℝ := fun i => (i.val : ℝ) + c / 2
  have hx : ∀ i, 0 < x i := by
    intro i
    dsimp [x]
    positivity
  have hinj : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    have he : (i.val : ℝ) = (j.val : ℝ) := by
      dsimp [x] at hij
      linarith
    exact_mod_cast he
  have h := cauchyMatrix_posDef x hx hinj
  have he : cauchyMatrix x = shiftedHilbert n c := by
    ext i j
    dsimp [cauchyMatrix, shiftedHilbert, x]
    congr 1
    ring
  rwa [he] at h

def reciprocalCube (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => 1 / (((i.val : ℝ) + (j.val : ℝ) + 1) ^ 3)

theorem reciprocalCube_hadamard (n : ℕ) :
    reciprocalCube n =
      (shiftedHilbert n 1 ⊙ shiftedHilbert n 1) ⊙ shiftedHilbert n 1 := by
  ext i j
  simp only [reciprocalCube, shiftedHilbert, Matrix.hadamard_apply]
  have h1 : (i.val : ℝ) + (j.val : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h1] <;> ring

/-- The unweighted reciprocal-cube moment matrix is also strictly positive.
This prevents a nonzero polynomial from annihilating all moments through
its own degree. -/
theorem reciprocalCube_posDef (n : ℕ) : (reciprocalCube n).PosDef := by
  have hH := shiftedHilbert_posDef n 1 (by norm_num : (0 : ℝ) < 1)
  rw [reciprocalCube_hadamard]
  exact (hH.hadamard hH).hadamard hH

def cubeDifference (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => 1 / (((i.val : ℝ) + (j.val : ℝ) + 1) ^ 3) -
    1 / (((i.val : ℝ) + (j.val : ℝ) + 2) ^ 3)

/-- The exact finite Hadamard factorization of the cubic difference. -/
theorem cubeDifference_hadamard (n : ℕ) :
    cubeDifference n =
      (shiftedHilbert n 1 ⊙ shiftedHilbert n 2) ⊙
        (shiftedHilbert n 1 ⊙ shiftedHilbert n 1 +
          shiftedHilbert n 1 ⊙ shiftedHilbert n 2 +
          shiftedHilbert n 2 ⊙ shiftedHilbert n 2) := by
  ext i j
  simp only [cubeDifference, shiftedHilbert, Matrix.hadamard_apply,
    Matrix.add_apply]
  have h1 : (i.val : ℝ) + (j.val : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (i.val : ℝ) + (j.val : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2] <;> ring

/-- The Schur-product part of the proof, with its finite inputs explicit. -/
theorem cubeDifference_posDef_of_hilbert (n : ℕ)
    (hH : (shiftedHilbert n 1).PosDef)
    (hJ : (shiftedHilbert n 2).PosDef) : (cubeDifference n).PosDef := by
  rw [cubeDifference_hadamard]
  exact (hH.hadamard hJ).hadamard
    (((hH.hadamard hH).add (hH.hadamard hJ)).add (hJ.hadamard hJ))

/-- All-order strict positivity; no Cauchy-positivity input remains. -/
theorem cubeDifference_posDef (n : ℕ) : (cubeDifference n).PosDef :=
  cubeDifference_posDef_of_hilbert n
    (shiftedHilbert_posDef n 1 (by norm_num))
    (shiftedHilbert_posDef n 2 (by norm_num))

theorem cubeDifference_det_pos (n : ℕ) : 0 < (cubeDifference n).det :=
  (cubeDifference_posDef n).det_pos

theorem cubeDifference_det_ne_zero (n : ℕ) : (cubeDifference n).det ≠ 0 :=
  (cubeDifference_det_pos n).ne'

end AttackOnZeta.Zeta3CauchyPositivity
