import OZDI_asym.DensityOne.Tests
import OZDI_asym.DensityOne.Tail
import OZDI_asym.DensityOne.Elimination
import OZDI_asym.DensityOne.Counting
import Mathlib.Tactic.Ring

/-!
# From quantitative coefficient estimates to a bound on moving tests

The conditions below are required for every admissible array of integer rows,
before asking whether any evaluation is small. They isolate the quantitative
parts of §§2–4 still to be supplied by a native proof.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- Each column is a polynomial in the same jets. The paper uses monomials. -/
structure CoefficientFrame where
  cols : Finset ℕ
  basis : ℕ → Test
  K : ℕ
  separation : ℝ
  detect : ∀ w : ℕ → ℂ, (∃ j ∈ cols, ‖w j‖ = 1) →
    ∃ n < K, separation ≤ ‖∑ j ∈ cols, w j * coefficients (basis j) (n + 1)‖

/-- Shift i is the offset i in a window starting immediately after u. -/
def site (u i : ℕ) := u + i + 1

/-- The factor (n+1)^(2B) from equation (8), using zero-based frequencies. -/
def scale (B n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (2 * B)

theorem scale_nonneg (B n : ℕ) : 0 ≤ scale B n := by
  unfold scale
  positivity

def atomRow (u B n : ℕ) (a : ℕ → ℕ → ℂ) (i l j : ℕ) : ℂ :=
  (scale B n : ℂ) * (point l : ℂ) ^ (site u i) * a i j

def firstTerms (P : Test) (r n : ℕ) : ℂ :=
  ∑ l ∈ Finset.range (n + 1), coefficients P (l + 1) * (point l : ℂ) ^ r

/-- Witness-independent matrix estimates. The same row w is recovered at
every frequency by possibly different weights z n. No small value premise. -/
structure BlockEstimates (b : Box) (u : ℕ) (A : Finset ℕ) (P : ℕ → IntTest) where
  frame : CoefficientFrame
  B : ℕ
  a : ℕ → ℕ → ℂ
  w : ℕ → ℂ
  z : ℕ → ℕ → ℂ
  weightCap : ℝ
  evalCap : ℝ
  tailCap : ℝ
  repr_coeff : ∀ i ∈ A, ∀ l : ℕ,
    coefficients (liftTest (P i)) (l + 1) =
      ∑ j ∈ frame.cols, a i j * coefficients (frame.basis j) (l + 1)
  unit_entry : ∃ j ∈ frame.cols, ‖w j‖ = 1
  extract : ∀ n < frame.K, ∀ l ∈ Finset.range (n + 1), ∀ j ∈ frame.cols,
    (∑ i ∈ A, z n i * atomRow u B n a i l j) = if l = n then w j else 0
  weight_bound : ∀ n < frame.K, (∑ i ∈ A, ‖z n i‖) ≤ weightCap
  margin_bound : ∀ n < frame.K, ∀ i ∈ A,
    scale B n * margin b (site u i) (P i) ≤ evalCap
  mass_bound : ∀ n < frame.K, ∀ i ∈ A,
    scale B n * ((∑' l : ℕ, ‖coefficients (liftTest (P i)) (l + 1)‖) *
      point (n + 1) ^ (site u i)) ≤ tailCap
  eval_nonneg : 0 ≤ evalCap
  tail_nonneg : 0 ≤ tailCap
  gap : weightCap * (evalCap + tailCap) < frame.separation

namespace BlockEstimates

variable {b : Box} {u : ℕ} {A : Finset ℕ} {P : ℕ → IntTest}
  (h : BlockEstimates b u A P)

theorem expand_prefix (n i : ℕ) (hi : i ∈ A) :
    (scale h.B n : ℂ) * firstTerms (liftTest (P i)) (site u i) n =
      ∑ l ∈ Finset.range (n + 1), ∑ j ∈ h.frame.cols,
        atomRow u h.B n h.a i l j * coefficients (h.frame.basis j) (l + 1) := by
  unfold firstTerms
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [h.repr_coeff i hi l, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold atomRow
  ring

/-- Turn the normalized matrix data into the finite isolation estimate.
The first-omitted-point bound is proved from moment_hasSum in Tail. -/
def isolate (n : ℕ) (hn : n < h.frame.K)
    (small : ∀ i ∈ A, ‖value (liftTest (P i)) (site u i)‖ ≤ margin b (site u i) (P i)) :
    Isolation ℕ n where
  rows := A
  components := h.frame.cols
  v l j := coefficients (h.frame.basis j) (l + 1)
  row := atomRow u h.B n h.a
  z := h.z n
  w := h.w
  evaluation i := (scale h.B n : ℂ) * value (liftTest (P i)) (site u i)
  remainder i := (scale h.B n : ℂ) *
    (value (liftTest (P i)) (site u i) - firstTerms (liftTest (P i)) (site u i) n)
  weightCap := h.weightCap
  evalCap := h.evalCap
  tailCap := h.tailCap
  expand := by
    intro i hi
    rw [← h.expand_prefix n i hi, mul_sub]
    ring
  extract := h.extract n hn
  weight_bound := h.weight_bound n hn
  eval_bound := by
    intro i hi
    rw [norm_mul, Complex.norm_of_nonneg (scale_nonneg h.B n)]
    exact (mul_le_mul_of_nonneg_left (small i hi) (scale_nonneg h.B n)).trans
      (h.margin_bound n hn i hi)
  tail_bound := by
    intro i hi
    rw [norm_mul, Complex.norm_of_nonneg (scale_nonneg h.B n)]
    exact (mul_le_mul_of_nonneg_left
      (Secondgen.Admission.OZDIAsym.DensityOne.tail_bound (liftTest (P i)) (site u i) n)
      (scale_nonneg h.B n)).trans (h.mass_bound n hn i hi)
  eval_nonneg := h.eval_nonneg
  tail_nonneg := h.tail_nonneg

include h in
theorem exclude
    (small : ∀ i ∈ A, ‖value (liftTest (P i)) (site u i)‖ ≤ margin b (site u i) (P i)) :
    False := by
  obtain ⟨n, hn, hd⟩ := h.frame.detect h.w h.unit_entry
  exact (h.isolate n hn small).impossible (lt_of_lt_of_le h.gap hd)

end BlockEstimates

/-- Supply estimates for all arrays, including arrays having no failures. -/
def HasBlocks (b : Box) (u N cost : ℕ) : Prop :=
  ∃ L : BlockLayout u N cost, ∀ i ∈ L.labels, ∀ A : Finset ℕ, A ⊆ L.block i →
    A.card = L.cap i + 1 → ∀ P : ℕ → IntTest,
      (∀ j ∈ A, Admissible b (site u j) (P j)) → Nonempty (BlockEstimates b u A P)

/-- Each failure may select its own polynomial, including inside the same block. -/
theorem HasBlocks.count {b : Box} {u N cost : ℕ} (h : HasBlocks b u N cost) :
    windowCount (Fails b) u N ≤ cost := by
  classical
  obtain ⟨L, supply⟩ := h
  apply L.bound
  intro i hi A hA hc hf
  have witnesses : ∀ j : ℕ, ∃ P : IntTest, j ∈ A →
      Admissible b (site u j) P ∧ ‖value (liftTest P) (site u j)‖ ≤ margin b (site u j) P := by
    intro j
    by_cases hj : j ∈ A
    · obtain ⟨P, hp⟩ := hf j hj
      exact ⟨P, fun _ => hp⟩
    · exact ⟨0, fun he => False.elim (hj he)⟩
  let P (j : ℕ) := Classical.choose (witnesses j)
  have hw (j : ℕ) (hj : j ∈ A) :
      Admissible b (site u j) (P j) ∧
        ‖value (liftTest (P j)) (site u j)‖ ≤ margin b (site u j) (P j) :=
    Classical.choose_spec (witnesses j) hj
  obtain ⟨est⟩ := supply i hi A hA hc P (fun j hj => (hw j hj).1)
  exact est.exclude (fun j hj => (hw j hj).2)

end Secondgen.Admission.OZDIAsym.DensityOne

end
