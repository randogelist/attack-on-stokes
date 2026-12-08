import MasterPackage.IndependentFixedHeightKernel_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.IndependentPoissonQuadraticEdges

open IndependentPoissonResidueEdges IndependentFixedHeightKernel

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
A finite symmetric Poisson Gram matrix has a quantitative two-sided
quadratic-form bound at the fixed height. Unlike a scalar loss artificially
defined from a convergence predicate, this is the actual kernel quadratic
form on signed coordinate differences.
-/

def squareMass (s : Finset ℕ) (e : ℕ → ℝ) : ℝ :=
  ∑ m ∈ s, (e m)^2

def quadraticForm (s : Finset ℕ) (K : ℕ → ℕ → ℝ)
    (e : ℕ → ℝ) : ℝ :=
  ∑ m ∈ s, ∑ n ∈ s, K m n * e m * e n

theorem squareMass_nonneg (s : Finset ℕ) (e : ℕ → ℝ) :
    0 ≤ squareMass s e :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem squareMass_dominates (s : Finset ℕ) (e : ℕ → ℝ)
    (m : ℕ) (hm : m ∈ s) :
    (e m)^2 ≤ squareMass s e :=
  Finset.single_le_sum (fun _ _ => sq_nonneg _) hm

theorem poissonKernel_symm (m n : ℕ) (y : ℝ) :
    poissonKernel m n y = poissonKernel n m y := by
  unfold poissonKernel
  rw [show ((n : ℝ)-(m : ℝ))^2 = ((m : ℝ)-(n : ℝ))^2 by ring]

theorem offKernel_symm (m n : ℕ) (y : ℝ) :
    offKernel m n y = offKernel n m y := by
  by_cases hm : m = n
  · subst n
    rfl
  · simp [offKernel, hm, Ne.symm hm, poissonKernel_symm m n y]

/-- Row and column estimates follow from the same symmetric kernel. -/
theorem FIXED_FINITE_OFF_ROW (s : Finset ℕ) (m : ℕ) :
    (∑ n ∈ s, offKernel m n fixedHeight) ≤ 1/2 :=
  (offKernel_finite_row_bound s m fixedHeight).trans fixedHeight_row_contraction

/-- Generic real symmetric-kernel estimate. The vector may have arbitrary
signs and there is no restriction on the size of the finite index set. -/
theorem SYMMETRIC_ROW_BOUND_QUADRATIC
    (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (c : ℝ)
    (hK : ∀ m n, 0 ≤ K m n)
    (hSym : ∀ m n, K m n = K n m)
    (hRow : ∀ m ∈ s, (∑ n ∈ s, K m n) ≤ c) :
    |quadraticForm s K e| ≤ c * squareMass s e := by
  classical
  have hLeft :
      (∑ m ∈ s, ∑ n ∈ s, K m n * (e m)^2) ≤
        c * squareMass s e := by
    calc
      _ = ∑ m ∈ s, (∑ n ∈ s, K m n) * (e m)^2 := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_mul]
      _ ≤ ∑ m ∈ s, c * (e m)^2 :=
        Finset.sum_le_sum (fun m hm =>
          mul_le_mul_of_nonneg_right (hRow m hm) (sq_nonneg _))
      _ = _ := by rw [squareMass, Finset.mul_sum]
  have hRight :
      (∑ m ∈ s, ∑ n ∈ s, K m n * (e n)^2) ≤
        c * squareMass s e := by
    calc
      _ = ∑ n ∈ s, ∑ m ∈ s, K m n * (e n)^2 := Finset.sum_comm
      _ = ∑ n ∈ s, ∑ m ∈ s, K n m * (e n)^2 := by
        apply Finset.sum_congr rfl
        intro n _
        apply Finset.sum_congr rfl
        intro m _
        rw [hSym m n]
      _ ≤ _ := hLeft
  have hAbs :
      |quadraticForm s K e| ≤ ∑ m ∈ s, ∑ n ∈ s, |K m n * e m * e n| := by
    unfold quadraticForm
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun m _ => Finset.abs_sum_le_sum_abs _ _))
  have hTerm (m n : ℕ) :
      2 * |K m n * e m * e n| ≤
        K m n * (e m)^2 + K m n * (e n)^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hK m n)]
    have h := sq_nonneg (|e m| - |e n|)
    have hb : 2 * |e m| * |e n| ≤ (e m)^2 + (e n)^2 := by
      nlinarith only [h, sq_abs (e m), sq_abs (e n)]
    have hc := mul_le_mul_of_nonneg_left hb (hK m n)
    nlinarith only [hc]
  have hDouble :
      2 * (∑ m ∈ s, ∑ n ∈ s, |K m n * e m * e n|) ≤
        (∑ m ∈ s, ∑ n ∈ s, K m n * (e m)^2) +
        (∑ m ∈ s, ∑ n ∈ s, K m n * (e n)^2) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun n _ => hTerm m n)
  linarith only [hLeft, hRight, hAbs, hDouble]

theorem OFF_DIAGONAL_QUADRATIC_BOUND
    (s : Finset ℕ) (e : ℕ → ℝ) :
    |quadraticForm s (fun m n => offKernel m n fixedHeight) e| ≤
      squareMass s e / 2 := by
  have h := SYMMETRIC_ROW_BOUND_QUADRATIC s
    (fun m n => offKernel m n fixedHeight) e (1/2)
    (fun m n => offKernel_nonneg m n fixedHeight)
    (fun m n => offKernel_symm m n fixedHeight)
    (fun m _ => FIXED_FINITE_OFF_ROW s m)
  linarith

def fixedPoissonEnergy (s : Finset ℕ) (e : ℕ → ℝ) : ℝ :=
  quadraticForm s (fun m n => poissonKernel m n fixedHeight) e

/-- Exact diagonal and off-diagonal decomposition. -/
theorem POISSON_ENERGY_DIAGONAL_SPLIT (s : Finset ℕ) (e : ℕ → ℝ) :
    fixedPoissonEnergy s e =
      squareMass s e + quadraticForm s (fun m n => offKernel m n fixedHeight) e := by
  classical
  unfold fixedPoissonEnergy quadraticForm squareMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hdiag :
      (∑ n ∈ s, if n = m then (e m)^2 else 0) = (e m)^2 := by
    simp [hm]
  rw [← hdiag, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n = m
  · subst n
    simp [offKernel, poissonKernel_diag m fixedHeight_pos]
    <;> ring
  · simp [offKernel, hn]

/-- Coercivity and boundedness of the actual finite Poisson Gram form. -/
theorem FIXED_POISSON_ENERGY_COERCIVE (s : Finset ℕ) (e : ℕ → ℝ) :
    squareMass s e / 2 ≤ fixedPoissonEnergy s e ∧
      fixedPoissonEnergy s e ≤ 3 * squareMass s e / 2 := by
  rw [POISSON_ENERGY_DIAGONAL_SPLIT]
  have h := abs_le.mp (OFF_DIAGONAL_QUADRATIC_BOUND s e)
  constructor <;> linarith [h.1, h.2]

theorem fixedPoissonEnergy_nonneg (s : Finset ℕ) (e : ℕ → ℝ) :
    0 ≤ fixedPoissonEnergy s e :=
  (div_nonneg (squareMass_nonneg s e) (by norm_num)).trans
    (FIXED_POISSON_ENERGY_COERCIVE s e).1

theorem SINGLE_COORDINATE_SQUARE_LE_ENERGY
    (s : Finset ℕ) (e : ℕ → ℝ) (m : ℕ) (hm : m ∈ s) :
    (e m)^2 ≤ 2 * fixedPoissonEnergy s e := by
  have h := squareMass_dominates s e m hm
  have hC := (FIXED_POISSON_ENERGY_COERCIVE s e).1
  linarith

#print axioms SYMMETRIC_ROW_BOUND_QUADRATIC
#print axioms POISSON_ENERGY_DIAGONAL_SPLIT
#print axioms FIXED_POISSON_ENERGY_COERCIVE
#print axioms SINGLE_COORDINATE_SQUARE_LE_ENERGY

end MasterPackage.IndependentPoissonQuadraticEdges
