import NOWHERE_DENSE_SPECTRAL_SET.DualMaskBudget

/-! GGH finite causal-cut pattern specialized to exact integer mask
corrections. Strictly lower triangular normalized rows have a unique
integer solution after n synchronous causal iterations. Integrality
does not by itself imply Boolean feasibility: that is an exact check
on the unique solution and on all uneliminated rows. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators

def gghCausalStep {n : ℕ} (H : Fin n → Fin n → ℤ)
    (b u : Fin n → ℤ) (i : Fin n) : ℤ :=
  b i + ∑ j, H i j * u j

def gghCausalIter {n : ℕ} (H : Fin n → Fin n → ℤ)
    (b : Fin n → ℤ) : ℕ → Fin n → ℤ
  | 0 => fun _ => 0
  | k+1 => gghCausalStep H b (gghCausalIter H b k)

def gghStrictCausal {n : ℕ} (H : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j, i ≤ j → H i j = 0

/-- At each iteration one more coordinate is permanently settled.
This proves finite termination without an abstract real inverse. -/
theorem NDS_ggh_iter_stable {n : ℕ} (H : Fin n → Fin n → ℤ)
    (b : Fin n → ℤ) (hH : gghStrictCausal H) :
    ∀ k (i : Fin n), i.val < k →
      gghCausalIter H b (k+1) i = gghCausalIter H b k i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    change b i + (∑ j, H i j * gghCausalIter H b (k+1) j) =
      b i + (∑ j, H i j * gghCausalIter H b k j)
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < i
    · have hji : j.val < i.val := hj
      rw [ih j (by omega)]
    · rw [hH i j (le_of_not_gt hj),zero_mul,zero_mul]

def gghIntegerSolution {n : ℕ} (H : Fin n → Fin n → ℤ)
    (b : Fin n → ℤ) : Fin n → ℤ :=
  gghCausalIter H b n

/-- This is the exact integer version of the finite causal inverse. -/
theorem NDS_ggh_solves {n : ℕ} (H : Fin n → Fin n → ℤ)
    (b : Fin n → ℤ) (hH : gghStrictCausal H) (i : Fin n) :
    gghIntegerSolution H b i - (∑ j, H i j * gghIntegerSolution H b j) =
      b i := by
  have he := NDS_ggh_iter_stable H b hH n i i.isLt
  change b i + (∑ j, H i j * gghIntegerSolution H b j) =
    gghIntegerSolution H b i at he
  omega

/-- Any exact solution agrees with the causal iteration on its settled
prefix. No division, limits, or invertibility over the reals needed. -/
theorem NDS_ggh_iter_agrees {n : ℕ} (H : Fin n → Fin n → ℤ)
    (b x : Fin n → ℤ) (hH : gghStrictCausal H)
    (hx : ∀ i, x i - (∑ j, H i j * x j) = b i) :
    ∀ k (i : Fin n), i.val < k → gghCausalIter H b k i = x i := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have he : x i = b i + ∑ j, H i j * x j := by
      have hh := hx i
      omega
    change b i + (∑ j, H i j * gghCausalIter H b k j) = x i
    conv_rhs => rw [he]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < i
    · have hji : j.val < i.val := hj
      rw [ih j (by omega)]
    · rw [hH i j (le_of_not_gt hj),zero_mul,zero_mul]

theorem NDS_ggh_unique {n : ℕ} (H : Fin n → Fin n → ℤ)
    (b x : Fin n → ℤ) (hH : gghStrictCausal H)
    (hx : ∀ i, x i - (∑ j, H i j * x j) = b i) :
    gghIntegerSolution H b = x := by
  funext i
  exact NDS_ggh_iter_agrees H b x hH hx n i i.isLt

/-- Unit-sign diagonal normalization covers lower triangular integer
systems with diagonal entries +1 or -1. -/
theorem NDS_ggh_signed_pivot {n : ℕ} (H : Fin n → Fin n → ℤ)
    (p b : Fin n → ℤ) (hH : gghStrictCausal H)
    (hp : ∀ i, p i = 1 ∨ p i = -1) (i : Fin n) :
    let x := gghIntegerSolution H (fun j => p j * b j)
    p i * (x i - ∑ j, H i j * x j) = b i := by
  dsimp only
  rw [NDS_ggh_solves H _ hH i]
  rcases hp i with h | h <;> simp [h]

def integerBoolean {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

/-- Full necessary and sufficient finite acceptance after exact
causal elimination. Extra contains all remaining spectral rows,
fixed holes, mass and loss inequalities; it cannot be discarded. -/
theorem NDS_ggh_boolean_completion_iff {n : ℕ} (H : Fin n → Fin n → ℤ)
    (b : Fin n → ℤ) (hH : gghStrictCausal H)
    (Extra : (Fin n → ℤ) → Prop) :
    (∃ x : Fin n → ℤ, (∀ i, x i - (∑ j, H i j * x j) = b i) ∧
        integerBoolean x ∧ Extra x) ↔
      integerBoolean (gghIntegerSolution H b) ∧ Extra (gghIntegerSolution H b) := by
  constructor
  · rintro ⟨x,hx,hbool,hex⟩
    rw [NDS_ggh_unique H b x hH hx]
    exact ⟨hbool,hex⟩
  · rintro ⟨hb,he⟩
    exact ⟨gghIntegerSolution H b,NDS_ggh_solves H b hH,hb,he⟩

#print axioms NDS_ggh_iter_stable
#print axioms NDS_ggh_solves
#print axioms NDS_ggh_iter_agrees
#print axioms NDS_ggh_unique
#print axioms NDS_ggh_signed_pivot
#print axioms NDS_ggh_boolean_completion_iff

end NowhereDenseSpectralNative
