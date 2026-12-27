import OldroydBConcentration.Spine.Runs

noncomputable section
namespace OldroydBConcentration
open Finset

def A (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, x n

/-- `E₃ = ∑_{1 ≤ n ≤ N} n³ xₙ²`. -/
def E3 (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 3 * x n ^ 2

/-- `C(x) = ∑_{1 ≤ a, b ≤ N} (a + b)(a² + ab + b²) x_a x_b x_{a+b}`. -/
def C (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
    ((a : ℝ) + b) * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2) * x a * x b * x (a + b)


def u (x : ℕ → ℝ) (i : ℕ) : ℝ := (i : ℝ) * Real.sqrt i * x i
def energy (x : ℕ → ℝ) (J : Finset ℕ) : ℝ := ∑ i ∈ J, (u x i)^2
def corr (x : ℕ → ℝ) (n : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ i ∈ J, u x i * u x (i+n)
def weight (p : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ i ∈ J, p n i * (u x i * u x (i+n))

def Good (x : ℕ → ℝ) (n D H : ℕ) (t : ℝ) (J : Finset ℕ) : Prop :=
  D ≤ J.card ∧ (∃ i ∈ J, H*n < i) ∧ t * energy x J < corr x n J

open scoped Classical in
def X (N : ℕ) (x : ℕ → ℝ) (D H : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, x n *
    (if t * E3 N x < corr x n (Icc 1 N) then
      ∑ J ∈ runs N n x, if Good x n D H t J then energy x J else 0
     else 0)

def Allocation (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (x : ℕ → ℝ), (∀ i, 0 ≤ x i) →
    C N x ≤ 2 * ∑ n ∈ Icc 1 N, x n * weight p x n (Icc 1 N)

def FullBound (p : ℕ → ℕ → ℝ) (α ε : ℝ) : Prop :=
  ∀ (N n : ℕ) (x : ℕ → ℝ), 0 < n → (∀ i, 0 ≤ x i) → (∀ i, N < i → x i = 0) →
    ∀ J ∈ runs N n x, weight p x n J ≤ (1-α+ε)*energy x J + α*corr x n J

def ShortBound (p : ℕ → ℕ → ℝ) (D H : ℕ) (δ : ℝ) : Prop :=
  ∀ (N n : ℕ) (x : ℕ → ℝ), 0 < n → (∀ i, 0 ≤ x i) → (∀ i, N < i → x i = 0) →
    ∀ J ∈ runs N n x, (J.card < D ∨ ∀ i ∈ J, i ≤ H*n) →
      weight p x n J ≤ (1-δ)*energy x J

theorem u_nonneg {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ℕ) : 0 ≤ u x i := by
  unfold u
  exact mul_nonneg (by positivity) (hx i)

theorem energy_eq (N : ℕ) (x : ℕ → ℝ) : energy x (Icc 1 N) = E3 N x := by
  unfold energy u E3
  apply sum_congr rfl
  intro i _
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg i)]
  ring

end OldroydBConcentration
