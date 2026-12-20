import CXFourthConverse.Analytic.Spine.BoxSeries
import CXFourthConverse.Analytic.Spine.TrivialTail
import CXFourthConverse.Analytic.Spine.XiProduct

/-!
The second difference corresponds to the unit tent on [n,n+2].
The pole contributes 1, and both affine residual terms disappear.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open Filter RHRed RHRed.Box

def trivialValue (n : ℕ) : ℝ := ∑' j : ℕ, trivialTerm n j

def second (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n+2) - 2*f (n+1) + f n

/-- Only the integer unit tents, starting at n=1, are required. -/
def TentFormula : Prop :=
  ∀ n : ℕ, 1 ≤ n → ArithmeticFunction.vonMangoldt (n+1) =
    1 - second zeroValue n - second trivialValue n

def residual (n : ℕ) : ℝ :=
  primeSum n - (n:ℝ)^2/2 + zeroValue n + trivialValue n

private theorem next_prime_sum (n : ℕ) :
    primeSum (n+1) = primeSum n + Chebyshev.psi n := by
  rw [primeSum_eq_prefix, primeSum_eq_prefix, Finset.sum_range_succ]

theorem second_prime_sum (n : ℕ) :
    second primeSum n = ArithmeticFunction.vonMangoldt (n+1) := by
  have hp : Chebyshev.psi (↑(n+1 : ℕ) : ℝ) =
      Chebyshev.psi n + ArithmeticFunction.vonMangoldt (n+1) := by
    rw [psi_nat, psi_nat, Finset.sum_range_succ]
  unfold second
  rw [next_prime_sum (n+1), next_prime_sum n, hp]
  ring

theorem tent_iff_second : TentFormula ↔ ∀ n : ℕ, 1 ≤ n → second residual n = 0 := by
  have he (n : ℕ) : second residual n =
      ArithmeticFunction.vonMangoldt (n+1) - 1 + second zeroValue n + second trivialValue n := by
    rw [← second_prime_sum]
    simp only [second, residual, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  constructor
  · intro h n hn
    linarith only [he n, h n hn]
  · intro h n hn
    linarith only [he n, h n hn]

private theorem affine_on_positive (f : ℕ → ℝ) (h : ∀ n : ℕ, 1 ≤ n → second f n = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    f n = (f 2 - f 1) * (n:ℝ) + (2*f 1 - f 2) := by
  have hs (j : ℕ) (hj : 1 ≤ j) : f (j+1) - f j = f 2 - f 1 := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hd := h k hk
      unfold second at hd
      linarith only [hd, ih]
  induction n, hn using Nat.le_induction with
  | base => rw [Nat.cast_one]; ring
  | succ k hk ih =>
    rw [Nat.cast_succ]
    linarith only [ih, hs k hk]

theorem tent_iff_affine : TentFormula ↔ ∃ c b : ℝ, ∀ n : ℕ, 1 ≤ n →
    primeSum n = (n:ℝ)^2/2 - c*n - zeroValue n + b - trivialValue n := by
  constructor
  · intro h
    refine ⟨residual 1 - residual 2, 2*residual 1 - residual 2, fun n hn => ?_⟩
    have ha := affine_on_positive residual (tent_iff_second.mp h) n hn
    change primeSum n - (n:ℝ)^2/2 + zeroValue n + trivialValue n = _ at ha
    linarith only [ha]
  · rintro ⟨c,b,h⟩
    apply tent_iff_second.mpr
    intro n hn
    unfold second residual
    rw [h _ (by omega : 1 ≤ n+2), h _ (by omega : 1 ≤ n+1), h n hn]
    push_cast
    ring

theorem zero_value_bound (hrh : _root_.RiemannHypothesis) (n : ℕ) (hn : 1 ≤ n) :
    |zeroValue n| ≤ (n:ℝ)*Real.sqrt n/20 := by
  apply le_of_tendsto (box_tendsto n hn).abs
  exact Eventually.of_forall fun k =>
    primitive_sum_le hrh (xi_mass_of_rh hrh) hn
      (show (2:ℝ) ≤ (k:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) k])

private theorem intercept_bound (hrh : _root_.RiemannHypothesis)
    {c b : ℝ} (h : ∀ n : ℕ, 1 ≤ n →
      primeSum n = (n:ℝ)^2/2 - c*n - zeroValue n + b - trivialValue n) :
    -1 ≤ b ∧ b ≤ 4 := by
  have hp1 : primeSum 1 = 0 := by
    simp [primeSum_eq_prefix, Chebyshev.psi_zero]
  have hp2 : primeSum 2 = 0 := by
    rw [show (2:ℕ) = 1+1 by rfl, next_prime_sum, hp1, Nat.cast_one, Chebyshev.psi_one, add_zero]
  have h1 := h 1 le_rfl
  have h2 := h 2 (by decide)
  rw [hp1, Nat.cast_one] at h1
  rw [hp2, Nat.cast_ofNat] at h2
  have z1 := zero_value_bound hrh 1 le_rfl
  have z2 := zero_value_bound hrh 2 (by decide)
  rw [Nat.cast_one, Real.sqrt_one] at z1
  rw [Nat.cast_ofNat] at z2
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have t1 : 0 ≤ trivialValue 1 ∧ trivialValue 1 ≤ 1 := trivial_bounds 1 le_rfl
  have t2 : 0 ≤ trivialValue 2 ∧ trivialValue 2 ≤ 1 := trivial_bounds 2 (by decide)
  constructor <;> linarith only [h1,h2,(abs_le.mp z1).1,(abs_le.mp z1).2,
    (abs_le.mp z2).1,(abs_le.mp z2).2,hs,t1.1,t1.2,t2.1,t2.2]

/-- Recover exactly the earlier finite-height input using the two initial values.
    Neither the linear coefficient nor the residue at minus one is prescribed. -/
theorem truncated_of_tent (ht : TentFormula) (hrh : _root_.RiemannHypothesis) :
    TruncatedPrimitive := by
  obtain ⟨c, b, h⟩ := tent_iff_affine.mp ht
  obtain ⟨hb, hb'⟩ := intercept_bound hrh h
  refine ⟨c, fun n hn ε hε => ?_⟩
  have ht' : 0 ≤ trivialValue n ∧ trivialValue n ≤ 1 := trivial_bounds n hn
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp (box_tendsto n hn)) ε hε).exists
  rw [Real.dist_eq] at hk
  refine ⟨(k:ℝ)+2, by linarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
  change |primeSum n - ((n:ℝ)^2/2 - c*n) + boxValue n k| ≤ 4+ε
  apply abs_le.mpr
  constructor <;> linarith only [h n hn, hb, hb', ht'.1, ht'.2,
    (abs_lt.mp hk).1, (abs_lt.mp hk).2]

theorem envelope_of_tent (ht : TentFormula) (hrh : _root_.RiemannHypothesis) :
    CenteredPsiEnvelope :=
  envelope_of_formula (truncated_of_tent ht hrh) (xi_mass_of_rh hrh) hrh

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
