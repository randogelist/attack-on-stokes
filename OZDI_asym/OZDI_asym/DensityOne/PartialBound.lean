import OZDI_asym.DensityOne.QLeibniz
import OZDI_asym.DensityOne.Monomials
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative descent to a first partial derivative

One prime interpolation estimate is used at each positive integer n.
After extracting the contribution of the divisor n, the remaining terms
in the chain rule involve only earlier coefficients of the partials.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- Inverse bound for the jet matrix sampled at primes up to L. -/
def PrimeBound (t L : ℕ) (B : ℝ) : Prop :=
  ∀ a : Index → ℂ, ∀ δ : ℝ, 0 ≤ δ →
    (∀ p : Nat.Primes, p.val ≤ L → ‖∑ j ∈ grid t, a j * jetAF j p.val‖ ≤ δ) →
    ∀ j ∈ grid t, ‖a j‖ ≤ δ * B

private theorem split_prime_mul (p : Nat.Primes) {n : ℕ} (hn : 0 < n)
    (f g : ArithmeticFunction ℂ) :
    (f * primeShift p g) n = f n * g p.val +
      ∑ d ∈ n.properDivisors, f d * primeShift p g (n / d) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal fun d q => f d * primeShift p g q,
    ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
    Nat.div_self hn, primeShift_one]

private theorem multiplicity_bound (p : Nat.Primes) {m : ℕ} {B : ℝ} (hm : (m : ℝ) ≤ B) :
    ‖(m.factorization p.val : ℂ)‖ ≤ B := by
  rw [Complex.norm_natCast]
  refine (Nat.cast_le.mpr ?_).trans hm
  by_cases h : m = 0
  · simp [h]
  · exact (Nat.factorization_lt _ h).le

private theorem norm_sum_budget {α : Type*} (S : Finset α) (f : α → ℂ)
    {B M : ℝ} (hc : (S.card : ℝ) ≤ B) (hm : 0 ≤ M) (hf : ∀ i ∈ S, ‖f i‖ ≤ M) :
    ‖∑ i ∈ S, f i‖ ≤ B * M := by
  calc
    _ ≤ ∑ i ∈ S, M := (norm_sum_le _ _).trans (Finset.sum_le_sum hf)
    _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hm

private theorem prime_sample_bound {t L s N : ℕ} {B δ M : ℝ} (P : Test)
    (hvars : P.vars ⊆ grid t) (hB : 0 ≤ B) (hg : ((grid t).card : ℝ) ≤ B)
    (hs : (s : ℝ) ≤ B) (hj : ∀ j ∈ grid t, ∀ n : ℕ, ‖jetAF j n‖ ≤ B)
    (hN : L * (N + 1) ≤ s) (hval : ∀ n ≤ L * (N + 1), ‖coefficients P n‖ ≤ δ)
    (hm : 0 ≤ M)
    (ih : ∀ j ∈ grid t, ∀ n ≤ N, ‖coefficients (MvPolynomial.pderiv j P) n‖ ≤ M)
    (p : Nat.Primes) (hp : p.val ≤ L) :
    ‖∑ j ∈ grid t, coefficients (MvPolynomial.pderiv j P) (N + 1) * jetAF j p.val‖ ≤
      B * δ + B * (B * (M * (B * B))) := by
  have hpN := Nat.mul_le_mul_right (N + 1) hp
  have hpB : ((p.val * (N + 1) : ℕ) : ℝ) ≤ B :=
    (Nat.cast_le.mpr (hpN.trans hN)).trans hs
  have hc : ((N + 1).properDivisors.card : ℝ) ≤ B := by
    refine (Nat.cast_le.mpr ?_).trans hpB
    exact (Finset.card_le_card Nat.properDivisors_subset_divisors).trans
      ((Nat.card_divisors_le_self _).trans (Nat.le_mul_of_pos_left _ p.property.pos))
  have he := jet_prime_chain p t P hvars (N + 1)
  simp only [split_prime_mul p (Nat.succ_pos N), Finset.sum_add_distrib] at he
  rw [eq_sub_iff_add_eq.mpr he.symm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (multiplicity_bound p hpB) (hval _ hpN) (norm_nonneg _) hB
  · refine norm_sum_budget _ _ hg (by positivity) ?_
    intro j hj'
    refine norm_sum_budget _ _ hc (by positivity) ?_
    intro d hd
    have hdN : d ≤ N := Nat.le_of_lt_succ (Nat.mem_properDivisors.mp hd).2
    have hdB : ((p.val * ((N + 1) / d) : ℕ) : ℝ) ≤ B :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))).trans hpB
    rw [primeShift_apply, norm_mul, norm_mul]
    exact mul_le_mul (ih j hj' d hdN)
      (mul_le_mul (multiplicity_bound p hdB) (hj j hj' _) (norm_nonneg _) hB)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm

private theorem partial_step_cost {B δ M : ℝ} (hB : 2 ≤ B) (hd : 0 ≤ δ) (hm : δ ≤ M) :
    (B * δ + B * (B * (M * (B * B)))) * B ≤ M * B ^ 8 := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 ≤ B := zero_le_one.trans h1
  have hm0 := hd.trans hm
  have h14 : B ≤ B ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show (1 : ℕ) ≤ 4 by decide)
  have h13 : B ≤ B ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show (1 : ℕ) ≤ 3 by decide)
  calc
    _ ≤ (B ^ 4 * M + B * (B * (M * (B * B)))) * B :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul h14 hm hd (by positivity)) le_rfl) h0
    _ = M * B ^ 5 * 2 := by ring
    _ ≤ M * B ^ 5 * B ^ 3 :=
      mul_le_mul_of_nonneg_left (hB.trans h13) (by positivity)
    _ = _ := by ring

/-- A prefix of length L*N controls the coefficients of every first
partial through N. The constant B controls both interpolation and size. -/
theorem partial_bound {t L s : ℕ} {B : ℝ} (P : Test) (hvars : P.vars ⊆ grid t)
    (hB : 2 ≤ B) (hg : ((grid t).card : ℝ) ≤ B) (hs : (s : ℝ) ≤ B)
    (hj : ∀ j ∈ grid t, ∀ n : ℕ, ‖jetAF j n‖ ≤ B) (hprime : PrimeBound t L B)
    (δ : ℝ) (hd : 0 ≤ δ) (N : ℕ) (hN : L * N ≤ s)
    (hval : ∀ n ≤ L * N, ‖coefficients P n‖ ≤ δ) :
    ∀ j ∈ grid t, ∀ n ≤ N,
      ‖coefficients (MvPolynomial.pderiv j P) n‖ ≤ δ * B ^ (8 * N) := by
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 ≤ B := zero_le_one.trans h1
  induction N with
  | zero =>
    intro j _ n hn
    rw [Nat.eq_zero_of_le_zero hn, ArithmeticFunction.map_zero, norm_zero]
    exact mul_nonneg hd (pow_nonneg h0 _)
  | succ N ih =>
    have hle := Nat.mul_le_mul_left L (Nat.le_succ N)
    have hprev := ih (hle.trans hN) (fun n hn => hval n (hn.trans hle))
    let M := δ * B ^ (8 * N)
    have hm : δ ≤ M := le_mul_of_one_le_right hd (one_le_pow₀ h1)
    have hm0 : 0 ≤ M := hd.trans hm
    have hsample := prime_sample_bound P hvars h0 hg hs hj hN hval hm0 hprev
    have hnext := hprime (fun j => coefficients (MvPolynomial.pderiv j P) (N + 1))
      (B * δ + B * (B * (M * (B * B)))) (by positivity) hsample
    intro j hj' n hn
    rcases eq_or_lt_of_le hn with rfl | hlt
    · refine (hnext j hj').trans ((partial_step_cost hB hd hm).trans ?_)
      unfold M
      rw [mul_assoc, ← pow_add, Nat.mul_succ]
    · refine (hprev j hj' n (Nat.le_of_lt_succ hlt)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h1 (Nat.mul_le_mul_left 8 (Nat.le_succ N))) hd

end Secondgen.Admission.OZDIAsym.DensityOne

end
