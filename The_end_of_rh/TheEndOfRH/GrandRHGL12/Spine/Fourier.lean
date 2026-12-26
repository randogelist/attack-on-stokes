import Mathlib

/-! Finite cyclic transforms and fourth-moment estimates for WX03. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate

namespace GrandRHFourier

variable {A : Type*} [Fintype A] [DecidableEq A] {M : ℕ}

/-- Columns of a finite cyclic transform, with frequencies in range M. -/
def Orthogonal (M : ℕ) (u : ℕ → A → ℂ) : Prop :=
  ∀ a c, (∑ i ∈ Finset.range M, conj (u i a) * u i c) =
    if a = c then (M : ℂ) else 0

def transform (u : ℕ → A → ℂ) (t : A → ℝ) (i : ℕ) : ℂ :=
  ∑ a, (t a : ℂ) * u i a

theorem projection (u : ℕ → A → ℂ) (t : A → ℝ) (hu : Orthogonal M u) (a : A) :
    (∑ i ∈ Finset.range M, conj (u i a) * transform u t i) =
      (t a : ℂ) * (M : ℂ) := by
  calc
    _ = ∑ c, ∑ i ∈ Finset.range M, conj (u i a) * ((t c : ℂ) * u i c) := by
      simp only [transform, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ c, (t c : ℂ) * (∑ i ∈ Finset.range M, conj (u i a) * u i c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [Finset.sum_eq_single a]
      · rw [hu a a, if_pos rfl]
      · intro c _ hca
        rw [hu a c, if_neg (Ne.symm hca), mul_zero]
      · simp

theorem parseval (u : ℕ → A → ℂ) (t : A → ℝ) (hu : Orthogonal M u) :
    (∑ i ∈ Finset.range M, ‖transform u t i‖ ^ 2) = (M : ℝ) * ∑ a, t a ^ 2 := by
  have expand (i : ℕ) : conj (transform u t i) = ∑ a, (t a : ℂ) * conj (u i a) := by
    simp only [transform, map_sum, map_mul, Complex.conj_ofReal]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  calc
    _ = ∑ i ∈ Finset.range M, conj (transform u t i) * transform u t i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Complex.ofReal_pow] using (Complex.conj_mul' (transform u t i)).symm
    _ = ∑ a, (t a : ℂ) * (∑ i ∈ Finset.range M, conj (u i a) * transform u t i) := by
      simp only [expand, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [projection u t hu]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_pow]
      ring

/-- Autocorrelation of a real row transform. This includes b = 0. -/
theorem shifted_sum (u : ℕ → A → ℂ) (t : A → ℝ) (hu : Orthogonal M u)
    (shift : ∀ b i a, u ((b + i) % M) a = u b a * u i a) (b : ℕ) :
    (∑ i ∈ Finset.range M, transform u t ((b + i) % M) * conj (transform u t i)) =
      (M : ℂ) * transform u (fun a => t a ^ 2) b := by
  have proj (a : A) :
      (∑ i ∈ Finset.range M, u i a * conj (transform u t i)) =
        (t a : ℂ) * (M : ℂ) := by
    simpa [map_sum] using
      congrArg (fun z : ℂ => conj z) (projection u t hu a)
  calc
    _ = ∑ i ∈ Finset.range M, ∑ a,
          ((t a : ℂ) * u b a) * (u i a * conj (transform u t i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [transform, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [shift]
      ring
    _ = ∑ a, ((t a : ℂ) * u b a) *
          (∑ i ∈ Finset.range M, u i a * conj (transform u t i)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      conv_rhs => rw [transform, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [proj, Complex.ofReal_pow]
      ring

/-- Distinct unit roots already give all the orthogonality needed. -/
theorem roots_orthogonal (r : A → ℂ) (hinj : Function.Injective r)
    (hunit : ∀ a, conj (r a) * r a = 1) (hpow : ∀ a, r a ^ M = 1) :
    Orthogonal M (fun i a => r a ^ i) := by
  intro a c
  simp only [map_pow, ← mul_pow]
  by_cases h : a = c
  · subst c
    simp [hunit]
  rw [if_neg h]
  have hn : conj (r a) * r c ≠ 1 := by
    intro he
    have hz : conj (r a) ≠ 0 := by
      intro hz
      have hh := hunit a
      rw [hz, zero_mul] at hh
      exact zero_ne_one hh
    exact h (hinj (mul_left_cancel₀ hz ((hunit a).trans he.symm)))
  have eq := geom_sum_mul (conj (r a) * r c) M
  rw [mul_pow, ← map_pow, hpow, hpow, map_one, one_mul, sub_self] at eq
  exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hn)

theorem roots_shift (r : A → ℂ) (hpow : ∀ a, r a ^ M = 1) (b i : ℕ) (a : A) :
    r a ^ ((b + i) % M) = r a ^ b * r a ^ i := by
  calc
    _ = r a ^ ((b + i) % M + M * ((b + i) / M)) := by
      rw [pow_add, pow_mul, hpow, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div, pow_add]

/-- A positive row, centered at its mean, contracts the fourth moment.
No division by the support size and no lower bound on the mean are used. -/
theorem centered_fourth (B : A → ℝ) (m : ℝ) (hB : ∀ a, 0 ≤ B a)
    (hm : 0 ≤ m) (hzero : ∑ a, (B a - m) = 0) :
    (∑ a, (m - B a) ^ 4) ≤ ∑ a, B a ^ 4 := by
  have single (a : A) : (m - B a) ^ 4 ≤ B a ^ 4 - 4 * m ^ 3 * (B a - m) := by
    have eq : B a ^ 4 - 4 * m ^ 3 * (B a - m) =
        (m - B a) ^ 4 + 4 * m * B a * (B a - m) ^ 2 +
          2 * m ^ 2 * (B a - m) ^ 2 + m ^ 4 := by ring
    rw [eq]
    have ha := hB a
    have h₁ : 0 ≤ 4 * m * B a * (B a - m) ^ 2 := by positivity
    have h₂ : 0 ≤ 2 * m ^ 2 * (B a - m) ^ 2 := by positivity
    linarith only [h₁, h₂, pow_nonneg hm 4]
  calc
    _ ≤ ∑ a, (B a ^ 4 - 4 * m ^ 3 * (B a - m)) :=
      Finset.sum_le_sum fun a _ => single a
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]

theorem weighted_fourth_holder {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i) ^ 4 ≤
      (∑ i ∈ s, w i) ^ 3 * ∑ i ∈ s, w i * f i ^ 4 := by
  have cs (g : ι → ℝ) :
      (∑ i ∈ s, w i * g i) ^ 2 ≤
        (∑ i ∈ s, w i) * ∑ i ∈ s, w i * g i ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun i => w i * g i) (g := fun i => w i * g i ^ 2)
      hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
    intro i _
    exact le_of_eq (by rw [mul_pow, pow_two (w i), mul_assoc])
  have sqsq (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := (pow_mul x 2 2).symm
  have h := cs (fun i => f i ^ 2)
  simp only [sqsq] at h
  calc
    _ = ((∑ i ∈ s, w i * f i) ^ 2) ^ 2 := (sqsq _).symm
    _ ≤ ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (cs f) 2
    _ = (∑ i ∈ s, w i) ^ 2 * (∑ i ∈ s, w i * f i ^ 2) ^ 2 :=
      mul_pow _ _ 2
    _ ≤ (∑ i ∈ s, w i) ^ 2 *
        ((∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i ^ 4) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, ← pow_succ]

end GrandRHFourier
end
