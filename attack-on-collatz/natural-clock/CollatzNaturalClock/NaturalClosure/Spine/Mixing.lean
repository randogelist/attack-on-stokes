import CollatzNaturalClock.main

namespace CollatzNaturalClock.BX106c

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-- One unnormalized real component of a finite Fourier transform. -/
def component (R : Finset ℕ) (u : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ x ∈ R, μ x * u a x

def energy (R : Finset ℕ) (c s : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) (a : ℕ) : ℝ :=
  component R c μ a ^ 2 + component R s μ a ^ 2

/-- At modulus Q, R indexes both the residues and the frequencies.
    The two components are the real and imaginary parts of the character. -/
def Orthogonal (R : Finset ℕ) (c s : ℕ → ℕ → ℝ) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, (∑ a ∈ R, (c a x * c a y + s a x * s a y)) =
    if x = y then (R.card : ℝ) else 0

private theorem component_mul (R T : Finset ℕ) (u v : ℕ → ℕ → ℝ)
    (μ τ : ℕ → ℝ) (a : ℕ) :
    component R u μ a * component T v τ a =
      ∑ x ∈ R, ∑ y ∈ T, μ x * τ y * (u a x * v a y) := by
  unfold component
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun y _ => by ring)

private theorem component_sub (R : Finset ℕ) (u : ℕ → ℕ → ℝ)
    (μ ν : ℕ → ℝ) (a : ℕ) :
    component R u (fun x => μ x - ν x) a = component R u μ a - component R u ν a := by
  simp only [component, sub_mul, Finset.sum_sub_distrib]

private theorem energy_expand (R : Finset ℕ) (c s : ℕ → ℕ → ℝ)
    (μ : ℕ → ℝ) (a : ℕ) :
    energy R c s μ a =
      ∑ x ∈ R, ∑ y ∈ R, μ x * μ y * (c a x * c a y + s a x * s a y) := by
  rw [energy, pow_two, pow_two, component_mul, component_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun y _ => (mul_add _ _ _).symm)

/-- Parseval in counting measure, derived from finite orthogonality. -/
theorem parseval {R : Finset ℕ} {c s : ℕ → ℕ → ℝ}
    (ho : Orthogonal R c s) (μ : ℕ → ℝ) :
    (∑ a ∈ R, energy R c s μ a) = (R.card : ℝ) * ∑ x ∈ R, μ x ^ 2 := by
  calc
    _ = ∑ a ∈ R, ∑ x ∈ R, ∑ y ∈ R,
        μ x * μ y * (c a x * c a y + s a x * s a y) :=
      Finset.sum_congr rfl (fun a _ => energy_expand R c s μ a)
    _ = ∑ x ∈ R, (R.card : ℝ) * μ x ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro x hx
      rw [Finset.sum_comm]
      calc
        _ = ∑ y ∈ R, μ x * μ y * (if x = y then (R.card : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          rw [← Finset.mul_sum, ho x hx y hy]
        _ = _ := by
          rw [Finset.sum_eq_single_of_mem x hx]
          · rw [if_pos rfl]
            ring
          · intro y _ hne
            rw [if_neg (Ne.symm hne), mul_zero]
    _ = _ := by rw [Finset.mul_sum]

/-- Cauchy's inequality with counting measure on the residue classes. -/
theorem count_cauchy (R : Finset ℕ) (μ : ℕ → ℝ) :
    (∑ x ∈ R, |μ x|) ^ 2 ≤ (R.card : ℝ) * ∑ x ∈ R, μ x ^ 2 := by
  calc
    _ = ∑ x ∈ R, ∑ y ∈ R, |μ x| * |μ y| := by
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun x _ => by rw [Finset.mul_sum])
    _ ≤ ∑ x ∈ R, ∑ y ∈ R, ((1/2 : ℝ) * μ x ^ 2 + (1/2 : ℝ) * μ y ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro x _
      refine Finset.sum_le_sum ?_
      intro y _
      have h := sq_nonneg (|μ x| - |μ y|)
      rw [sub_sq, sq_abs, sq_abs] at h
      linarith only [h]
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- One retained pair of counts (b,h) in NC8. T indexes suffix words
    or their offsets. The push identity expresses independent composition.
    For the ternary application active a means v₃(a)<c. The projection
    has the same inactive modes as the full measure and zero active modes. -/
structure Slice where
  R : Finset ℕ
  T : Finset ℕ
  c : ℕ → ℕ → ℝ
  s : ℕ → ℕ → ℝ
  u : ℕ → ℕ → ℝ
  v : ℕ → ℕ → ℝ
  α : ℕ → ℝ
  τ : ℕ → ℝ
  ν : ℕ → ℝ
  projected : ℕ → ℝ
  join : ℕ → ℕ → ℕ
  active : ℕ → Prop
  orth : Orthogonal R c s
  push : ∀ F : ℕ → ℝ, (∑ z ∈ R, ν z * F z) =
    ∑ x ∈ R, ∑ y ∈ T, α x * τ y * F (join x y)
  cos_add : ∀ a ∈ R, active a → ∀ x ∈ R, ∀ y ∈ T,
    c a (join x y) = c a x * u a y - s a x * v a y
  sin_add : ∀ a ∈ R, active a → ∀ x ∈ R, ∀ y ∈ T,
    s a (join x y) = c a x * v a y + s a x * u a y
  kept : ∀ a ∈ R, active a →
    component R c projected a = 0 ∧ component R s projected a = 0
  removed : ∀ a ∈ R, ¬ active a →
    component R c projected a = component R c ν a ∧
    component R s projected a = component R s ν a

namespace Slice

def defect (p : Slice) (x : ℕ) : ℝ := p.ν x - p.projected x

def variation (p : Slice) : ℝ := ∑ x ∈ p.R, |p.defect x|

/-- Only prefix mass and concentration, and primitive suffix coefficients,
    enter the bound. There is no assumed cancellation on the full word. -/
structure Bounds (p : Slice) (Y ε : ℝ) : Prop where
  nonneg : ∀ x ∈ p.R, 0 ≤ p.α x
  submass : (∑ x ∈ p.R, p.α x) ≤ 1
  cap : ∀ x ∈ p.R, (p.R.card : ℝ) * p.α x ≤ 2*Y
  primitive : ∀ a ∈ p.R, p.active a → energy p.T p.u p.v p.τ a ≤ ε^2

private theorem product_cos (p : Slice) {a : ℕ} (ha : a ∈ p.R) (hk : p.active a) :
    component p.R p.c p.ν a =
      component p.R p.c p.α a * component p.T p.u p.τ a -
      component p.R p.s p.α a * component p.T p.v p.τ a := by
  rw [component_mul, component_mul, ← Finset.sum_sub_distrib,
    component, p.push (p.c a)]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro y hy
  rw [p.cos_add a ha hk x hx y hy, mul_sub]

private theorem product_sin (p : Slice) {a : ℕ} (ha : a ∈ p.R) (hk : p.active a) :
    component p.R p.s p.ν a =
      component p.R p.c p.α a * component p.T p.v p.τ a +
      component p.R p.s p.α a * component p.T p.u p.τ a := by
  rw [component_mul, component_mul, ← Finset.sum_add_distrib,
    component, p.push (p.s a)]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro y hy
  rw [p.sin_add a ha hk x hx y hy, mul_add]

theorem active_energy (p : Slice) {a : ℕ} (ha : a ∈ p.R) (hk : p.active a) :
    energy p.R p.c p.s p.defect a =
      energy p.R p.c p.s p.α a * energy p.T p.u p.v p.τ a := by
  obtain ⟨hc, hs⟩ := p.kept a ha hk
  change energy p.R p.c p.s (fun x => p.ν x - p.projected x) a = _
  unfold energy
  rw [component_sub, component_sub, hc, hs, sub_zero, sub_zero,
    p.product_cos ha hk, p.product_sin ha hk]
  ring

theorem inactive_energy (p : Slice) {a : ℕ} (ha : a ∈ p.R) (hk : ¬ p.active a) :
    energy p.R p.c p.s p.defect a = 0 := by
  obtain ⟨hc, hs⟩ := p.removed a ha hk
  change energy p.R p.c p.s (fun x => p.ν x - p.projected x) a = _
  unfold energy
  rw [component_sub, component_sub, hc, hs, sub_self, sub_self]
  norm_num

theorem prefix_energy (p : Slice) {Y ε : ℝ} (hY : 0 ≤ Y) (h : p.Bounds Y ε) :
    (∑ a ∈ p.R, energy p.R p.c p.s p.α a) ≤ 2*Y := by
  rw [parseval p.orth, Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ p.R, 2*Y * p.α x := by
      refine Finset.sum_le_sum ?_
      intro x hx
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.cap x hx) (h.nonneg x hx)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left h.submass (by positivity : 0 ≤ 2*Y)).trans
        (le_of_eq (mul_one _))

/-- The factor |R| from Cauchy cancels the inverse Parseval factor.
    In particular there is no factor exponential in the modulus depth. -/
theorem mixing (p : Slice) {Y ε : ℝ} (hY : 0 ≤ Y) (hε : 0 ≤ ε)
    (h : p.Bounds Y ε) : p.variation ≤ Real.sqrt (2*Y)*ε := by
  have hn : 0 ≤ p.variation := by
    unfold variation
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  apply (sq_le_sq₀ hn (mul_nonneg (Real.sqrt_nonneg _) hε)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*Y)]
  calc
    _ ≤ (p.R.card : ℝ) * ∑ x ∈ p.R, p.defect x ^ 2 := count_cauchy _ _
    _ = ∑ a ∈ p.R, energy p.R p.c p.s p.defect a := (parseval p.orth p.defect).symm
    _ ≤ ∑ a ∈ p.R, energy p.R p.c p.s p.α a * ε^2 := by
      refine Finset.sum_le_sum ?_
      intro a ha
      have hp : 0 ≤ energy p.R p.c p.s p.α a :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      by_cases hk : p.active a
      · rw [p.active_energy ha hk]
        exact mul_le_mul_of_nonneg_left (h.primitive a ha hk) hp
      · rw [p.inactive_energy ha hk]
        exact mul_nonneg hp (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (p.prefix_energy hY h) (sq_nonneg _)

end Slice

/-- NC8 before inserting the explicit tail bounds. I indexes the retained
    pairs (b,h), whose moduli and suffix alphabets may all differ. -/
theorem window (I : Finset ℕ) (p : ℕ → Slice) {Y ε t : ℝ}
    (hY : 0 ≤ Y) (hε : 0 ≤ ε)
    (hI : (I.card : ℝ) ≤ 4*t^2)
    (h : ∀ i ∈ I, (p i).Bounds Y ε) :
    (∑ i ∈ I, (p i).variation) ≤ 4*t^2 * (Real.sqrt (2*Y)*ε) := by
  calc
    _ ≤ ∑ _i ∈ I, Real.sqrt (2*Y)*ε :=
      Finset.sum_le_sum (fun i hi => (p i).mixing hY hε (h i hi))
    _ = (I.card : ℝ) * (Real.sqrt (2*Y)*ε) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hI (mul_nonneg (Real.sqrt_nonneg _) hε)

private theorem balance {Y E : ℝ} (hY : 0 ≤ Y) (hYE : Y * E^4 = 1) :
    Real.sqrt (2*Y) * E^4 ≤ 2 * E^2 := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt (2*Y) * E^4)
    (by positivity : 0 ≤ 2 * E^2)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*Y)]
  calc
    _ = 2 * (Y * E^4) * E^4 := by ring
    _ = 2 * E^4 := by rw [hYE, mul_one]
    _ ≤ 4 * E^4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

/-- Absorb the retained, tail, and truncation costs into one rate. -/
private theorem absorb {t E : ℝ} (ht : 1 ≤ t) (hE : 0 ≤ E)
    (hsmall : 32*t^2 * E ≤ 1) :
    4*t^2 * (2 * E^2) + 8 * E^2 + t * E^4 / 2 ≤ E := by
  have ht₀ := zero_le_one.trans ht
  have ht₂ : t ≤ t^2 := by
    rw [pow_two]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht ht₀
  have hE₁ : E ≤ 1 := by
    calc
      E = 1 * E := (one_mul E).symm
      _ ≤ 32*t^2 * E := mul_le_mul_of_nonneg_right (by linarith only [ht, ht₂]) hE
      _ ≤ _ := hsmall
  have hE₂ : E^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ hE zero_le_one).mpr hE₁
  have hE₄ : E^4 ≤ E^2 := by
    calc
      _ = E^2 * E^2 := by ring
      _ ≤ 1 * E^2 := mul_le_mul_of_nonneg_right hE₂ (sq_nonneg _)
      _ = _ := one_mul _
  calc
    _ ≤ 4*t^2 * (2 * E^2) + 8 * E^2 + t * E^2 / 2 := by
      linarith only [mul_le_mul_of_nonneg_left hE₄ ht₀]
    _ = (8*t^2 + 8 + t/2) * E^2 := by ring
    _ ≤ (32*t^2) * E^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [ht, ht₂]) (sq_nonneg _)
    _ = (32*t^2 * E) * E := by ring
    _ ≤ 1 * E := mul_le_mul_of_nonneg_right hsmall hE
    _ = _ := one_mul _

/-- NC8 with x = β log²(t)/8. The two scalar hypotheses express
    32t² ≤ exp(x) and exp(−t/10000) ≤ exp(−2x). Each slice uses
    the real-offset cutoff exp(4x) and the primitive bound exp(−4x).
    The two explicit costs include both sides of the projection. -/
theorem nc8 (I : Finset ℕ) (p : ℕ → Slice) {t x : ℝ}
    (ht : 1 ≤ t) (hx : 32*t^2 ≤ Real.exp x) (htail : 2*x ≤ t/10000)
    (hI : (I.card : ℝ) ≤ 4*t^2)
    (h : ∀ i ∈ I, (p i).Bounds (Real.exp (4*x)) (Real.exp (-(4*x)))) :
    (∑ i ∈ I, (p i).variation) + 8 * Real.exp (-(t/10000)) +
      t / (2 * Real.exp (4*x)) ≤ Real.exp (-x) := by
  let E := Real.exp (-x)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hY := (Real.exp_pos (4*x)).le
  have hpow : Real.exp (-(4*x)) = E^4 := by
    unfold E
    rw [show -(4*x) = (-x + -x) + (-x + -x) by ring, Real.exp_add, Real.exp_add]
    ring
  have hYE : Real.exp (4*x) * E^4 = 1 := by
    rw [← hpow, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsmall : 32*t^2 * E ≤ 1 := by
    unfold E
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x), one_mul]
    exact hx
  have hdecay : Real.exp (-(t/10000)) ≤ E^2 := by
    calc
      _ ≤ Real.exp (-x + -x) := Real.exp_le_exp.mpr (by linarith only [htail])
      _ = E^2 := by unfold E; rw [Real.exp_add, pow_two]
  have hcut : t / (2 * Real.exp (4*x)) = t * E^4 / 2 := by
    rw [← hpow, Real.exp_neg]
    field_simp <;> ring
  have hw := window I p hY (Real.exp_pos (-(4*x))).le hI h
  rw [hpow] at hw
  have hsum := hw.trans (mul_le_mul_of_nonneg_left (balance hY hYE)
    (by positivity : 0 ≤ 4*t^2))
  rw [hcut]
  exact (add_le_add (add_le_add hsum
    (mul_le_mul_of_nonneg_left hdecay (by norm_num : (0:ℝ) ≤ 8))) le_rfl).trans
      (absorb ht hE hsmall)

end
end CollatzNaturalClock.BX106c
