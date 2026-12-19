import OZDI_asym.DensityOne.PrimeSamples
import OZDI_asym.DensityOne.JetProjection
import OZDI_asym.DensityOne.Lagrange
import OZDI_asym.DensityOne.ExpRecover
import OZDI_asym.DensityOne.ShellLoss

/-!
# A uniform inverse bound for the complex prime sample matrix

After projection onto a real coordinate the samples of the exponential
grid cost a factor of at most s³. Interpolation and weighted Rolle recovery
give the two scalar estimates, which share the same shell allowance.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

private theorem prime_inverse_cost {s b : ℕ} (hs : 8 ≤ s) (hb : b ≤ s) :
    2 * (s : ℝ) ^ 3 * Real.exp ((s : ℝ) ^ 4) *
      Real.exp ((s : ℝ) ^ 5) ^ (2 * b) ≤ inverseBudget s := by
  have h8 : (8 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (1 : ℝ) ≤ s := by linarith
  have hsmall : 2 * (s : ℝ) ^ 3 ≤ Real.exp ((s : ℝ) ^ 4) := by
    calc
      _ ≤ (s : ℝ) * (s : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (s : ℝ) ^ 4 := by ring
      _ ≤ _ := by linarith only [Real.add_one_le_exp ((s : ℝ) ^ 4)]
  calc
    _ ≤ Real.exp ((s : ℝ) ^ 4) * Real.exp ((s : ℝ) ^ 4) *
        Real.exp ((s : ℝ) ^ 5) ^ (2 * b) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le) (by positivity)
    _ = Real.exp ((s : ℝ) ^ 4 + (s : ℝ) ^ 4 + ((2 * b : ℕ) : ℝ) * (s : ℝ) ^ 5) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
    _ ≤ inverseBudget s := by
      unfold inverseBudget
      apply Real.exp_monotone
      have h46 : (s : ℝ) ^ 4 ≤ (s : ℝ) ^ 6 := pow_le_pow_right₀ h1 (by decide)
      have hb' : ((2 * b : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left 2 hb
      have h6 := mul_le_mul_of_nonneg_right hb' (show 0 ≤ (s : ℝ) ^ 5 by positivity)
      calc
        _ ≤ 4 * (s : ℝ) ^ 6 := by nlinarith only [h46, h6]
        _ ≤ (s : ℝ) * (s : ℝ) ^ 6 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (s : ℝ) ^ 7 := by ring
        _ ≤ _ := pow_le_pow_right₀ h1 (by decide : (7 : ℕ) ≤ 9)

private theorem projected_prime_bound {s t : ℕ} (hs : 8 ≤ s)
    (hL : (t + 2) ^ 6 ≤ s) (ht : t + 1 ≤ s) (hb : (t + 1) ^ 2 ≤ s)
    (a : Index → ℂ) {δ : ℝ} (hd : 0 ≤ δ)
    (ha : ∀ p : Nat.Primes, p.val ≤ (t + 2) ^ 6 →
      ‖∑ j ∈ grid t, a j * jetAF j p.val‖ ≤ δ)
    (u : ℂ → ℝ) (hu : u = Complex.re ∨ u = Complex.im) :
    ∀ j ∈ grid t, |u (a j)| ≤ δ * (s : ℝ) ^ 3 * Real.exp ((s : ℝ) ^ 4) *
      Real.exp ((s : ℝ) ^ 5) ^ (2 * ((t + 1) ^ 2)) := by
  obtain ⟨Z, hz, hZ, hsep, hprime⟩ := prime_samples hL
  have hn : ∀ z : ℂ, |u z| ≤ ‖z‖ := by
    rcases hu with rfl | rfl
    · exact Complex.abs_re_le_norm
    · exact Complex.abs_im_le_norm
  have hF : ∀ x ∈ Z, |expGrid t (projected t u a) x| ≤ δ * (s : ℝ) ^ 3 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hprime x hx
    rw [jet_projection t a p u hu, abs_mul,
      abs_of_nonneg (show 0 ≤ (p.val : ℝ) ^ 3 by positivity), mul_comm δ]
    have hps : (p.val : ℝ) ≤ s := Nat.cast_le.mpr (hp.trans hL)
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hps 3)
      ((hn _).trans (ha p hp)) (abs_nonneg _) (by positivity)
  obtain ⟨g, he, hdeg, hcoeff⟩ := interpolate_bound (δ := δ * (s : ℝ) ^ 3)
    hs Z (hz.le.trans hb) (fun x hx => (hZ x hx).1) (fun x hx => (hZ x hx).2)
    hsep (by positivity) (expGrid t (projected t u a)) hF
  have htrunc : ∀ k ≤ t, ∀ m : ℕ, t + 1 ≤ m → projected t u a (k, m) = 0 := by
    intro k _ m hm
    simp [projected, show ¬ m ≤ t by omega]
  have hr := exp_recover (H := δ * (s : ℝ) ^ 3 * Real.exp ((s : ℝ) ^ 4))
    hs ht (projected t u a) htrunc g (by positivity) hdeg hcoeff Z hz hZ
    (fun x hx => (he x hx).symm)
  rintro ⟨k, m⟩ hj
  rw [grid] at hj
  obtain ⟨hk, hm⟩ := Finset.mem_product.mp hj
  have hk' : k ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hm' : m ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  simpa only [projected, if_pos hm', abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    using hr k hk' m hm'

theorem eventual_prime_bound : ∀ᶠ i : ℕ in atTop,
    PrimeBound (shellDegree i) ((shellDegree i + 2) ^ 6) (inverseBudget (shellSize i)) := by
  filter_upwards [shellSize_tendsto.eventually_ge_atTop 8, shellDegree_bound] with i hs hi
  let t := shellDegree i
  let s := shellSize i
  have hL : (t + 2) ^ 6 ≤ s := by
    calc
      _ = ((t + 2) ^ 6) ^ 1 := (pow_one _).symm
      _ ≤ ((t + 2) ^ 6) ^ (t + 1) :=
        pow_le_pow_right₀ (one_le_pow₀ (by omega : 1 ≤ t + 2)) (by omega)
      _ ≤ _ := hi
  have hb : (t + 1) ^ 2 ≤ s :=
    (Nat.pow_le_pow_left (by omega : t + 1 ≤ t + 2) 2).trans
      ((pow_le_pow_right₀ (by omega : 1 ≤ t + 2) (by decide : 2 ≤ 6)).trans hL)
  have ht : t + 1 ≤ s := by
    refine le_trans ?_ hb
    simpa only [pow_one] using
      pow_le_pow_right₀ (by omega : 1 ≤ t + 1) (by decide : (1 : ℕ) ≤ 2)
  intro a δ hd ha j hj
  have h := projected_prime_bound hs hL ht hb a hd ha
  have hr := h Complex.re (Or.inl rfl) j hj
  have him := h Complex.im (Or.inr rfl) j hj
  refine (Complex.norm_le_abs_re_add_abs_im (a j)).trans ((add_le_add hr him).trans ?_)
  calc
    _ = δ * (2 * (s : ℝ) ^ 3 * Real.exp ((s : ℝ) ^ 4) *
        Real.exp ((s : ℝ) ^ 5) ^ (2 * ((t + 1) ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (prime_inverse_cost hs hb) hd

end Secondgen.Admission.OZDIAsym.DensityOne

end
