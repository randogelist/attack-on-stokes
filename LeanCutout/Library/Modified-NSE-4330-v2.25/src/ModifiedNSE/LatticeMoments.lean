import ModifiedNSE.DimensionInitial
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Absolute summability of polynomially weighted Fourier coefficients on the integer lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators

noncomputable section
namespace ModifiedNSE.LatticeMoments

variable {d : ℕ}

/-- Polynomial Wiener weight built from the lattice's coordinate ℓ¹ length. -/
def wienerWeight (m : ℕ) (k : Mode d) : ℝ :=
  (1 + ∑ j : Fin d, |(k j : ℝ)|) ^ m

theorem weight_nonneg (m : ℕ) (k : Mode d) : 0 ≤ wienerWeight m k := by
  unfold wienerWeight
  positivity

theorem weight_add_le (m : ℕ) (p q : Mode d) :
    wienerWeight m (p + q) ≤ wienerWeight m p * wienerWeight m q := by
  let len := fun k : Mode d => ∑ j : Fin d, |(k j : ℝ)|
  have hn (k : Mode d) : 0 ≤ len k := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have htri : len (p + q) ≤ len p + len q := by
    dsimp only [len]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    simpa only [Pi.add_apply, Int.cast_add] using abs_add_le (p j : ℝ) (q j : ℝ)
  change (1 + len (p + q)) ^ m ≤ (1 + len p) ^ m * (1 + len q) ^ m
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by linarith [hn (p + q)])
  nlinarith [mul_nonneg (hn p) (hn q)]

private def radius (k : Mode d) : ℝ := ‖fun j : Fin d => (k j : ℝ)‖

private theorem radius_zero (d : ℕ) : radius (0 : Mode d) = 0 := by
  have heq : (fun j : Fin d => (((0 : Mode d) j : ℤ) : ℝ)) = (0 : Fin d → ℝ) := by
    funext j
    simp
  unfold radius
  rw [heq, norm_zero]

private theorem coord_le_radius (k : Mode d) (j : Fin d) :
    |(k j : ℝ)| ≤ radius k := by
  unfold radius
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin d => (k j : ℝ)) j

private theorem radius_bounds {k : Mode d} (hk : k ≠ 0) (s : ℕ) :
    1 ≤ radius k ∧ radius k ^ s ≤ ∑ j : Fin d, |(k j : ℝ)| ^ s := by
  classical
  have hn : ∃ j, k j ≠ 0 := by
    by_contra! hall
    exact hk (funext hall)
  obtain ⟨i, hi⟩ := hn
  have hiZ : (1 : ℤ) ≤ |k i| := by
    have hp := abs_pos.mpr hi
    omega
  have hiR : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast hiZ
  refine ⟨hiR.trans (coord_le_radius k i), ?_⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin d => |(k j : ℝ)|) ⟨i, Finset.mem_univ i⟩
  have hR : radius k ≤ |(k j : ℝ)| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg (k j : ℝ))).mpr
    intro l
    simpa only [Real.norm_eq_abs] using hmax l (Finset.mem_univ l)
  exact (pow_le_pow_left₀ (norm_nonneg _) hR s).trans
    (Finset.single_le_sum (fun l _ => pow_nonneg (abs_nonneg (k l : ℝ)) s) hj)

private def kernel (s : ℝ) (n : ℤ) : ℝ :=
  1 / |(n : ℝ)| ^ s + (if n = 0 then 1 else 0)

private theorem kernel_nonneg (s : ℝ) (n : ℤ) : 0 ≤ kernel s n := by
  unfold kernel
  have h := one_div_nonneg.mpr (Real.rpow_nonneg (abs_nonneg (n : ℝ)) s)
  split_ifs <;> linarith

private theorem kernel_summable {s : ℝ} (hs : 1 < s) : Summable (kernel s) := by
  have h : Summable (fun n : ℤ => 1 / |(n : ℝ)| ^ s) := by
    simpa only [add_zero] using (Real.summable_one_div_int_add_rpow 0 s).mpr hs
  have hzero : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  unfold kernel
  exact h.add hzero

/-- Finite sums over lattice points are bounded by sums over their coordinate boxes. -/
private theorem kernel_product_summable (d : ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (fun k : Mode d => ∏ j : Fin d, kernel s (k j)) := by
  classical
  apply summable_of_sum_le (f := fun k : Mode d => ∏ j : Fin d, kernel s (k j))
    (c := ∏ _j : Fin d, ∑' n : ℤ, kernel s n)
    (fun k => Finset.prod_nonneg (fun j _ => kernel_nonneg s (k j)))
  intro u
  let t : Fin d → Finset ℤ := fun j => u.image (fun k => k j)
  have hu : u ⊆ Fintype.piFinset t := by
    intro k hk
    exact Fintype.mem_piFinset.mpr (fun j => Finset.mem_image_of_mem _ hk)
  calc
    _ ≤ ∑ k ∈ Fintype.piFinset t, ∏ j : Fin d, kernel s (k j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hu
        (fun k _ _ => Finset.prod_nonneg (fun j _ => kernel_nonneg s (k j)))
    _ = ∏ j : Fin d, ∑ n ∈ t j, kernel s n :=
      (Finset.prod_univ_sum t (fun _ n => kernel s n)).symm
    _ ≤ _ := Finset.prod_le_prod
      (fun j _ => Finset.sum_nonneg (fun n _ => kernel_nonneg s n))
      (fun j _ => (kernel_summable hs).sum_le_tsum (t j) (fun n _ => kernel_nonneg s n))

private theorem inv_radius_le_kernel {s R : ℝ} (hs : 0 < s) (hR : 1 ≤ R)
    (n : ℤ) (hn : |(n : ℝ)| ≤ R) : (R ^ s)⁻¹ ≤ kernel s n := by
  by_cases h0 : n = 0
  · subst n
    simpa [kernel, Real.zero_rpow hs.ne'] using
      inv_le_one_of_one_le₀ (Real.one_le_rpow hR hs.le)
  · have hp : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast h0)
    simpa only [kernel, if_neg h0, add_zero, one_div] using
      inv_anti₀ (Real.rpow_pos_of_pos hp s) (Real.rpow_le_rpow hp.le hn hs.le)

/-- Use a separable integer p-series with s > 1 and s*d ≤ d+1. -/
private theorem summable_radius_inverse (d : ℕ) :
    Summable (fun k : Mode d => (radius k)⁻¹ ^ (d + 1)) := by
  classical
  let s : ℝ := 1 + 1 / ((d : ℝ) + 1)
  have hden : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hs : 1 < s := lt_add_of_pos_right 1 (one_div_pos.mpr hden)
  have hsd : s * (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
    calc
      _ = (d : ℝ) + (d : ℝ) / ((d : ℝ) + 1) := by
        dsimp only [s]
        simp only [div_eq_mul_inv]
        ring
      _ ≤ (d : ℝ) + 1 := add_le_add le_rfl ((div_le_one hden).mpr (by linarith))
      _ = _ := by simp
  have hrad (k : Mode d) : 0 ≤ radius k := norm_nonneg _
  refine Summable.of_nonneg_of_le
    (fun k => pow_nonneg (inv_nonneg.mpr (hrad k)) (d + 1)) ?_
    (kernel_product_summable d hs)
  intro k
  by_cases hk : k = 0
  · subst k
    rw [radius_zero, inv_zero, zero_pow (Nat.succ_ne_zero d)]
    exact Finset.prod_nonneg (fun j _ => kernel_nonneg s _)
  have hR1 := (radius_bounds hk 1).1
  have hR : 0 < radius k := zero_lt_one.trans_le hR1
  have hpow : (radius k ^ s) ^ d ≤ radius k ^ (d + 1) := by
    calc
      _ = radius k ^ (s * (d : ℝ)) := (Real.rpow_mul_natCast hR.le s d).symm
      _ ≤ radius k ^ ((d + 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 hsd
      _ = _ := Real.rpow_natCast _ _
  calc
    (radius k)⁻¹ ^ (d + 1) ≤ ((radius k ^ s)⁻¹) ^ d := by
      simp only [inv_pow]
      exact inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hR s) d) hpow
    _ = ∏ _j : Fin d, (radius k ^ s)⁻¹ := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => inv_nonneg.mpr (Real.rpow_nonneg hR.le s))
      (fun j _ => inv_radius_le_kernel (zero_lt_one.trans hs) hR1 (k j) (coord_le_radius k j))

/-- A uniform bound of order m+d+1 already suffices for the Wiener moment
of order m. The zero frequency contributes one isolated finite term. -/
theorem moment_summable_of_power_bound (b : Mode d → ℂ) (m : ℕ) (C : ℝ)
    (hb : ∀ k : Mode d,
      (1 + ∑ j : Fin d, |(k j : ℝ)| ^ (m + (d + 1))) * ‖b k‖ ≤ C) :
    Summable (fun k : Mode d => wienerWeight m k * ‖b k‖) := by
  classical
  let A := ((d : ℝ) + 1) ^ m * C
  have hdelta : Summable (fun k : Mode d => if k = 0 then ‖b 0‖ else 0) :=
    (hasSum_ite_eq (0 : Mode d) ‖b 0‖).summable
  have hs : Summable (fun k : Mode d =>
      A * (radius k)⁻¹ ^ (d + 1) + (if k = 0 then ‖b 0‖ else 0)) :=
    ((summable_radius_inverse d).mul_left A).add hdelta
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _)) _ hs
  intro k
  by_cases hk : k = 0
  · subst k
    rw [radius_zero]
    simp [wienerWeight]
  rw [if_neg hk, add_zero]
  obtain ⟨hR1, hRsum⟩ := radius_bounds hk (m + (d + 1))
  have hR : 0 < radius k := by linarith
  have hsum : (∑ j : Fin d, |(k j : ℝ)|) ≤ (d : ℝ) * radius k := by
    calc
      _ ≤ ∑ _j : Fin d, radius k := Finset.sum_le_sum (fun j _ => coord_le_radius k j)
      _ = _ := by simp
  have hweight : wienerWeight m k ≤ (((d : ℝ) + 1) * radius k) ^ m := by
    apply pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + ∑ j : Fin d, |(k j : ℝ)|)
    nlinarith
  have hden : (radius k ^ m * ‖b k‖) * radius k ^ (d + 1) ≤ C := by
    calc
      _ = radius k ^ (m + (d + 1)) * ‖b k‖ := by rw [pow_add]; ring
      _ ≤ (1 + ∑ j : Fin d, |(k j : ℝ)| ^ (m + (d + 1))) * ‖b k‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ C := hb k
  have hdiv := (le_div_iff₀ (pow_pos hR (d + 1))).mpr hden
  calc
    _ ≤ (((d : ℝ) + 1) * radius k) ^ m * ‖b k‖ :=
      mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
    _ = ((d : ℝ) + 1) ^ m * (radius k ^ m * ‖b k‖) := by rw [mul_pow]; ring
    _ ≤ ((d : ℝ) + 1) ^ m * (C / radius k ^ (d + 1)) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = A * (radius k)⁻¹ ^ (d + 1) := by rw [div_eq_mul_inv, inv_pow]; dsimp [A]; ring

/-- Each component of a smooth periodic datum has finite absolute Fourier
moments of every polynomial order. -/
theorem physical_moment_summable (a : Physical.Field d) (ha : Periodic.Admissible a)
    (m : ℕ) (i : Fin d) :
    Summable (fun k : Mode d => wienerWeight m k * ‖Physical.coeff a k i‖) := by
  obtain ⟨C, hC⟩ := DimensionInitial.physical_coefficient_power_bound a ha (m + (d + 1)) i
  exact moment_summable_of_power_bound (fun k => Physical.coeff a k i) m C hC

end ModifiedNSE.LatticeMoments
end
