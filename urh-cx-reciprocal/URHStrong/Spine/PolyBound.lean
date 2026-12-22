import URHStrong.Spine.PolyLocal

/-!
The degree-d cutoff is used only on the short segment. A telescoping
geometric estimate controls the discarded terms from the coefficient
energy. No restriction on d relative to m is required.
-/
set_option autoImplicit false
noncomputable section
namespace URHStrong
open Finset MeasureTheory
namespace Weighted
variable {m : ℕ}

def full (v : Fin m → ℚ) (x : ℝ) : ℝ :=
  ∑ i : Fin m, (v i : ℝ) * x^i.val

def low (v : Fin m → ℚ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ i : Fin m, (if i.val < d then (v i : ℝ) else 0) * x^i.val

private theorem coordinate (v : Fin m → ℚ) (i : Fin m) :
    |(v i : ℝ)| ≤ Real.sqrt (energy v : ℝ) := by
  apply Real.abs_le_sqrt
  have he : (v i)^2 ≤ energy v :=
    Finset.single_le_sum (f := fun j => (v j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact_mod_cast he

theorem tail (v : Fin m → ℚ) (d : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    |full v x - low v d x| ≤ 2 * (Real.sqrt (energy v : ℝ) / 2^d) := by
  let V := Real.sqrt (energy v : ℝ)
  let g (k : ℕ) := 2 * V * (1/2 : ℝ)^(max k d)
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have tel : (∑ i : Fin m, (g i.val - g (i.val+1))) = g 0 - g m := by
    rw [← Finset.sum_range (fun j => g j - g (j+1)), Finset.sum_range_sub']
  unfold full low
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin m, (g i.val - g (i.val+1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      by_cases hi : i.val < d
      · simp only [if_pos hi, sub_self, abs_zero, g, max_eq_right hi.le,
          max_eq_right (show i.val+1 ≤ d from hi), le_refl]
      · have hd : d ≤ i.val := le_of_not_gt hi
        rw [if_neg hi, zero_mul, sub_zero, abs_mul, abs_pow, abs_of_nonneg hx.1]
        calc
          _ ≤ V * (1/2:ℝ)^i.val :=
            mul_le_mul (coordinate v i) (pow_le_pow_left₀ hx.1 hx.2 _)
              (pow_nonneg hx.1 _) hV
          _ = _ := by
            unfold g
            rw [max_eq_left hd, max_eq_left (show d ≤ i.val+1 by omega), pow_succ]
            ring
    _ = g 0 - g m := tel
    _ ≤ g 0 := sub_le_self _ (by unfold g; positivity)
    _ = _ := by
      simp only [g, V, max_eq_right (Nat.zero_le d), div_pow, one_pow]
      ring

/-- Explicit coefficients of the truncation after an affine change. -/
theorem affine (v : Fin m → ℚ) (d : ℕ) (x c : ℝ) :
    ∃ a : ℕ → ℝ, eval d a = fun t => low v d (x+c*t) := by
  let b (i : Fin m) (k : ℕ) :=
    (if i.val < d then (v i : ℝ) else 0) *
      (c^k * x^(i.val-k) * (Nat.choose i.val k : ℝ))
  refine ⟨fun k => ∑ i : Fin m, b i k, ?_⟩
  funext t
  unfold eval low
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < d
  · have hs : range (i.val+1) ⊆ range d := Finset.range_mono (Nat.succ_le_of_lt hi)
    have extn : (∑ k ∈ range d, b i k * t^k) =
        ∑ k ∈ range (i.val+1), b i k * t^k := by
      symm
      refine Finset.sum_subset hs ?_
      intro k _ h
      have hk : i.val < k := by rw [Finset.mem_range] at h; omega
      simp [b, Nat.choose_eq_zero_of_lt hk]
    rw [extn, add_comm x, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold b
    rw [mul_pow]
    ring
  · simp [b, hi]

theorem bound (v : Fin m → ℚ) (d : ℕ) (hd : 1 ≤ d) (x : ℝ)
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    |full v x| ≤ 256 * (d:ℝ)^11 *
      (Real.sqrt (mass (full v)) + Real.sqrt (energy v : ℝ) / 2^d) := by
  by_cases h : 4 ≤ d
  · have hp : Continuous (full v) := by unfold full; fun_prop
    have hq : Continuous (low v d) := by unfold low; fun_prop
    exact nearby d h (full v) (low v d) hp hq
      (Real.sqrt (energy v : ℝ) / 2^d) (by positivity) (tail v d) x hx (affine v d x)
  · have he := tail v 0 x hx
    simp [low] at he
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have hb : (2:ℝ)^d ≤ 8 := by
      calc
        _ ≤ (2:ℝ)^3 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = _ := by norm_num
    have h₂ : (2:ℝ)^d ≤ 128 * (d:ℝ)^11 := by
      linarith only [hb, (one_le_pow₀ hd' : 1 ≤ (d:ℝ)^11)]
    have h₃ : Real.sqrt (energy v : ℝ) ≤
        128 * (d:ℝ)^11 * (Real.sqrt (energy v : ℝ) / 2^d) := by
      calc
        _ = (2:ℝ)^d * (Real.sqrt (energy v : ℝ) / 2^d) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
    have h₄ : 0 ≤ (d:ℝ)^11 * Real.sqrt (mass (full v)) := by positivity
    linarith only [he, h₃, h₄]

end Weighted

/-- Uniform weighted polynomial estimate in the normalization of FullGrid. -/
theorem poly_bound {m : ℕ} (v : Fin m → ℚ) (d : ℕ) (hd : 1 ≤ d)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    |∑ i : Fin m, (v i : ℝ) * x^i.val| ≤ 256 * (d : ℝ)^11 *
      (Real.sqrt (∫ y : ℝ in (0:ℝ)..1, y^10 * (∑ i : Fin m, (v i : ℝ) * y^i.val)^2) +
        Real.sqrt (energy v : ℝ) / 2^d) :=
  Weighted.bound v d hd x hx

end URHStrong
end
