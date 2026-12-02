import ModifiedNSE.FourierEvolutionLimit

/-! Rapid forward-time Fourier curves and absolute convergence of their bilinear transports. -/
set_option autoImplicit false

namespace ModifiedNSE.FourierRapid
noncomputable section
open scoped BigOperators
open LatticeMoments (wienerWeight weight_nonneg)

variable {d : ℕ}

def RapidOn (x : ℝ → Coeff d) : Prop :=
  ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ), 0 ≤ t → ∀ k i, wienerWeight m k * ‖x t k i‖ ≤ B

theorem weight_one_le (m : ℕ) (k : Mode d) : 1 ≤ wienerWeight m k := by
  unfold wienerWeight
  apply one_le_pow₀
  have h : 0 ≤ ∑ j : Fin d, |(k j : ℝ)| := Finset.sum_nonneg fun j _ => abs_nonneg _
  linarith

theorem weight_orders_add (r s : ℕ) (k : Mode d) :
    wienerWeight (r+s) k = wienerWeight r k * wienerWeight s k := by
  unfold wienerWeight
  exact pow_add _ _ _

theorem rapid_limit (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a)) :
    RapidOn (GalerkinCoefficientLimit.coeff g) := by
  intro m
  obtain ⟨B, hB, hb⟩ := GalerkinCoefficientLimit.all_orders a ha m
  refine ⟨B,hB,?_⟩
  intro t ht k i
  obtain ⟨hs,h⟩ := hb g t ht
  have hi : ‖GalerkinCoefficientLimit.coeff g t k i‖ ≤ Wiener.mass (GalerkinCoefficientLimit.coeff g t) k :=
    Finset.single_le_sum (fun j _ => norm_nonneg (GalerkinCoefficientLimit.coeff g t k j))
      (Finset.mem_univ i)
  have hterm := hs.sum_le_tsum ({k} : Finset (Mode d))
    (fun j _ => mul_nonneg (weight_nonneg m j) (Wiener.mass_nonneg _ j))
  rw [Finset.sum_singleton] at hterm
  exact (mul_le_mul_of_nonneg_left hi (weight_nonneg m k)).trans (hterm.trans h)

theorem coefficient_majorant {x : ℝ → Coeff d} (hx : RapidOn x) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t → ∀ k i,
      wienerWeight m k * ‖x t k i‖ ≤ A * (wienerWeight (d+1) k)⁻¹ := by
  obtain ⟨A,hA,h⟩ := hx (m+(d+1))
  refine ⟨A,hA,?_⟩
  intro t ht k i
  rw [← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans_le (weight_one_le (d+1) k))]
  simpa only [weight_orders_add m (d+1), mul_right_comm] using h t ht k i

theorem rapid_summable {x : ℝ → Coeff d} (hx : RapidOn x) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin d) :
    Summable (fun k => wienerWeight m k * ‖x t k i‖) := by
  obtain ⟨A,_,h⟩ := coefficient_majorant hx m
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
    (fun k => h t ht k i) ((FourierEvolutionLimit.inverse_weight_summable d).mul_left A)

def bilinearTerm (x y : Coeff d) (k : Mode d) (i : Fin d) (p : Mode d) : ℂ :=
  (∑ j : Fin d, x p j * ((k j - p j : ℤ) : ℂ)) *
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I * y (k - p) i

def bilinearTransport (x y : Coeff d) (k : Mode d) (i : Fin d) : ℂ :=
  ∑' p, bilinearTerm x y k i p

theorem coord_le_weight (q : Mode d) (j : Fin d) : |(q j : ℝ)| ≤ wienerWeight 1 q := by
  simp only [wienerWeight, pow_one]
  have h : |(q j : ℝ)| ≤ ∑ l : Fin d, |(q l : ℝ)| :=
    Finset.single_le_sum (fun l _ => abs_nonneg (q l : ℝ)) (Finset.mem_univ j)
  linarith

/-- The entire convolution, including its differential symbol, has a summable
majorant at every prescribed output weight, independently of output mode and time. -/
theorem term_majorant {x y : ℝ → Coeff d} (hx : RapidOn x) (hy : RapidOn y) (m : ℕ) :
    ∃ D : Mode d → ℝ, Summable D ∧ (∀ p, 0 ≤ D p) ∧ ∀ t : ℝ, 0 ≤ t → ∀ k i p,
      wienerWeight m k * ‖bilinearTerm (x t) (y t) k i p‖ ≤ D p := by
  obtain ⟨A,hA,hxA⟩ := coefficient_majorant hx m
  obtain ⟨B,hB,hyB⟩ := hy (m+1)
  let γ := ‖((2 * Real.pi : ℝ) : ℂ)‖
  have hγ : 0 ≤ γ := norm_nonneg _
  let C := (d : ℝ) * (A * B * γ)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hA hB) hγ)
  refine ⟨fun p => C * (wienerWeight (d+1) p)⁻¹,
    (FourierEvolutionLimit.inverse_weight_summable d).mul_left C,
    fun p => mul_nonneg hC (inv_nonneg.mpr (weight_nonneg _ p)), ?_⟩
  intro t ht k i p
  let q := k-p
  have hsplit : wienerWeight m k ≤ wienerWeight m p * wienerWeight m q := by
    have h : p + q = k := by dsimp only [q]; abel
    simpa only [h] using LatticeMoments.weight_add_le m p q
  let V := (wienerWeight (d+1) p)⁻¹
  have hV : 0 ≤ V := inv_nonneg.mpr (weight_nonneg _ p)
  have hq : wienerWeight m q * wienerWeight 1 q * ‖y t q i‖ ≤ B := by
    rw [← weight_orders_add]
    exact hyB t ht q i
  have hh (j : Fin d) : wienerWeight m k *
      ‖x t p j * ((k j - p j : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I * y t q i‖ ≤
        (A * B * γ) * V := by
    simp only [norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one]
    change wienerWeight m k * (‖x t p j‖ * |(q j : ℝ)| * γ * ‖y t q i‖) ≤ _
    calc
      _ ≤ (wienerWeight m p * wienerWeight m q) *
          (‖x t p j‖ * wienerWeight 1 q * γ * ‖y t q i‖) :=
        mul_le_mul hsplit (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coord_le_weight q j) (norm_nonneg _))
            hγ) (norm_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hγ) (norm_nonneg _))
          (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
      _ = (wienerWeight m p * ‖x t p j‖) *
          (wienerWeight m q * wienerWeight 1 q * ‖y t q i‖) * γ := by ring
      _ ≤ (A * V) * B * γ := mul_le_mul_of_nonneg_right (mul_le_mul (hxA t ht p j) hq
        (mul_nonneg (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)) (norm_nonneg _))
        (mul_nonneg hA hV)) hγ
      _ = _ := by ring
  unfold bilinearTerm
  simp only [Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_nonneg m k)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j : Fin d, (A * B * γ) * V := Finset.sum_le_sum (fun j _ => hh j)
    _ = C * (wienerWeight (d+1) p)⁻¹ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [C, V]
      ring

theorem rapid_bilinear {x y : ℝ → Coeff d} (hx : RapidOn x) (hy : RapidOn y) :
    RapidOn (fun t => bilinearTransport (x t) (y t)) := by
  intro m
  obtain ⟨D,hD,hDn,hb⟩ := term_majorant hx hy m
  refine ⟨∑' p, D p, tsum_nonneg hDn, ?_⟩
  intro t ht k i
  let f := bilinearTerm (x t) (y t) k i
  have hweighted : Summable (fun p => wienerWeight m k * ‖f p‖) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (weight_nonneg m k) (norm_nonneg _))
      (fun p => hb t ht k i p) hD
  have hf : Summable (fun p => ‖f p‖) := hweighted.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => le_mul_of_one_le_left (norm_nonneg _) (weight_one_le m k))
  calc
    _ ≤ wienerWeight m k * ∑' p, ‖f p‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hf) (weight_nonneg m k)
    _ = ∑' p, wienerWeight m k * ‖f p‖ := tsum_mul_left.symm
    _ ≤ ∑' p, D p := hweighted.tsum_le_tsum (fun p => hb t ht k i p) hD

end
end ModifiedNSE.FourierRapid
