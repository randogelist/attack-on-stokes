import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A density maximizing the variance of a fixed trace fills its largest
squared deviations from the weighted mean. The quantile may have positive
measure, in which case the allocation on that level is left unspecified. -/

namespace SteklovOdd

open MeasureTheory Filter Set

/-- Densities of mass m for a fixed trace f. The moment assumptions specify
exactly the integrability used below. The measure can be restricted arc length. -/
structure SunDensity (μ : Measure ℝ) (m : ℝ) (f ρ : ℝ → ℝ) : Prop where
  bounds : ∀ᵐ x ∂μ, ρ x ∈ Icc (0 : ℝ) 1
  integrable : Integrable ρ μ
  mass : (∫ x, ρ x ∂μ) = m
  first : Integrable (fun x => ρ x * f x) μ
  second : Integrable (fun x => ρ x * f x ^ 2) μ

noncomputable def sunWeightedVariance (μ : Measure ℝ) (m : ℝ) (f ρ : ℝ → ℝ) : ℝ :=
  (∫ x, ρ x * f x ^ 2 ∂μ) - (∫ x, ρ x * f x ∂μ) ^ 2 / m

noncomputable def sunMix (ρ η : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1-t) * ρ x + t * η x

variable {μ : Measure ℝ} {m : ℝ} {f ρ η : ℝ → ℝ}

private theorem sunMix_product {g : ℝ → ℝ} (t : ℝ)
    (hρ : Integrable (fun x => ρ x * g x) μ) (hη : Integrable (fun x => η x * g x) μ) :
    Integrable (fun x => sunMix ρ η t x * g x) μ ∧
    (∫ x, sunMix ρ η t x * g x ∂μ) =
      (1-t) * (∫ x, ρ x * g x ∂μ) + t * (∫ x, η x * g x ∂μ) := by
  have hi := hρ.const_mul (1-t)
  have hj := hη.const_mul t
  simp only [sunMix, add_mul, mul_assoc]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, integral_const_mul, integral_const_mul]

theorem SunDensity.mix (hρ : SunDensity μ m f ρ) (hη : SunDensity μ m f η)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : SunDensity μ m f (sunMix ρ η t) := by
  have hi := hρ.integrable.const_mul (1-t)
  have hj := hη.integrable.const_mul t
  refine ⟨?_, hi.add hj, ?_, (sunMix_product t hρ.first hη.first).1,
    (sunMix_product t hρ.second hη.second).1⟩
  · filter_upwards [hρ.bounds, hη.bounds] with x hx hy
    have hu := sub_nonneg.mpr ht.2
    exact ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg ht.1 hy.1),
      (add_le_add (mul_le_of_le_one_right hu hx.2)
        (mul_le_of_le_one_right ht.1 hy.2)).trans (sub_add_cancel 1 t).le⟩
  · unfold sunMix
    rw [integral_add hi hj, integral_const_mul, integral_const_mul, hρ.mass, hη.mass]
    ring

private theorem sun_variance_slope {m d A B S T : ℝ} (hm : 0 < m) (hd : A = m*d)
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      (1-t)*S + t*T - ((1-t)*A + t*B)^2 / m ≤ S - A^2 / m) :
    T - 2*d*B ≤ S - 2*d*A := by
  let D := (T - 2*d*B) - (S - 2*d*A)
  let K := (B-A)^2 / m
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) hm.le
  have he (t : ℝ) :
      (1-t)*S + t*T - ((1-t)*A + t*B)^2 / m =
      S - A^2 / m + t * (D - t*K) := by
    unfold D K
    rw [hd]
    field_simp [hm.ne']
    ring
  by_contra! hlt
  have hD : 0 < D := sub_pos.mpr hlt
  have hp := add_pos_of_nonneg_of_pos hK one_pos
  let t := min 1 (D / (K+1))
  have ht : 0 < t := lt_min one_pos (div_pos hD hp)
  have hb : t * (K+1) ≤ D := (le_div_iff₀ hp).mp (min_le_right _ _)
  have hs : 0 < D - t*K := by linarith only [ht, hb]
  have hu := h t ⟨ht.le, min_le_left _ _⟩
  rw [he] at hu
  exact (lt_add_of_pos_right _ (mul_pos ht hs)).not_ge hu

theorem SunDensity.score (hρ : SunDensity μ m f ρ) (d q : ℝ) :
    Integrable (fun x => ρ x * ((f x - d)^2 - q)) μ ∧
    (∫ x, ρ x * ((f x - d)^2 - q) ∂μ) =
      (∫ x, ρ x * f x^2 ∂μ) - 2*d * (∫ x, ρ x * f x ∂μ) + (d^2-q)*m := by
  have he (x : ℝ) : ρ x * ((f x - d)^2 - q) =
      ρ x * f x^2 - 2*d * (ρ x * f x) + (d^2-q) * ρ x := by ring
  have hi := hρ.first.const_mul (2*d)
  have hj := hρ.integrable.const_mul (d^2-q)
  simp only [he]
  have hsub : Integrable (fun x => ρ x * f x^2 - 2*d * (ρ x * f x)) μ := hρ.second.sub hi
  refine ⟨hsub.add hj, ?_⟩
  rw [integral_add hsub hj, integral_sub hρ.second hi,
    integral_const_mul, integral_const_mul, hρ.mass]

/-- First variation of the variance along every admissible line segment,
obtained by the exact quadratic expansion without differentiability hypotheses. -/
theorem sun_variance_first_variation (hm : 0 < m) (hρ : SunDensity μ m f ρ)
    (hopt : ∀ σ, SunDensity μ m f σ →
      sunWeightedVariance μ m f σ ≤ sunWeightedVariance μ m f ρ)
    {d : ℝ} (hd : (∫ x, ρ x * f x ∂μ) = m * d) (hη : SunDensity μ m f η) (q : ℝ) :
    (∫ x, η x * ((f x - d)^2 - q) ∂μ) ≤ (∫ x, ρ x * ((f x - d)^2 - q) ∂μ) := by
  rw [(hη.score d q).2, (hρ.score d q).2]
  refine add_le_add ?_ le_rfl
  refine sun_variance_slope hm hd ?_
  intro t ht
  have h := hopt _ (hρ.mix hη ht)
  unfold sunWeightedVariance at h
  rw [(sunMix_product t hρ.second hη.second).2, (sunMix_product t hρ.first hη.first).2] at h
  exact h

/-- For a competitor saturating all strict quantile inequalities, optimality
forces the same allocation off the level set. No assumption on ties is needed. -/
theorem sun_threshold_of_variance_max (hm : 0 < m) (hρ : SunDensity μ m f ρ)
    (hopt : ∀ σ, SunDensity μ m f σ →
      sunWeightedVariance μ m f σ ≤ sunWeightedVariance μ m f ρ)
    {d q : ℝ} (hd : (∫ x, ρ x * f x ∂μ) = m * d) (hη : SunDensity μ m f η)
    (hquantile : ∀ᵐ x ∂μ, (q < (f x - d)^2 → η x = 1) ∧ ((f x - d)^2 < q → η x = 0)) :
    ∀ᵐ x ∂μ, (q < (f x - d)^2 → ρ x = 1) ∧ ((f x - d)^2 < q → ρ x = 0) := by
  let g (x : ℝ) := (f x - d)^2 - q
  let Δ (x : ℝ) := η x * g x - ρ x * g x
  have hn : 0 ≤ᵐ[μ] Δ := by
    filter_upwards [hρ.bounds, hquantile] with x hx hq
    change 0 ≤ η x * g x - ρ x * g x
    rw [← sub_mul]
    rcases lt_trichotomy q ((f x-d)^2) with h | h | h
    · rw [hq.1 h]
      exact mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr h.le)
    · rw [show g x = 0 from sub_eq_zero.mpr h.symm, mul_zero]
    · rw [hq.2 h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.1) (sub_nonpos.mpr h.le)
  have hi := (hη.score d q).1
  have hj := (hρ.score d q).1
  have hz : (∫ x, Δ x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    unfold Δ g
    rw [integral_sub hi hj]
    exact sub_nonpos.mpr (sun_variance_first_variation hm hρ hopt hd hη q)
  have he : Δ =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hj)).mp hz
  filter_upwards [he, hquantile] with x hx hq
  change η x * g x - ρ x * g x = 0 at hx
  have heq (hg : g x ≠ 0) : ρ x = η x :=
    (mul_right_cancel₀ hg (sub_eq_zero.mp hx)).symm
  exact ⟨fun h => (heq (sub_pos.mpr h).ne').trans (hq.1 h),
    fun h => (heq (sub_neg.mpr h).ne).trans (hq.2 h)⟩

#print axioms sun_variance_first_variation
#print axioms sun_threshold_of_variance_max

end SteklovOdd
