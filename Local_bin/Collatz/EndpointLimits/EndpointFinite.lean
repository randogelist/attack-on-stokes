import LogMass
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section

namespace AdaptiveEndpoint

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Unnormalized mass of an attained endpoint fibre. -/
def fibreMass (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ) (z : ℕ) : ℝ :=
  ∑ i ∈ s.filter (fun i => e i = z), w i

/-- Unnormalized signed moment of an endpoint fibre. -/
def fibreMoment (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ i ∈ s.filter (fun i => e i = z), w i * f i

/-- Conditional mean; the value on a zero-mass fibre is zero. -/
def fibreMean (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f : ℕ → ℝ) (z : ℕ) : ℝ :=
  fibreMoment s w e f z / fibreMass s w e z

/-- The actual positive-part squared endpoint certificate, normalized by
the source mass. No endpoint or source is discarded. -/
def endpointSquare (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f : ℕ → ℝ) : ℝ :=
  (∑ z ∈ s.image e,
    fibreMass s w e z * (max (fibreMean s w e f z) 0) ^ 2) /
    (∑ i ∈ s, w i)

def endpointEpsilon (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (endpointSquare s w e f)

theorem fibreMass_nonneg (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (z : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ fibreMass s w e z := by
  apply Finset.sum_nonneg
  intro i hi
  exact hw i (Finset.mem_filter.mp hi).1

/-- Finite weighted Cauchy--Schwarz with arbitrary nonnegative weights. -/
theorem weighted_cauchy (s : Finset ℕ) (w f : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤
      (∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg (f i)))
  intro i _
  exact le_of_eq (by ring)

theorem fibre_cauchy (s : Finset ℕ) (w f : ℕ → ℝ)
    (e : ℕ → ℕ) (z : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    fibreMoment s w e f z ^ 2 ≤
      fibreMass s w e z * fibreMoment s w e (fun i => f i ^ 2) z := by
  exact weighted_cauchy (s.filter (fun i => e i = z)) w f
    (fun i hi => hw i (Finset.mem_filter.mp hi).1)

theorem fibreMoment_eq_zero_of_mass_eq_zero (s : Finset ℕ)
    (w : ℕ → ℝ) (e : ℕ → ℕ) (f : ℕ → ℝ) (z : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : fibreMass s w e z = 0) :
    fibreMoment s w e f z = 0 := by
  have hc := fibre_cauchy s w f e z hw
  rw [hz, zero_mul] at hc
  have hm : fibreMoment s w e f z * fibreMoment s w e f z = 0 := by
    nlinarith [sq_nonneg (fibreMoment s w e f z)]
  exact (mul_eq_zero.mp hm).elim id id

/-- This identity also includes zero-mass fibres; no positivity premise
on each individual source or fibre is required. -/
theorem fibreMass_mul_mean (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f : ℕ → ℝ) (z : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    fibreMass s w e z * fibreMean s w e f z = fibreMoment s w e f z := by
  by_cases hz : fibreMass s w e z = 0
  · have hm := fibreMoment_eq_zero_of_mass_eq_zero s w e f z hw hz
    simp only [hz, zero_mul, hm]
  · unfold fibreMean
    field_simp [hz]

theorem fibreMoment_le_positive_mean (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) (z : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    fibreMoment s w e f z ≤
      fibreMass s w e z * max (fibreMean s w e f z) 0 := by
  rw [← fibreMass_mul_mean s w e f z hw]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _)
    (fibreMass_nonneg s w e z hw)

theorem sum_fibreMass (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ) :
    (∑ z ∈ s.image e, fibreMass s w e z) = ∑ i ∈ s, w i := by
  exact Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_image_of_mem e hi) w

theorem sum_fibreMoment (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f : ℕ → ℝ) :
    (∑ z ∈ s.image e, fibreMoment s w e f z) = ∑ i ∈ s, w i * f i := by
  exact Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_image_of_mem e hi) (fun i => w i * f i)

theorem endpointSquare_nonneg (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ endpointSquare s w e f := by
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (fibreMass_nonneg s w e z hw) (sq_nonneg _)
  · exact Finset.sum_nonneg hw

theorem endpointEpsilon_nonneg (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) :
    0 ≤ endpointEpsilon s w e f := Real.sqrt_nonneg _

theorem endpointEpsilon_sq (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    endpointEpsilon s w e f ^ 2 = endpointSquare s w e f :=
  Real.sq_sqrt (endpointSquare_nonneg s w e f hw)

/-- This is exactly the sum using endpoint probabilities and conditional
means, rather than an unnormalized substitute. -/
theorem endpointSquare_eq_probability_sum (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) :
    endpointSquare s w e f =
      ∑ z ∈ s.image e, (fibreMass s w e z / (∑ i ∈ s, w i)) *
        (max (fibreMean s w e f z) 0) ^ 2 := by
  unfold endpointSquare
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- The untruncated signed source mean is bounded above by the exact
positive-part endpoint certificate. This requires only finite algebra. -/
theorem mean_residual_le_epsilon (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i) ≤ endpointEpsilon s w e f := by
  let R : ℝ := ∑ z ∈ s.image e,
    fibreMass s w e z * max (fibreMean s w e f z) 0
  let Q : ℝ := ∑ z ∈ s.image e,
    fibreMass s w e z * (max (fibreMean s w e f z) 0) ^ 2
  have hraw : (∑ i ∈ s, w i * f i) ≤ R := by
    rw [← sum_fibreMoment s w e f]
    exact Finset.sum_le_sum (fun z _ => fibreMoment_le_positive_mean s w e f z hw)
  have hc : R ^ 2 ≤ (∑ i ∈ s, w i) * Q := by
    have h := weighted_cauchy (s.image e) (fibreMass s w e)
      (fun z => max (fibreMean s w e f z) 0)
      (fun z _ => fibreMass_nonneg s w e z hw)
    simpa only [sum_fibreMass] using h
  have hcs : (R / (∑ i ∈ s, w i)) ^ 2 ≤ Q / (∑ i ∈ s, w i) := by
    calc
      (R / (∑ i ∈ s, w i)) ^ 2 = R ^ 2 / (∑ i ∈ s, w i) ^ 2 :=
        div_pow _ _ _
      _ ≤ ((∑ i ∈ s, w i) * Q) / (∑ i ∈ s, w i) ^ 2 :=
        div_le_div_of_nonneg_right hc (sq_nonneg _)
      _ = Q / (∑ i ∈ s, w i) := by
        field_simp [ne_of_gt hW] <;> ring
  have hroot : R / (∑ i ∈ s, w i) ≤ Real.sqrt (Q / (∑ i ∈ s, w i)) :=
    Real.le_sqrt_of_sq_le hcs
  exact (div_le_div_of_nonneg_right hraw hW.le).trans hroot

theorem mean_residual_le_epsilon_of_sum_eq_one (s : Finset ℕ)
    (w : ℕ → ℝ) (e : ℕ → ℕ) (f : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : (∑ i ∈ s, w i) = 1) :
    (∑ i ∈ s, w i * f i) ≤ endpointEpsilon s w e f := by
  have hpos : 0 < ∑ i ∈ s, w i := by rw [hW]; norm_num
  simpa only [hW, div_one] using mean_residual_le_epsilon s w e f hw hpos

/-- The positive conditional endpoint mean has expectation at most its
quadratic certificate. -/
theorem positive_endpoint_mean_le_epsilon (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) :
    (∑ z ∈ s.image e,
      fibreMass s w e z * max (fibreMean s w e f z) 0) /
      (∑ i ∈ s, w i) ≤ endpointEpsilon s w e f := by
  let R : ℝ := ∑ z ∈ s.image e,
    fibreMass s w e z * max (fibreMean s w e f z) 0
  let Q : ℝ := ∑ z ∈ s.image e,
    fibreMass s w e z * (max (fibreMean s w e f z) 0) ^ 2
  have hc : R ^ 2 ≤ (∑ i ∈ s, w i) * Q := by
    have h := weighted_cauchy (s.image e) (fibreMass s w e)
      (fun z => max (fibreMean s w e f z) 0)
      (fun z _ => fibreMass_nonneg s w e z hw)
    simpa only [sum_fibreMass] using h
  have hcs : (R / (∑ i ∈ s, w i)) ^ 2 ≤ Q / (∑ i ∈ s, w i) := by
    calc
      (R / (∑ i ∈ s, w i)) ^ 2 = R ^ 2 / (∑ i ∈ s, w i) ^ 2 :=
        div_pow _ _ _
      _ ≤ ((∑ i ∈ s, w i) * Q) / (∑ i ∈ s, w i) ^ 2 :=
        div_le_div_of_nonneg_right hc (sq_nonneg _)
      _ = Q / (∑ i ∈ s, w i) := by
        field_simp [ne_of_gt hW] <;> ring
  exact Real.le_sqrt_of_sq_le hcs

theorem fibreMean_mono_add (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f g : ℕ → ℝ) (z : ℕ) (c : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hc : 0 ≤ c) (hfg : ∀ i ∈ s, f i ≤ g i + c) :
    fibreMean s w e f z ≤ fibreMean s w e g z + c := by
  by_cases hz : fibreMass s w e z = 0
  · simpa only [fibreMean, hz, div_zero, zero_add] using hc
  · have hm := lt_of_le_of_ne (fibreMass_nonneg s w e z hw) (Ne.symm hz)
    have hmoment : fibreMoment s w e f z ≤
        fibreMoment s w e g z + c * fibreMass s w e z := by
      calc
        fibreMoment s w e f z ≤
            ∑ i ∈ s.filter (fun i => e i = z), w i * (g i + c) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left (hfg i (Finset.mem_filter.mp hi).1)
            (hw i (Finset.mem_filter.mp hi).1)
        _ = fibreMoment s w e g z + c * fibreMass s w e z := by
          unfold fibreMoment fibreMass
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
    unfold fibreMean
    apply (div_le_iff₀ hm).mpr
    calc
      fibreMoment s w e f z ≤
          fibreMoment s w e g z + c * fibreMass s w e z := hmoment
      _ = (fibreMoment s w e g z / fibreMass s w e z + c) *
          fibreMass s w e z := by
        field_simp [hz] <;> ring

/-- A uniform one-sided error in the source observable introduces at most
the same additive error in the exact endpoint certificate. -/
theorem endpointEpsilon_mono_add (s : Finset ℕ) (w : ℕ → ℝ) (e : ℕ → ℕ)
    (f g : ℕ → ℝ) (c : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) (hc : 0 ≤ c)
    (hfg : ∀ i ∈ s, f i ≤ g i + c) :
    endpointEpsilon s w e f ≤ endpointEpsilon s w e g + c := by
  let R : ℝ := ∑ z ∈ s.image e,
    fibreMass s w e z * max (fibreMean s w e g z) 0
  let Q : ℝ := ∑ z ∈ s.image e,
    fibreMass s w e z * (max (fibreMean s w e g z) 0) ^ 2
  have hpositive : ∀ z : ℕ,
      max (fibreMean s w e f z) 0 ≤ max (fibreMean s w e g z) 0 + c := by
    intro z
    apply max_le
    · have h := fibreMean_mono_add s w e f g z c hw hc hfg
      have hg := le_max_left (fibreMean s w e g z) 0
      linarith
    · exact add_nonneg (le_max_right _ _) hc
  have hraw : (∑ z ∈ s.image e,
      fibreMass s w e z * (max (fibreMean s w e f z) 0) ^ 2) ≤
      Q + 2 * c * R + c ^ 2 * (∑ i ∈ s, w i) := by
    calc
      _ ≤ ∑ z ∈ s.image e,
          fibreMass s w e z * (max (fibreMean s w e g z) 0 + c) ^ 2 := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_left _ (fibreMass_nonneg s w e z hw)
        have ha : 0 ≤ max (fibreMean s w e f z) 0 := le_max_right _ _
        have hb : 0 ≤ max (fibreMean s w e g z) 0 + c :=
          add_nonneg (le_max_right _ _) hc
        have hp := mul_nonneg (sub_nonneg.mpr (hpositive z)) (add_nonneg hb ha)
        nlinarith
      _ = Q + 2 * c * R + c ^ 2 * (∑ i ∈ s, w i) := by
        dsimp only [Q, R]
        rw [← sum_fibreMass s w e]
        rw [Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        ring
  have hfirst : R / (∑ i ∈ s, w i) ≤ endpointEpsilon s w e g :=
    positive_endpoint_mean_le_epsilon s w e g hw hW
  have hsq : endpointSquare s w e f ≤
      endpointSquare s w e g + 2 * c * endpointEpsilon s w e g + c ^ 2 := by
    calc
      endpointSquare s w e f ≤
          (Q + 2 * c * R + c ^ 2 * (∑ i ∈ s, w i)) / (∑ i ∈ s, w i) :=
        div_le_div_of_nonneg_right hraw hW.le
      _ = endpointSquare s w e g + 2 * c * (R / (∑ i ∈ s, w i)) + c ^ 2 := by
        change _ = Q / (∑ i ∈ s, w i) + 2 * c * (R / (∑ i ∈ s, w i)) + c ^ 2
        field_simp [ne_of_gt hW] <;> ring
      _ ≤ endpointSquare s w e g + 2 * c * endpointEpsilon s w e g + c ^ 2 := by
        have hp := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 2 * c by positivity)
        linarith
  have hef := endpointEpsilon_sq s w e f hw
  have heg := endpointEpsilon_sq s w e g hw
  have hg0 := endpointEpsilon_nonneg s w e g
  apply le_of_not_gt
  intro hlt
  have hp : 0 <
      (endpointEpsilon s w e f - (endpointEpsilon s w e g + c)) *
        (endpointEpsilon s w e f + (endpointEpsilon s w e g + c)) := by
    apply mul_pos (sub_pos.mpr hlt)
    linarith
  nlinarith

end AdaptiveEndpoint

namespace AdaptiveEndpoint

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Conditional averaging and positive-part truncation cannot increase the
normalized source second moment. -/
theorem endpointSquare_le_sourceSquare (s : Finset ℕ) (w : ℕ → ℝ)
    (e : ℕ → ℕ) (f : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    endpointSquare s w e f ≤
      (∑ i ∈ s, w i * f i ^ 2) / (∑ i ∈ s, w i) := by
  have hpoint : ∀ z : ℕ,
      fibreMass s w e z * (max (fibreMean s w e f z) 0) ^ 2 ≤
        fibreMoment s w e (fun i => f i ^ 2) z := by
    intro z
    have hsecond : 0 ≤ fibreMoment s w e (fun i => f i ^ 2) z := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hw i (Finset.mem_filter.mp hi).1) (sq_nonneg _)
    by_cases hz : fibreMass s w e z = 0
    · simpa only [hz, zero_mul] using hsecond
    · have hm : 0 < fibreMass s w e z :=
        lt_of_le_of_ne (fibreMass_nonneg s w e z hw) (Ne.symm hz)
      by_cases hf : 0 ≤ fibreMean s w e f z
      · rw [max_eq_left hf]
        have hc := div_le_div_of_nonneg_right (fibre_cauchy s w f e z hw) hm.le
        have heq : fibreMass s w e z * fibreMean s w e f z ^ 2 =
            fibreMoment s w e f z ^ 2 / fibreMass s w e z := by
          unfold fibreMean
          field_simp [hz]
        rw [heq]
        calc
          _ ≤ (fibreMass s w e z * fibreMoment s w e (fun i => f i ^ 2) z) /
                fibreMass s w e z := hc
          _ = fibreMoment s w e (fun i => f i ^ 2) z := by
            field_simp [hz]
      · rw [max_eq_right (le_of_not_ge hf)]
        simpa using hsecond
  unfold endpointSquare
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg hw)
  calc
    _ ≤ ∑ z ∈ s.image e, fibreMoment s w e (fun i => f i ^ 2) z :=
      Finset.sum_le_sum (fun z _ => hpoint z)
    _ = _ := sum_fibreMoment s w e (fun i => f i ^ 2)

/-- A nonnegative source envelope gives a uniform endpoint certificate
bound whenever its weighted second moment is bounded. -/
theorem endpointEpsilon_le_of_source_envelope (s : Finset ℕ)
    (w : ℕ → ℝ) (e : ℕ → ℕ) (f g : ℕ → ℝ) (C : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : 0 < ∑ i ∈ s, w i)
    (hC : 0 ≤ C) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hsecond : (∑ i ∈ s, w i * g i ^ 2) ≤ C ^ 2 * (∑ i ∈ s, w i)) :
    endpointEpsilon s w e f ≤ C := by
  have hmono := endpointEpsilon_mono_add s w e f g 0 hw hW (by norm_num)
    (fun i hi => by simpa using hfg i hi)
  have hs := endpointSquare_le_sourceSquare s w e g hw
  have hsC : (∑ i ∈ s, w i * g i ^ 2) / (∑ i ∈ s, w i) ≤ C ^ 2 :=
    (div_le_iff₀ hW).mpr hsecond
  have he := endpointEpsilon_sq s w e g hw
  have hbound : endpointEpsilon s w e g ≤ C := by
    nlinarith [endpointEpsilon_nonneg s w e g]
  simpa using hmono.trans (by simpa using hbound)

end AdaptiveEndpoint
