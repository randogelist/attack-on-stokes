import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Contour
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.TailReading

/-!
The uniform approximation preserves the lower-bound test. Exponential
decay preserves a limiting value without any sign hypothesis on c.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter
open scoped Topology

variable {u v : ℕ → ℝ} {Q : ℂ → ℂ} {N J : ℕ → ℕ} {C : ℝ}

theorem floor_transfer (h : ∀ n, |u n - v n| ≤ C) (hf : SparseFloor u N J) :
    SparseFloor v N J := by
  obtain ⟨B,hB⟩ := hf
  refine ⟨B-C, hB.mono ?_⟩
  intro l hl k hk hj
  linarith only [hl k hk hj, (le_abs_self _).trans (h (k*N l))]

theorem floor_equiv (h : ∀ n, |u n - v n| ≤ C) :
    SparseFloor u N J ↔ SparseFloor v N J :=
  ⟨floor_transfer h, floor_transfer (C := C) (fun n => by rw [abs_sub_comm]; exact h n)⟩

theorem transfer_inversion (hC : 0 ≤ C) (h : ∀ n, |u n - v n| ≤ C)
    (hi : Inversion Q u) : Inversion Q v := by
  intro δ β hg
  obtain ⟨D⟩ := hi δ β hg
  obtain ⟨A,hA,hE⟩ := D.error
  refine ⟨⟨D.b, D.mass, D.angle, D.nonneg, D.positive, A+C, add_nonneg hA hC, ?_⟩⟩
  filter_upwards [hE] with n hn
  let z := Real.exp (β * (n : ℝ)) * wave D.mass D.angle n
  have he : C ≤ C * Real.exp (δ * (n : ℝ)) :=
    le_mul_of_one_le_right hC (Real.one_le_exp (mul_nonneg hg.1.le (Nat.cast_nonneg n)))
  change |v n + z| ≤ _
  rw [add_mul, show v n + z = u n + z - (u n - v n) by ring]
  exact (abs_sub _ _).trans (add_le_add hn ((h n).trans he))

variable {c : Nat.Primes → ℝ} {D : ℝ}

theorem finite_floor_iff (hD : 0 ≤ D) (hc : ∀ p, |c p| ≤ D) :
    SparseFloor (finiteSamples c) N J ↔ SparseFloor (samples c) N J := by
  obtain ⟨C,h⟩ := sample_error hD hc
  exact (floor_equiv h).symm

theorem finite_inversion (hD : 0 ≤ D) (hc : ∀ p, |c p| ≤ D)
    (hi : Inversion Q (samples c)) : Inversion Q (finiteSamples c) := by
  obtain ⟨C,h⟩ := sample_error hD hc
  exact transfer_inversion ((abs_nonneg _).trans (h 0)) h hi

theorem sample_difference_zero (hD : 0 ≤ D) (hc : ∀ p, |c p| ≤ D) :
    Tendsto (fun n => samples c n - finiteSamples c n) atTop (𝓝 0) := by
  let A := (16 / Real.log 2 + 1) * 2 * D * 16
  have he : Tendsto (fun n : ℕ => Real.exp (-10 * (n : ℝ))) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => 10 * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 10)
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hr
  have ht : Tendsto (fun n : ℕ => A * Real.exp (-10 * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul A
  have hl := ht.neg
  rw [neg_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl ht
    (fun n => (abs_le.mp (sample_error_exp hD hc n)).1)
    (fun n => (abs_le.mp (sample_error_exp hD hc n)).2)

theorem finite_limit (hD : 0 ≤ D) (hc : ∀ p, |c p| ≤ D) {L : ℝ}
    (h : Tendsto (samples c) atTop (𝓝 L)) :
    Tendsto (finiteSamples c) atTop (𝓝 L) := by
  have hh := h.sub (sample_difference_zero hD hc)
  rw [sub_zero] at hh
  exact hh.congr fun n => sub_sub_cancel _ _


/-- Bounded real errors can be absorbed on each positive contour. -/
theorem finite_contour (hD : 0 ≤ D) (hc : ∀ p, |c p| ≤ D)
    (hi : Contour Q (samples c)) : Contour Q (finiteSamples c) := by
  obtain ⟨C,h⟩ := sample_error hD hc
  have hC := (abs_nonneg _).trans (h 0)
  intro δ hd hoff
  obtain ⟨W⟩ := hi δ hd hoff
  obtain ⟨A,hA,hE⟩ := W.estimate
  refine ⟨⟨W.b, W.enumeration, A+C, add_nonneg hA hC, ?_⟩⟩
  filter_upwards [hE] with n hn
  have he : C ≤ C * Real.exp (δ * (n : ℝ)) :=
    le_mul_of_one_le_right hC (Real.one_le_exp (mul_nonneg hd.le (Nat.cast_nonneg n)))
  let z := oscillation W.enumeration n
  have hh : ‖(samples c n : ℂ) - (finiteSamples c n : ℂ)‖ ≤ C := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h n
  change ‖(finiteSamples c n : ℂ) + z‖ ≤ _
  rw [add_mul, show (finiteSamples c n : ℂ) + z =
    (samples c n : ℂ) + z - ((samples c n : ℂ) - (finiteSamples c n : ℂ)) by ring]
  exact (norm_sub_le _ _).trans (add_le_add hn (hh.trans he))

#print axioms finite_floor_iff
#print axioms finite_inversion
#print axioms finite_limit
#print axioms finite_contour

end Secondgen.Admission.OddURH.RadialHeat

end
