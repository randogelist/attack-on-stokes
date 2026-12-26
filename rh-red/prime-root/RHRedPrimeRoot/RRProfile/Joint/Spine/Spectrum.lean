import RHRedPrimeRoot.RRProfile.Joint.Spine.Radius
import RHRedPrimeRoot.RRProfile.Joint.Spine.Weight

/-! The two Cayley powers are indexed separately. Coinciding bases are
collected inside the growth proof, without imposing injectivity or a
symmetry under negation on the original zeros. -/
set_option autoImplicit false
noncomputable section

namespace RHRedPrimeRoot.RRProfile.Joint

open RHRedPrimeRoot.RRProfile.BX22
open RHRedPrimeRoot.RRProfile.BX23

/-- Input data at one fixed height. Multiplicities are strictly positive. -/
structure Spectrum (ι : Type*) where
  z : ι → ℂ
  m : ι → ℕ
  positive : ∀ i, 0 < m i
  strip : ∀ i, |(z i).re| < 1
  finiteMass : Summable fun i => ‖zeroWeight (m i) (z i)‖
  locallyFinite : ∀ B : ℝ, ∃ S : Finset ι, ∀ i ∉ S, B ≤ (z i).im ^ 2

namespace Spectrum

variable {ι : Type*} (s : Spectrum ι)

def a (i : ι) : ℂ := zeroWeight (s.m i) (s.z i)

def v (i : ι) : ℂ := cayleySquared (s.z i)

def w (i : ι) : ℂ :=
  1 - 4 * (1 / (1 - (s.z i)^2)) * (1 - 1 / (1 - (s.z i)^2))

def mass : ℝ := ∑' i, (s.a i).re

def OnLine : Prop := ∀ i, (s.z i).re = 0

def coeff : ι ⊕ ι → ℂ := Sum.elim s.a s.a

def node : ι ⊕ ι → ℂ := Sum.elim s.v (fun i => (s.v i)⁻¹)

def raw (n : ℕ) : ℂ := ∑' j, s.coeff j * (s.node j)^n

theorem mass_nonneg : 0 ≤ s.mass :=
  tsum_nonneg fun i => (zeroWeight_pos (s.positive i) (s.strip i)).le

private theorem regular (i : ι) : s.z i + 1 ≠ 0 ∧ s.z i - 1 ≠ 0 ∧ 1 - (s.z i)^2 ≠ 0 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp (s.strip i)
  have hp : s.z i + 1 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  have hm : s.z i - 1 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  refine ⟨hp, hm, ?_⟩
  rw [show 1 - (s.z i)^2 = -(s.z i + 1) * (s.z i - 1) by ring]
  exact mul_ne_zero (neg_ne_zero.mpr hp) hm

theorem fold (i : ι) : 2 * s.w i - 1 = (s.v i + (s.v i)⁻¹) / 2 := by
  obtain ⟨hp, hm, h⟩ := s.regular i
  exact fold_relation _ hp hm h

theorem node_finite (r : ℝ) (hr : 1 < r) :
    ∃ T : Finset (ι ⊕ ι), ∀ j ∉ T, ‖s.node j‖ ≤ r := by
  classical
  obtain ⟨S, hS⟩ := s.locallyFinite (4 / (r - 1))
  refine ⟨S.image Sum.inl ∪ S.image Sum.inr, ?_⟩
  rintro (i | i) hi
  · have hs : i ∉ S := fun h => hi (Finset.mem_union.mpr
      (.inl (Finset.mem_image_of_mem _ h)))
    exact cayley_le_of_high (s.strip i) hr (hS i hs)
  · have hs : i ∉ S := fun h => hi (Finset.mem_union.mpr
      (.inr (Finset.mem_image_of_mem _ h)))
    change ‖(cayleySquared (s.z i))⁻¹‖ ≤ r
    rw [← cayley_neg (s.strip i)]
    apply cayley_le_of_high (z := -(s.z i)) (by simpa only [Complex.neg_re, abs_neg] using s.strip i) hr
    simpa only [Complex.neg_im, neg_sq] using hS i hs

private theorem node_bounded : ∃ C : ℝ, ∀ i, ‖s.node i‖ ≤ C := by
  classical
  obtain ⟨S, hS⟩ := s.node_finite 2 (by norm_num)
  have hn : 0 ≤ ∑ j ∈ S, ‖s.node j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨2 + ∑ j ∈ S, ‖s.node j‖, fun i => ?_⟩
  by_cases hi : i ∈ S
  · have hb : ‖s.node i‖ ≤ ∑ j ∈ S, ‖s.node j‖ :=
      Finset.single_le_sum (f := fun j => ‖s.node j‖) (fun _ _ => norm_nonneg _) hi
    linarith
  · exact (hS i hi).trans (le_add_of_nonneg_right hn)

private theorem moments (f : ι → ℂ) (C : ℝ) (hb : ∀ i, ‖f i‖ ≤ C) (n : ℕ) :
    Summable fun i => s.a i * (f i)^n := by
  have ha : Summable fun i => ‖s.a i‖ := s.finiteMass
  refine Summable.of_norm_bounded (ha.mul_right (C^n)) ?_
  intro i
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i) n) (norm_nonneg _)

/-- The doubled spectrum encodes the two halves in (37). -/
theorem raw_eq_twice {p : ℕ} (hp : 1 < p) (n : ℕ) :
    s.raw n = 2 * readout p n s.a s.w := by
  obtain ⟨C, hc⟩ := s.node_bounded
  have hl (i : ι) : ‖s.v i‖ ≤ C := hc (.inl i)
  have hr (i : ι) : ‖(s.v i)⁻¹‖ ≤ C := hc (.inr i)
  have hb (i : ι) : ‖s.w i‖ ≤ (2+C+C)/4 := by
    have he : s.w i = (2 + s.v i + (s.v i)⁻¹) / 4 := by
      linear_combination (1/2 : ℂ) * s.fold i
    rw [he, norm_div, show ‖(4:ℂ)‖ = 4 by norm_num]
    have h₁ := norm_add_le (2 : ℂ) (s.v i)
    have h₂ := norm_add_le ((2 : ℂ) + s.v i) ((s.v i)⁻¹)
    rw [show ‖(2:ℂ)‖ = 2 by norm_num] at h₁
    linarith only [h₁, h₂, hl i, hr i]
  have hv (i : ι) : s.v i ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (s.regular i).1 (s.regular i).2.1)
  rw [solobolo_extraction hp s.a s.w s.v hv s.fold (s.moments _ _ hb)]
  have hs := s.moments s.v C hl n
  have hi := s.moments (fun i => (s.v i)⁻¹) C hr n
  let F : ι ⊕ ι → ℂ := fun j => s.coeff j * (s.node j)^n
  calc
    s.raw n = (∑' i, s.a i * (s.v i)^n) + (∑' i, s.a i * ((s.v i)⁻¹)^n) :=
      Summable.tsum_sum (f := F) hs hi
    _ = _ := by
      rw [← hs.tsum_add hi, ← tsum_mul_left]
      refine tsum_congr fun i => ?_
      ring

theorem line_of_raw (h : Envelope 1 s.raw) : s.OnLine := by
  have ha : Summable fun j => ‖s.coeff j‖ :=
    Summable.sum (fun j => ‖s.coeff j‖) s.finiteMass s.finiteMass
  have hp : ∀ j, 0 < (s.coeff j).re := by
    rintro (i | i) <;> exact zeroWeight_pos (s.positive i) (s.strip i)
  have hb := (positive_envelope_iff s.coeff s.node ha hp s.node_finite 1 le_rfl).mp h
  intro i
  have hlo : ‖cayleySquared (s.z i)‖ ≤ 1 := hb (.inl i)
  have hhi : ‖cayleySquared (-(s.z i))‖ ≤ 1 := by
    rw [cayley_neg (s.strip i)]
    exact hb (.inr i)
  obtain ⟨hl, hr⟩ := abs_lt.mp (s.strip i)
  have h₁ := mt (cayley_expands_iff (s.z i) hr).mpr (not_lt.mpr hlo)
  have hm : (-(s.z i)).re < 1 := by rw [Complex.neg_re]; linarith
  have h₂ := mt (cayley_expands_iff (-(s.z i)) hm).mpr (not_lt.mpr hhi)
  rw [Complex.neg_re] at h₂
  linarith

theorem line_bound {p : ℕ} (hp : 1 < p) (hon : s.OnLine) (n : ℕ) :
    ‖readout p n s.a s.w‖ ≤ s.mass := by
  have ha : Summable fun i => ‖s.a i‖ := s.finiteMass
  have hm : s.mass = ∑' i, ‖s.a i‖ :=
    tsum_congr fun i => (zeroWeight_line (s.m i) (hon i)).symm
  have hraw : ‖s.raw n‖ ≤ s.mass + s.mass := by
    rw [hm]
    have hs : HasSum (fun j => ‖s.coeff j‖) ((∑' i, ‖s.a i‖) + (∑' i, ‖s.a i‖)) :=
      HasSum.sum (f := fun j => ‖s.coeff j‖) ha.hasSum ha.hasSum
    unfold raw
    apply tsum_of_norm_bounded hs
    intro j
    have hu : ‖s.node j‖ = 1 := by
      rcases j with i | i
      · exact cayley_on_line (s.z i) (hon i)
      · change ‖(s.v i)⁻¹‖ = 1
        rw [norm_inv, show ‖s.v i‖ = 1 from cayley_on_line (s.z i) (hon i), inv_one]
    rw [norm_mul, norm_pow, hu, one_pow, mul_one]
  rw [s.raw_eq_twice hp, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num] at hraw
  linarith

end Spectrum
end RHRedPrimeRoot.RRProfile.Joint
end
