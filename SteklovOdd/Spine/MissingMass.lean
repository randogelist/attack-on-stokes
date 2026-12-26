import Spine.BandVariation
import Spine.CosineTail
import Spine.CosineFraction

/-! On the omitted arcs, a finite band's missing mass is at most
2N(1−t) times its full mass. The complementary estimate uses a
pointwise square, so the two traces need only be orthogonal on the circle. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem band_missing_mass {N : ℕ} {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 a) x) ^ 2) -
      bdryL2 (symArcs t 2) (baseMode 1 a) ≤
    2 * (N : ℝ) * (1 - t) * (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval (baseMode 1 a) x) ^ 2) := by
  let I := Set.Ico (0 : ℝ) (2 * Real.pi)
  let C := (N : ℝ) * ∑ i ∈ a.support, (a i) ^ 2
  let f (x : ℝ) := (trigEval (baseMode 1 a) x) ^ 2
  have hc : Continuous f := (analyticOnNhd_trigEval _).continuous.pow 2
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u I volume :=
    hu.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hC : Continuous (fun _ : ℝ => C) := continuous_const
  have hΓ : symArcs t 2 ⊆ I := fun _ hx => hx.1
  have hn (x : ℝ) : 0 ≤ C - f x := sub_nonneg.mpr (band_pointwise_mass hs x)
  have h : (∫ x in symArcs t 2, C - f x) ≤ ∫ x in I, C - f x :=
    setIntegral_mono_set (hi (hC.sub hc)) (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hx => hΓ hx)
  have he : (∫ x in I, f x) = Real.pi * ∑ i ∈ a.support, (a i) ^ 2 := by
    unfold I f
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      full_baseMode_mass]
  rw [integral_sub ((hi hC).mono_set hΓ) ((hi hc).mono_set hΓ),
    integral_sub (hi hC) (hi hc), he, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, volume_symArcs ht (Nat.succ_pos 1),
    ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos ht.1).le] at h
  have hv : (volume I).toReal = 2 * Real.pi := by
    rw [show I = Set.Ico (0 : ℝ) (2 * Real.pi) from rfl, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  rw [hv] at h
  unfold C f at h
  rw [full_baseMode_mass, bdryL2]
  linarith only [h]

theorem missing_mass_square {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    {f h g : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) (hg : Continuous g)
    (he : ∀ x, f x = h x + g x) {q : ℝ} (hq : 0 ≤ q) :
    q * (1 - q) * ((∫ x in (0 : ℝ)..2 * Real.pi, (h x) ^ 2) - ∫ x in Γ, (h x) ^ 2) ≤
      q * ((∫ x in (0 : ℝ)..2 * Real.pi, (f x) ^ 2) - ∫ x in Γ, (f x) ^ 2) +
      ((∫ x in (0 : ℝ)..2 * Real.pi, (g x) ^ 2) - ∫ x in Γ, (g x) ^ 2) := by
  let I := Set.Ico (0 : ℝ) (2 * Real.pi)
  let D (x : ℝ) := q * (f x) ^ 2 + (g x) ^ 2 - q * (1 - q) * (h x) ^ 2
  have hn (x : ℝ) : 0 ≤ D x := by
    unfold D
    rw [he x]
    linarith only [sq_nonneg (q * h x + g x), mul_nonneg hq (sq_nonneg (g x))]
  have cf : Continuous (fun x => q * (f x) ^ 2) := continuous_const.mul (hf.pow 2)
  have ch : Continuous (fun x => q * (1 - q) * (h x) ^ 2) := continuous_const.mul (hh.pow 2)
  have cg : Continuous (fun x => (g x) ^ 2) := hg.pow 2
  have cs : Continuous (fun x => q * (f x) ^ 2 + (g x) ^ 2) := cf.add cg
  have cd : Continuous D := cs.sub ch
  have hi {u : ℝ → ℝ} (hu : Continuous u) : IntegrableOn u I volume :=
    hu.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hd {S : Set ℝ} (hs : S ⊆ I) :
      (∫ x in S, D x) = q * (∫ x in S, (f x) ^ 2) + (∫ x in S, (g x) ^ 2) -
        q * (1 - q) * (∫ x in S, (h x) ^ 2) := by
    unfold D
    rw [integral_sub ((hi cs).mono_set hs) ((hi ch).mono_set hs),
      integral_add ((hi cf).mono_set hs) ((hi cg).mono_set hs),
      integral_const_mul, integral_const_mul]
  have hw (u : ℝ → ℝ) : (∫ x in I, (u x) ^ 2) = ∫ x in (0 : ℝ)..2 * Real.pi, (u x) ^ 2 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← integral_Ico_eq_integral_Ioc]
  have hm : (∫ x in Γ, D x) ≤ ∫ x in I, D x :=
    setIntegral_mono_set (hi cd) (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall fun _ hx => hΓ hx)
  rw [hd hΓ, hd (Set.Subset.refl I), hw f, hw g, hw h] at hm
  linarith only [hm]

end SteklovOdd
