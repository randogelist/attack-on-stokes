import Spine.SunReflection
import Spine.SunRigidity
import Spine.CosineWindow
import Spine.HalfBox
import Mathlib.Data.Fintype.BigOperators

/-! The second cosine moment on the reflected cells determines the
global Fourier moment. All angles may be on a periodic lift of the disk. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem second_moment_of_symmetric {E : Set ℝ} {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : volume (E \ symArcs α 2) = 0) (h₂ : volume (symArcs α 2 \ E) = 0) :
    (∫ x in E, Real.cos (2*x)) = 2 * Real.sin (Real.pi * α) := by
  have he : E =ᵐ[volume] symArcs α 2 := by
    have hl : ∀ᵐ x ∂volume, x ∉ E \ symArcs α 2 := by
      apply ae_iff.mpr
      exact measure_mono_null (fun _ hx => Classical.byContradiction hx) h₁
    have hr : ∀ᵐ x ∂volume, x ∉ symArcs α 2 \ E := by
      apply ae_iff.mpr
      exact measure_mono_null (fun _ hx => Classical.byContradiction hx) h₂
    filter_upwards [hl, hr] with x hx hy
    exact propext ⟨fun h => Classical.byContradiction fun hn => hx ⟨h, hn⟩,
      fun h => Classical.byContradiction fun hn => hy ⟨h, hn⟩⟩
  have hc : Continuous (fun x : ℝ => Real.cos (2*x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hp : Function.Periodic (fun x : ℝ => Real.cos (2*x)) Real.pi := by
    intro x
    simp only [mul_add, Real.cos_add_two_pi]
  rw [setIntegral_congr_set he, two_arc_window_integral ha hc hp,
    intervalIntegral.integral_comp_mul_left Real.cos two_ne_zero,
    mul_neg, show 2 * (Real.pi * α / 2) = Real.pi * α by ring, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable _ _), Real.sin_neg]
  ring

/-- At width 2π/m a cell contributes exactly 1/m times the second
cosine moment of its reflected set. -/
theorem cell_moment_transport {Γ : Set ℝ} (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hm : MeasurableSet Γ) {m : ℕ} (hm₀ : 0 < m) {a b ϕ : ℝ} (i : ℕ)
    (hlen : b - a = 2 * Real.pi / (m : ℝ))
    (hphase : (m : ℝ) * (a - ϕ) = (i : ℝ) * (2 * Real.pi)) :
    (∫ x in a..b, diskDensity Γ x * Real.cos ((m : ℝ) * (x - ϕ))) =
      (∫ x in reflectedSector Γ a b, Real.cos (2*x)) / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm₀
  let l := (b - a) / Real.pi
  have hL : (m : ℝ) * l = 2 := by
    unfold l
    rw [← mul_div_assoc, hlen, mul_div_cancel₀ _ hm'.ne',
      mul_div_cancel_right₀ _ Real.pi_pos.ne']
  have hb : a + l * Real.pi = b := by
    unfold l
    rw [div_mul_cancel₀ _ Real.pi_pos.ne', add_comm, sub_add_cancel]
  have hc : Continuous (fun x : ℝ => Real.cos (2*x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have he (x : ℝ) : Real.cos (2 * (2 * Real.pi - x)) = Real.cos (2*x) := by
    rw [show 2 * (2 * Real.pi - x) = ((2 : ℕ) : ℝ) * (2 * Real.pi) - 2*x by
      rw [Nat.cast_ofNat, mul_sub], Real.cos_nat_mul_two_pi_sub]
  have hsub := half_angular_substitution
    (fun x => diskDensity Γ x * Real.cos ((m : ℝ) * (x - ϕ))) a l
  rw [hb] at hsub
  have hh (x : ℝ) : Real.cos ((m : ℝ) * (a + l * x - ϕ)) = Real.cos (2*x) := by
    rw [show a + l * x - ϕ = l * x + (a - ϕ) by ring, mul_add, ← mul_assoc, hL,
      hphase, Real.cos_add_nat_mul_two_pi]
  simp only [hh] at hsub
  rw [← hsub, integral_reflectedSector hs hm a b hc he]
  unfold sectorWeight
  apply (eq_div_iff hm'.ne').mpr
  rw [mul_comm _ (m : ℝ), ← mul_assoc, hL]

theorem odd_moment_of_cell_moments {Γ : Set ℝ} {α : ℝ} {m : ℕ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hm₀ : 0 < m) (a : ℕ → ℝ)
    (hlen : ∀ i : Fin m, a (i.val+1) - a i.val = 2 * Real.pi / (m : ℝ))
    (hcell : ∀ i : Fin m,
      (∫ x in reflectedSector Γ (a i.val) (a (i.val+1)), Real.cos (2*x)) =
        2 * Real.sin (Real.pi * α)) :
    (∫ x in Γ, Real.cos ((m : ℝ) * (x - a 0))) = 2 * Real.sin (Real.pi * α) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm₀
  have hpos (i : ℕ) (hi : i ≤ m) :
      (m : ℝ) * (a i - a 0) = (i : ℝ) * (2 * Real.pi) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hwidth : a (i+1) - a i = 2 * Real.pi / (m : ℝ) := hlen ⟨i, hi⟩
      rw [show a (i+1) - a 0 = (a i - a 0) + (a (i+1) - a i) by ring,
        mul_add, ih (Nat.le_of_succ_le hi), hwidth, mul_div_cancel₀ _ hm'.ne',
        Nat.cast_succ, add_mul, one_mul]
  have hend : a m = a 0 + 2 * Real.pi := by
    have he := mul_left_cancel₀ hm'.ne' (hpos m le_rfl)
    linarith only [he]
  let f (x : ℝ) := Real.cos ((m : ℝ) * (x - a 0))
  let g (x : ℝ) := diskDensity Γ x * f x
  have hf : Continuous f :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hg : ∀ s t, IntervalIntegrable g volume s t := diskDensity_mul_integrable hm hf
  have hp : Function.Periodic f (2 * Real.pi) := by
    intro x
    unfold f
    rw [show x + 2 * Real.pi - a 0 = (x - a 0) + 2 * Real.pi by ring,
      mul_add, Real.cos_add_nat_mul_two_pi]
  have hpg : Function.Periodic g (2 * Real.pi) := (diskDensity_periodic Γ).mul hp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := m)
    (fun i _ => hg (a i) (a (i+1)))
  rw [← Fin.sum_univ_eq_sum_range, hend, hpg.intervalIntegral_add_eq (a 0) 0, zero_add] at hsum
  change (∫ x in Γ, f x) = _
  rw [← diskDensity_mul_integral hs hm f]
  change (∫ x in (0 : ℝ)..2 * Real.pi, g x) = _
  rw [← hsum]
  calc
    _ = ∑ _i : Fin m, (2 * Real.sin (Real.pi * α)) / (m : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (cell_moment_transport hs hm hm₀ i.val (hlen i) (hpos i.val i.isLt.le)).trans
        (congrArg (· / (m : ℝ)) (hcell i))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hm'.ne']

theorem odd_moment_of_reflected_cells {Γ : Set ℝ} {α : ℝ} {m : ℕ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm₀ : 0 < m) (a : ℕ → ℝ)
    (hlen : ∀ i : Fin m, a (i.val+1) - a i.val = 2 * Real.pi / (m : ℝ))
    (hcell : ∀ i : Fin m,
      volume (reflectedSector Γ (a i.val) (a (i.val+1)) \ symArcs α 2) = 0 ∧
      volume (symArcs α 2 \ reflectedSector Γ (a i.val) (a (i.val+1))) = 0) :
    (∫ x in Γ, Real.cos ((m : ℝ) * (x - a 0))) = 2 * Real.sin (Real.pi * α) :=
  odd_moment_of_cell_moments hs hm hm₀ a hlen
    (fun i => second_moment_of_symmetric ha (hcell i).1 (hcell i).2)

theorem fourierSaturation_of_reflected_cells {Γ : Set ℝ} {α : ℝ} {m : ℕ}
    (hs : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi)) (hm : MeasurableSet Γ)
    (hv : volume Γ = ENNReal.ofReal (2 * Real.pi * α))
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hm₀ : 0 < m) (a : ℕ → ℝ)
    (hlen : ∀ i : Fin m, a (i.val+1) - a i.val = 2 * Real.pi / (m : ℝ))
    (hcell : ∀ i : Fin m,
      volume (reflectedSector Γ (a i.val) (a (i.val+1)) \ symArcs α 2) = 0 ∧
      volume (symArcs α 2 \ reflectedSector Γ (a i.val) (a (i.val+1))) = 0) :
    FourierSaturation Γ α m :=
  (fourierSaturation_iff hs hv ha hm₀).mpr
    ⟨a 0, (odd_moment_of_reflected_cells hs hm ha hm₀ a hlen hcell).ge⟩

#print axioms odd_moment_of_reflected_cells

end SteklovOdd
