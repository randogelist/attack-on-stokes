import Spine.SunPotentialBound
import Spine.SunKrad

/-! The normalized maximizing trace is represented almost everywhere by
the full logarithmic potential of its centered density on the active set.
The Euler tests and all intermediate traces are finite polynomials. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem sunPotential_integral_sum {E : Set ℝ} {w : ℝ → ℝ} {r : ℝ}
    (hw : IntegrableOn w E) (hr : r ∈ Ioo (0 : ℝ) 1) (c x : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, c * ∫ y in E,
      r^(i+1) / ((i+1 : ℕ) : ℝ) * Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * w y)
      atTop (𝓝 (c * ∫ y in E, sunKrad r (x-y) * w y)) := by
  let a (i : ℕ) := r^(i+1) / ((i+1 : ℕ) : ℝ)
  let q (i : ℕ) (y : ℝ) := Real.cos (((i+1 : ℕ) : ℝ) * (x-y))
  let F (i : ℕ) (y : ℝ) := a i * q i y * w y
  let f (y : ℝ) := sunKrad r (x-y) * w y
  have hi (i : ℕ) : IntegrableOn (F i) E := by
    have hc : Continuous (q i) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hj : IntegrableOn (fun y => w y * q i y) E :=
      Integrable.mul_bdd (c := 1) hw hc.aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have he : F i = fun y => a i * (w y * q i y) := by
      funext y
      unfold F
      ring
    rw [he]
    exact hj.const_mul _
  have hb (i : ℕ) (y : ℝ) : |F i y| ≤ r^i * |w y| := by
    have hn : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos i)
    have ha : 0 ≤ a i := div_nonneg (pow_nonneg hr.1.le _) (zero_le_one.trans hn)
    have hu : a i ≤ r^i := by
      refine (div_le_self (pow_nonneg hr.1.le _) hn).trans ?_
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2.le
    unfold F
    rw [abs_mul, abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right ha (Real.abs_cos_le_one _)).trans hu) (abs_nonneg _)
  have ht (y : ℝ) : HasSum (fun i => F i y) (f y) :=
    (sunKrad_hasSum hr (x-y)).mul_right (w y)
  have hs := (sunAbel_transfer (μ := volume.restrict E) (F := F) (f := f)
    (g := fun y => |w y|) hr hi hw.abs (fun _ => abs_nonneg _) hb ht).2
  refine (hs.const_mul c).congr' (Eventually.of_forall fun n => ?_)
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]

theorem SunTraceLimit.potential {E : Set ℝ} {m : ℝ} {f : ℝ → ℝ}
    (h : SunTraceLimit (steklovEig 1 E) f)
    (hm : 0 < m) (hs : E ⊆ Ico (0 : ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal m) (hn : sunTraceVariance m E f = 1) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) (2*Real.pi)),
      Real.pi * f x = steklovEig 1 E *
        ∫ y in E, sunK (x-y) * (f y - (∫ t in E, f t) / m) := by
  obtain ⟨p, hp, ht, hu⟩ := h.euler hm hs he hv hn
  let D := Ico (0 : ℝ) (2*Real.pi)
  let c := (∫ t in E, f t) / m
  let w (y : ℝ) := f y - c
  let b := steklovEig 1 E / Real.pi
  let P (r x : ℝ) := b * ∫ y in E, sunKrad r (x-y) * w y
  let L (x : ℝ) := b * ∫ y in E, sunK (x-y) * w y
  have hc : MemLp (fun _ : ℝ => c) 2 (volume.restrict D) := memLp_const _
  have hw : MemLp w 2 (volume.restrict D) := h.square.sub hc
  have hwi : IntegrableOn w D := hw.integrable one_le_two
  have hfi : IntegrableOn f D := h.square.integrable one_le_two
  have ha (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
      Tendsto (fun i => sunPotentialSmooth (p i) r x) atTop (𝓝 (P r x)) := by
    let g (i : ℕ) := b * ∫ y in E,
      r^(i+1) / ((i+1 : ℕ) : ℝ) * Real.cos (((i+1 : ℕ) : ℝ) * (x-y)) * w y
    exact sunPotentialSmooth_tendsto (g := g) x hr hp
      (sunPotential_mode_limit hs (hfi.mono_set hs) hu r x)
      (sunPotential_integral_sum (hwi.mono_set hs) hr b x)
  have hl (x : ℝ) : Tendsto (fun r => P r x) (𝓝[<] (1 : ℝ)) (𝓝 (L x)) :=
    (sunKrad_integral_tendsto hs hw x).const_mul b
  have hz := sunPotentialSmooth_boundary (P := P) (L := L) h.square hp ht ha hl
  filter_upwards [hz] with x hx
  change b * (∫ y in E, sunK (x-y) * w y) = f x at hx
  rw [← hx, ← mul_assoc, show Real.pi * b = steklovEig 1 E by
    unfold b
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ Real.pi_pos.ne']]

#print axioms SunTraceLimit.potential

end SteklovOdd
