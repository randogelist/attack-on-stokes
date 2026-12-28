import MMSMPhysical.TotalAction.Realize.Spine.Mask
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
BX39–40, (92). The measure is the finite spectral energy at the
observation time. Counting and continuum spectra use the same proof.
The high mask is strict, so boundary atoms belong to the lower piece.
-/
noncomputable section
open Set Filter Topology MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05

structure Moments (d : ℕ) (k E R : ℝ) (Y : ℕ → ℝ) where
  trunc : ℕ → ℝ
  trunc_nonneg : 0 ≤ trunc 0
  trunc_mono : Monotone trunc
  ball : trunc 0 ≤ k ^ (d-1) * (E - Y 0)
  shell : ∀ i, trunc (i+1) - trunc i ≤ frequency k (i+1) ^ (d-1) * (Y i - Y (i+1))
  exhaustion : Tendsto trunc atTop (𝓝 R)

variable {X : Type*} [MeasurableSpace X] {d : ℕ} {k E R : ℝ} {Y : ℕ → ℝ}

/-- Integrate the moment on nested closed balls. In dimensions d ≥ 2
the moment vanishes at zero regardless of the mass of the zero mode.
The exhaustion uses the full integrable moment for domination. -/
def Moments.of_measure (μ : Measure X) [IsFiniteMeasure μ] (ω : X → ℝ)
    (hk : 0 < k) (hm : Measurable ω) (hn : ∀ x, 0 ≤ ω x)
    (hi : Integrable (fun x => ω x ^ (d-1)) μ)
    (hE : (∫ _x, (1 : ℝ) ∂μ) ≤ E)
    (hY : ∀ i, Y i = ∫ x, ({x | frequency k i < ω x} : Set X).indicator
      (fun _ => (1 : ℝ)) x ∂μ)
    (hR : R = ∫ x, ω x ^ (d-1) ∂μ) :
    Moments d k E R Y := by
  let w := fun x => ω x ^ (d-1)
  let B := fun i : ℕ => {x | ω x ≤ frequency k i}
  let A := fun i : ℕ => {x | frequency k i < ω x}
  let L := fun i => (B i).indicator w
  let U := fun i => (A i).indicator (fun _ => (1 : ℝ))
  have h1 : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const _
  have hL (i : ℕ) : Integrable (L i) μ :=
    hi.indicator (measurableSet_le hm measurable_const)
  have hU (i : ℕ) : Integrable (U i) μ :=
    h1.indicator (measurableSet_lt measurable_const hm)
  have high (i : ℕ) : Y i = ∫ x, U i x ∂μ := hY i
  have inside (i : ℕ) (x : X) (hx : ω x ≤ frequency k i) :
      L i x = w x ∧ U i x = 0 :=
    ⟨indicator_of_mem (show x ∈ B i from hx) _,
      indicator_of_notMem (show x ∉ A i from not_lt.mpr hx) _⟩
  have outside (i : ℕ) (x : X) (hx : frequency k i < ω x) :
      L i x = 0 ∧ U i x = 1 :=
    ⟨indicator_of_notMem (show x ∉ B i from not_le.mpr hx) _,
      indicator_of_mem (show x ∈ A i from hx) _⟩
  have hw (x : X) : 0 ≤ w x := pow_nonneg (hn x) _
  have rangeL (i : ℕ) (x : X) : 0 ≤ L i x ∧ L i x ≤ w x := by
    rcases le_or_gt (ω x) (frequency k i) with h | h
    · rw [(inside i x h).1]
      exact ⟨hw x, le_rfl⟩
    · rw [(outside i x h).1]
      exact ⟨le_rfl, hw x⟩
  have rising (i : ℕ) : frequency k i ≤ frequency k (i+1) := by
    have hp := frequency_pos hk i
    unfold frequency at hp ⊢
    rw [pow_succ]
    linarith only [hp]
  refine ⟨fun i => ∫ x, L i x ∂μ, ?_, ?_, ?_, ?_, ?_⟩
  · exact integral_nonneg (fun x => (rangeL 0 x).1)
  · apply monotone_nat_of_le_succ
    intro i
    apply integral_mono (hL i) (hL (i+1))
    intro x
    rcases le_or_gt (ω x) (frequency k i) with h | h
    · exact le_of_eq ((inside i x h).1.trans (inside (i+1) x (h.trans (rising i))).1.symm)
    · exact (outside i x h).1.le.trans (rangeL (i+1) x).1
  · have h0 : frequency k 0 = k := by simp [frequency]
    calc
      _ ≤ ∫ x, k ^ (d-1) * (1 - U 0 x) ∂μ := by
        apply integral_mono (hL 0) ((h1.sub' (hU 0)).const_mul (k ^ (d-1)))
        intro x
        change L 0 x ≤ k ^ (d-1) * (1 - U 0 x)
        rcases le_or_gt (ω x) (frequency k 0) with h | h
        · rw [(inside 0 x h).1, (inside 0 x h).2, sub_zero, mul_one]
          exact pow_le_pow_left₀ (hn x) (h.trans_eq h0) _
        · simp only [(outside 0 x h).1, (outside 0 x h).2, sub_self, mul_zero, le_refl]
      _ = k ^ (d-1) * ((∫ _x, (1 : ℝ) ∂μ) - Y 0) := by
        rw [integral_const_mul, integral_sub h1 (hU 0), high 0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub hE (le_refl (Y 0))) (pow_nonneg hk.le _)
  · intro i
    rw [← integral_sub (hL (i+1)) (hL i), high i, high (i+1),
      ← integral_sub (hU i) (hU (i+1)), ← integral_const_mul]
    apply integral_mono ((hL (i+1)).sub' (hL i))
      (((hU i).sub' (hU (i+1))).const_mul (frequency k (i+1) ^ (d-1)))
    intro x
    change L (i+1) x - L i x ≤ frequency k (i+1) ^ (d-1) * (U i x - U (i+1) x)
    rcases le_or_gt (ω x) (frequency k i) with h | h
    · have h' := inside (i+1) x (h.trans (rising i))
      simp only [h'.1, h'.2, (inside i x h).1, (inside i x h).2, sub_self, mul_zero, le_refl]
    · rw [(outside i x h).1, (outside i x h).2]
      rcases le_or_gt (ω x) (frequency k (i+1)) with g | g
      · simp only [(inside (i+1) x g).1, (inside (i+1) x g).2, sub_zero, mul_one]
        exact pow_le_pow_left₀ (hn x) g _
      · simp only [(outside (i+1) x g).1, (outside (i+1) x g).2, sub_self, mul_zero, le_refl]
  · rw [hR]
    refine tendsto_integral_of_dominated_convergence (F := L) (f := w) w
      (fun i => (hL i).aestronglyMeasurable) hi ?_ ?_
    · intro i
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (rangeL i x).1]
      exact (rangeL i x).2
    · refine Eventually.of_forall fun x => ?_
      have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually (eventually_ge_atTop (ω x / k))] with i hi'
      exact (inside i x ((div_le_iff₀ hk).mp hi')).1.symm

end MMSMPhysical.TotalAction.Realize.R05
end
