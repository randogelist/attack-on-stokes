import MMSMPhysical.TotalAction.Realize.main
import MMSMPhysical.TotalAction.Transport.Spine.Trace

/-! Native ingredients of BX37. These statements use the fixed PW fronts
on compact subintervals of their lifetimes, without an Inputs premise. -/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open Set Filter Topology
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05
open Native CXCore

section Whole
open ModifiedNSE.Euclidean
variable {d : ℕ}

/-- The angular measure and the inverse-volume factor are the native
ones. The endpoint b belongs to the lower piece. -/
def above (b : ℝ) (c : ModifiedNSE.Euclidean.Spectrum d) : ℝ≥0∞ :=
  ENNReal.ofReal (inverseVolumeFactor d) *
    ∫⁻ ξ : Space d, if b < ‖ξ‖ then ENNReal.ofReal (‖ξ‖ ^ (d-1)) *
      ∑ i : Fin d, ENNReal.ofReal (‖c ξ i‖ ^ 2) else 0

theorem above_le (b : ℝ) (hb : 0 ≤ b) (c : ModifiedNSE.Euclidean.Spectrum d) :
    ENNReal.ofReal b * above b c ≤ spectralMoment (d-1+1) c := by
  unfold above spectralMoment
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ bot_le
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono ?_)
  intro ξ
  let massξ := ∑ i : Fin d, ENNReal.ofReal (‖c ξ i‖ ^ 2)
  change ENNReal.ofReal b *
      (if b < ‖ξ‖ then ENNReal.ofReal (‖ξ‖ ^ (d-1)) * massξ else 0) ≤
    ENNReal.ofReal (‖ξ‖ ^ (d-1+1)) * massξ
  by_cases h : b < ‖ξ‖
  · rw [if_pos h, ← mul_assoc, ← ENNReal.ofReal_mul hb, pow_succ ‖ξ‖ (d-1)]
    have hw : b * ‖ξ‖ ^ (d-1) ≤ ‖ξ‖ ^ (d-1) * ‖ξ‖ := by
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left h.le (pow_nonneg (norm_nonneg ξ) _)
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hw) bot_le
  · rw [if_neg h, mul_zero]
    exact bot_le

variable (i : MMSM.Case) (ν : MMSM.RealViscosity)

/-- Uniform O(1/b) error from a single higher native Sobolev window.
The existence of a compact interval does not require global lifetime. -/
theorem whole_uniform (a : Data (i.1, .wholeSpace)) (T : ℝ) (ht : 0 ≤ T)
    (hl : ENNReal.ofReal T < duration (i.1, .wholeSpace) ν a) :
    let F := pw.nativeFlows (i.1, .wholeSpace) ν
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∃ h : FiniteSlice (F.velocity a t),
      ∀ b : ℝ, 1 ≤ b → (above b (angularFourier (F.velocity a t) h)).toReal * b ≤ C := by
  let F := pw.nativeFlows (i.1, .wholeSpace) ν
  have he := (F.front a).1.toEvolution
  obtain ⟨K,hK,hw⟩ := he.sobolev_windows (i.1.val-1+1) T ht hl
  refine ⟨K.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t h
  have hf := he.finite_slices t ⟨h.1, (ENNReal.ofReal_le_ofReal h.2).trans_lt hl⟩
  have hu : spectralMoment (i.1.val-1+1) (angularFourier (F.velocity a t) hf) ≤ K := by
    simpa [fieldMoment, hf] using hw t h
  refine ⟨hf, ?_⟩
  intro b hb
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hle := ENNReal.toReal_mono hK.ne ((above_le b hb' _).trans hu)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb', mul_comm b] at hle

/-- Only the identification of the bounded multiplier's residual with
the angular high tail is supplied by the caller. -/
theorem whole_approximation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : Data (i.1, .wholeSpace)) (T : ℝ) (ht : 0 ≤ T)
    (hl : ENNReal.ofReal T < duration (i.1, .wholeSpace) ν a) (u : ℝ → H)
    (cut : ∀ b : ℝ, 1 ≤ b → ∃ P : H →L[ℝ] H, ∀ t ∈ Icc (0 : ℝ) T,
      ∀ h : FiniteSlice ((pw.nativeFlows (i.1, .wholeSpace) ν).velocity a t),
      |chargeAt (i.1, .wholeSpace) ν a t - ‖P (u t)‖ ^ 2| =
        (above b (angularFourier ((pw.nativeFlows (i.1, .wholeSpace) ν).velocity a t) h)).toReal) :
    Approximation u (chargeAt (i.1, .wholeSpace) ν a) T := by
  obtain ⟨C,hC,h⟩ := whole_uniform i ν a T ht hl
  refine ⟨C, hC, ?_⟩
  intro b hb
  obtain ⟨P,hP⟩ := cut b hb
  refine ⟨P, ?_⟩
  intro t hs
  obtain ⟨hf,hh⟩ := h t hs
  rw [hP t hs hf]
  exact hh b hb

end Whole

section Torus
open ModifiedNSE
variable (i : MMSM.Case) (ν : MMSM.RealViscosity)

/-- Regularity, the equation, and both constraints hold on the CLOSED
observation interval by using a slightly larger classical window. -/
theorem torus_window (a : Data (i.1, .torus)) (T U : ℝ) (ht : 0 ≤ T) (hu : T < U)
    (hl : ENNReal.ofReal U < duration (i.1, .torus) ν a) :
    let F := pw.nativeFlows (i.1, .torus) ν
    Periodic.ClassicalOn ν.val (periodicInput (d := i.1.val) a) (F.velocity a) (F.pressure a) U ∧
      ∀ t ∈ Icc (0 : ℝ) T, Periodic.EquationAt ν.val (F.velocity a) (F.pressure a) t ∧
        (∀ x, Periodic.divergence (F.velocity a t) x = 0) ∧ (∫ x, F.velocity a t x) = 0 := by
  let F := pw.nativeFlows (i.1, .torus) ν
  have hc := (F.front a).1.classical U (ht.trans_lt hu) hl
  refine ⟨hc, ?_⟩
  intro t h
  have h' : t ∈ Ico (0 : ℝ) U := ⟨h.1,h.2.trans_lt hu⟩
  exact ⟨hc.equation t h', hc.solenoidal t h', hc.mean_zero t h'⟩

/-- All finite subsets, without a prior choice of enumeration. -/
theorem torus_sum (a : Data (i.1, .torus)) (t : ℝ) (ht : 0 ≤ t)
    (hl : ENNReal.ofReal t < duration (i.1, .torus) ν a) :
    let v := (pw.nativeFlows (i.1, .torus) ν).velocity a t
    HasSum (fun k : Mode i.1.val => if k = 0 then (0 : ℝ) else
      ∑ j : Fin i.1.val, frequencyWeight k * Complex.normSq (Physical.coeff v k j))
      (chargeAt (i.1, .torus) ν a t) := by
  classical
  let v := (pw.nativeFlows (i.1, .torus) ν).velocity a t
  let g := fun k : Mode i.1.val =>
    ∑ j : Fin i.1.val, frequencyWeight k * Complex.normSq (Physical.coeff v k j)
  let f := fun k => if k = 0 then (0 : ℝ) else g k
  have hn (k : Mode i.1.val) : 0 ≤ f k := by
    unfold f
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ =>
        mul_nonneg (frequencyWeight_nonneg k) (Complex.normSq_nonneg _)
  have he (s : Finset (Mode i.1.val)) :
      (∑ k ∈ s, f k) = spectralSquare (s.erase 0) (Physical.coeff v) := by
    have hz : f 0 = 0 := by simp [f]
    calc
      _ = ∑ k ∈ s.erase 0, f k := by
        by_cases h : 0 ∈ s
        · simpa only [hz, add_zero] using (Finset.sum_erase_add s f h).symm
        · rw [Finset.erase_eq_of_notMem h]
      _ = _ := Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_erase.mp hk).1
  have hf : Physical.charge v < ⊤ := (active_charge (i.1, .torus) ν a t ht hl).1
  have lim : Tendsto (fun s : Finset (Mode i.1.val) => ENNReal.ofReal (∑ k ∈ s, f k))
      atTop (𝓝 (Physical.charge v)) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      unfold Physical.charge at hb
      obtain ⟨s,hs⟩ := lt_iSup_iff.mp hb
      filter_upwards [eventually_ge_atTop s] with z hz
      rw [← he s] at hs
      exact hs.trans_le (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
        hz (fun k _ _ => hn k)))
    · intro b hb
      refine Eventually.of_forall fun s => ?_
      rw [he]
      exact (Physical.partial_charge_le v s).trans_lt hb
  change Tendsto (fun s : Finset (Mode i.1.val) => ∑ k ∈ s, f k) atTop
    (𝓝 (Physical.charge v).toReal)
  apply ((ENNReal.tendsto_toReal hf.ne).comp lim).congr'
  exact Eventually.of_forall fun s => ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => hn k)

end Torus
end MMSMPhysical.TotalAction.Realize.R05
end
