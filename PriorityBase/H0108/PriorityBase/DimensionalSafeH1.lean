import Spine.Bridges.DimensionalEnergyPath

/-! The selected trace on a physical Leray–Hopf path is the original L²
velocity, with its own weak derivatives on either Lebesgue space or the
Haar torus. The numeric constants are the registered QFA constants. -/

namespace PriorityBase.SafeH1
open AttackOnStokes.Bridges.D3_QFB.EnergyPath
open Set MeasureTheory Filter
open scoped Topology

noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
variable (M : Space d Ω) {ν : ℝ} {a : Field M} {U : ℝ → Field M}

/-- The product is a scalar energy estimate in all dimensions. Its use as
a critical smallness condition requires the relevant spatial estimate. -/
structure Trace (S : ℝ) (w : Witness M ν a U) (s : ℝ) : Prop where
  positive : 0 < s
  before : s < S ^ 6 * ‖a‖ ^ 4 / (2 * ν ^ 5)
  represents : (fun x => U s x) =ᵐ[M.μ] w.raw s
  solenoidal : weakDiv M (w.raw s)
  goodStart : good M w s
  strongRight : Tendsto U (𝓝[≥] s) (𝓝 (U s))
  product : ‖U s‖ ^ 2 * dissip M w.grad s < ν ^ 4 / S ^ 6

/-- Nonzero data on either physical domain admit a solenoidal H¹ trace
strictly inside the registered window, with the original gradient, later
energy inequality, strong right L² trace, and strict product smallness. -/
theorem exists_trace (w : Witness M ν a U) {S : ℝ} (hS : 0 < S)
    (hν : 0 < ν) (ha : a ≠ 0) : ∃ s, Trace M S w s := by
  let ε := (Real.sqrt (S ^ 3))⁻¹
  have he : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr (pow_pos hS 3))
  have hsqrt : (Real.sqrt (S ^ 3)) ^ 4 = S ^ 6 := by
    calc
      _ = ((Real.sqrt (S ^ 3)) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (pow_nonneg hS.le 3)]; ring
  have he4 : ε ^ 4 = (S ^ 6)⁻¹ := by
    simp only [ε, inv_pow, hsqrt]
  have cutoff : ‖a‖ ^ 4 / (4 * ε ^ 4 * ν ^ 5) <
      S ^ 6 * ‖a‖ ^ 4 / (2 * ν ^ 5) := by
    have eq : ‖a‖ ^ 4 / (4 * ε ^ 4 * ν ^ 5) = S ^ 6 * ‖a‖ ^ 4 / (4 * ν ^ 5) := by
      rw [he4]
      field_simp [hS.ne', hν.ne']
    rw [eq]
    apply div_lt_div_of_pos_left (mul_pos (pow_pos hS 6) (pow_pos (norm_pos_iff.mpr ha) 4))
      (by positivity)
    linarith only [pow_pos hν 5]
  obtain ⟨s, hs, hg, small⟩ := energyProductStart M hν he w cutoff
  refine ⟨s, hs.1, hs.2, w.represents s hs.1.le, w.divFree s hs.1.le, hg,
    (good_right_trace M hν hs.1.le hg).1, ?_⟩
  simpa only [mul_pow, he4, div_eq_mul_inv, mul_comm] using small

/-- The remaining time-translation statement for the complete restart is
expressed on the same path and from the selected velocity trace. -/
def FullRestart (S : ℝ) (w : Witness M ν a U) (s : ℝ) : Prop :=
  Trace M S w s ∧ Nonempty (Witness M ν (U s) (fun t => U (t + s)))

theorem exists_full_restart_of_translation (w : Witness M ν a U) {S : ℝ}
    (hS : 0 < S) (hν : 0 < ν) (ha : a ≠ 0)
    (translate : ∀ s, 0 < s → good M w s →
      Nonempty (Witness M ν (U s) (fun t => U (t + s)))) :
    ∃ s, FullRestart M S w s := by
  obtain ⟨s, h⟩ := exists_trace M w hS hν ha
  exact ⟨s, h, translate s h.positive h.goodStart⟩

#print axioms exists_trace
#print axioms exists_full_restart_of_translation

end
end PriorityBase.SafeH1
