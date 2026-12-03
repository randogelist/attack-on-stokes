import Spine.Bridges.GraphPhaseRegularity
import Spine.Bridges.CriticalMetric
import Spine.Bridges.StokesEvaluation

namespace AttackOnStokes.Bridges.CriticalSmoothingTrace
open MeasureTheory Set FourierTrace StokesSpectrum CriticalMetric
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}

/-- A physical frequency moment of the unitary trace coordinates. The moment
uses the actual radius (Euclidean wavenumber or mean-zero lattice radius). -/
def moment (W : Radius M) (j : ℕ) (u : H M) :=
  MemLp (fun ξ => (W.ρ ξ)^j • u.1 ξ) 2 M.μ

/-- The embedding from the high graph coordinate to the trace gains one
full spatial derivative. This also covers the inhomogeneous low frequencies. -/
theorem gain (W : Radius M) (j : ℕ) (u : H M) (h : moment W j u) :
    moment W (j+1) (J M u) := by
  let g := fun ξ => W.ρ ξ * (Real.sqrt (M.m ξ))⁻¹
  have gm : MemLp g ∞ M.μ := memLp_top_of_bound
    ((W.meas.mul M.meas.sqrt.inv).aestronglyMeasurable) 1 (.of_forall fun ξ => by
      have hp := Real.sqrt_pos.mpr (zero_lt_one.trans_le (M.one_le ξ))
      rw [Real.norm_of_nonneg (mul_nonneg (W.nonneg _) (inv_nonneg.mpr hp.le))]
      exact (mul_le_mul_of_nonneg_right (W.bound ξ) (inv_nonneg.mpr hp.le)).trans
        (le_of_eq (mul_inv_cancel₀ hp.ne')))
  have hh : MemLp (fun ξ => g ξ • ((W.ρ ξ)^j • u.1 ξ)) 2 M.μ := MemLp.smul h gm
  apply hh.ae_eq
  filter_upwards [multiplier_ae M (lower M) u] with ξ he
  change _ = (W.ρ ξ)^(j+1) • ((J M u).1 ξ)
  rw [he,smul_smul,smul_smul]
  dsimp only [g,lower]
  rw [pow_succ]
  congr 1
  ring

/-- At almost every actual time of an arbitrary graph trajectory, spatial
moments of its high coordinate imply the next moment of its continuous
trace. The same exceptional set serves all integer orders. -/
theorem trace_gain (W : Radius M) {T : ℝ} (hT : 0 < T)
    (x : StokesEvaluation.X (scale M) T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ j, moment W j (x.1.2.1 t) →
      moment W (j+1) (StokesEvaluation.trace (scale M) hT x t) := by
  filter_upwards [StokesEvaluation.trace_ae (scale M) hT x] with t he j hj
  rw [he]; exact gain W j (x.1.2.1 t) hj

/-- Every open subinterval of a nonlinear graph solution's window contains
a time at which its actual velocity trace has a finite full first moment.
No differentiability of the graph hit or its data is used. -/
theorem one_order_slice (W : Radius M) {T a b : ℝ} (hT : 0 < T)
    (x : StokesEvaluation.X (scale M) T) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∃ t ∈ Ioo a b, moment W 1 (StokesEvaluation.trace (scale M) hT x t) := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
  · rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  · have sub : Ioo a b ⊆ Icc 0 T := fun _ h => ⟨ha.trans h.1.le, h.2.le.trans hb⟩
    filter_upwards [(ae_mono (Measure.restrict_mono sub le_rfl)) (trace_gain W hT x)] with t ht
    apply ht 0
    simpa [moment] using (Lp.memLp (x.1.2.1 t).1)


/-- Raw high modes defined at every time from the actual continuous trace, including
times where the high coordinate has only an almost-everywhere representative. -/
def modes (u : H M) (ξ : Ω) : Velocity d := Real.sqrt (M.m ξ) • u.val ξ

private theorem modes_embed (a : H M) : modes (J M a) =ᵐ[M.μ] a.val := by
  filter_upwards [multiplier_ae M (lower M) a] with ξ h
  calc
    modes (J M a) ξ = Real.sqrt (M.m ξ) • ((Real.sqrt (M.m ξ))⁻¹ • a.val ξ) :=
      congrArg (fun v : Velocity d => Real.sqrt (M.m ξ) • v) h
    _ = a.val ξ := by rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr
      (zero_lt_one.trans_le (M.one_le ξ))).ne',one_smul]

/-- At almost every time these modes recover the given high graph coordinate. -/
theorem modes_ae {T : ℝ} (hT : 0 < T) (x : StokesEvaluation.X (scale M) T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      modes (StokesEvaluation.trace (scale M) hT x t) =ᵐ[M.μ] (x.1.2.1 t).val := by
  filter_upwards [StokesEvaluation.trace_ae (scale M) hT x] with t ht
  rw [ht]
  exact modes_embed (x.1.2.1 t)

/-- The measured real generator of a coordinate translation. -/
structure Direction (W : Radius M) where
  q : Ω → ℝ
  meas : Measurable q
  odd : ∀ ξ, q (M.reflect ξ) = -q ξ
  bound : ∀ ξ, |q ξ| ≤ W.ρ ξ

/-- The all-times data implication in the physical restart bootstrap. The hypothesis
only measures high modes. The conclusion differentiates the actual datum orbit in
the strong solenoidal norm. -/
theorem dataOrder {W : Radius M} (D : Direction W) (u : H M) (j : ℕ)
    (hm : MemLp (fun ξ => W.ρ ξ ^ j • modes u ξ) 2 M.μ) :
    ContDiff ℝ (j+1 : ℕ) (GraphPhaseRegularity.translate M D.q D.meas D.odd u) := by
  apply GraphPhaseRegularity.translate_contDiff
  apply hm.norm.mono' ((D.meas.pow_const (j+1)).aestronglyMeasurable.smul (Lp.memLp u.val).1)
  apply Filter.Eventually.of_forall
  intro ξ
  change ‖D.q ξ ^ (j+1) • u.val ξ‖ ≤ ‖W.ρ ξ ^ j • (Real.sqrt (M.m ξ) • u.val ξ)‖
  rw [norm_smul,norm_smul,norm_smul,norm_pow,norm_pow,
    Real.norm_eq_abs (D.q ξ),Real.norm_of_nonneg (W.nonneg ξ),
    Real.norm_of_nonneg (Real.sqrt_nonneg _),pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (D.bound ξ) j)
      ((D.bound ξ).trans (W.bound ξ)) (abs_nonneg _) (pow_nonneg (W.nonneg ξ) _))
    (norm_nonneg _)

/-- Euclidean wavenumbers in the unitary Fourier convention. -/
def euclideanDirection (i : Fin d) : Direction (physical (euclidean d) true) where
  q ξ := 2*Real.pi*ξ i
  meas := by fun_prop
  odd ξ := by simp [euclidean]
  bound ξ := by
    have hc : |ξ i| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at hsq
    apply Real.le_sqrt_of_sq_le
    change |2*Real.pi*ξ i|^2 ≤ (1+4*Real.pi^2*‖ξ‖^2)-1
    rw [sq_abs,mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (2*Real.pi))]

/-- Mean-zero periodic wavenumbers for both native choices of Sobolev weight. -/
def periodicDirection (homogeneous : Bool) (i : Fin d) :
    Direction (physical (periodic d homogeneous) (!homogeneous)) where
  q ξ := 2*Real.pi*(ξ.val i : ℝ)
  meas := measurable_of_countable _
  odd ξ := by simp [periodic]
  bound ξ := by
    have hs := Finset.single_le_sum (f:=fun a : Fin d => (ξ.val a : ℝ)^2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i)
    apply Real.le_sqrt_of_sq_le
    have le := mul_le_mul_of_nonneg_left hs (sq_nonneg (2*Real.pi))
    rw [sq_abs,mul_pow]
    cases homogeneous <;>
      change _ ≤ (if _ then (0:ℝ) else 1) + latticeEigen ξ - (if _ then (1:ℝ) else 0) <;>
      simp [latticeEigen] <;> nlinarith

/-- Each open subinterval contains an actual restart datum whose translations in
every physical coordinate are continuously differentiable in the solenoidal norm. -/
theorem translated_slice (W : Radius M) {T a b : ℝ} (hT : 0 < T)
    (x : StokesEvaluation.X (scale M) T) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∃ t ∈ Ioo a b, ∀ D : Direction W, ContDiff ℝ 1
      (GraphPhaseRegularity.translate M D.q D.meas D.odd
        (StokesEvaluation.trace (scale M) hT x t)) := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
  · rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  · have sub : Ioo a b ⊆ Icc 0 T := fun _ h => ⟨ha.trans h.1.le, h.2.le.trans hb⟩
    filter_upwards [(ae_mono (Measure.restrict_mono sub le_rfl)) (modes_ae hT x)] with t ht D
    apply dataOrder D _ 0
    simpa only [pow_zero,one_smul] using (memLp_congr_ae ht).mpr (Lp.memLp (x.1.2.1 t).val)

#print axioms translated_slice
#print axioms modes_ae
#print axioms dataOrder
#print axioms trace_gain
#print axioms one_order_slice

end
end AttackOnStokes.Bridges.CriticalSmoothingTrace
