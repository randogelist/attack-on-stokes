import CInfSmall.Contracts

/-!
Frozen physical small-data admission

`Knu` is exactly the existing `SmallDatum` class on the concrete unit torus.
No Sobolev-membership hypothesis is silently inserted into that class.

The archived `criticalNorm` is a totalized real `tsum` definition. The
theorem `criticalNorm_eq_zero_of_not_summable` makes its exceptional case
explicit. Applying it as a genuine finite Sobolev norm on every smooth
datum additionally requires the analytic smooth-to-summability bridge;
this module neither postulates nor claims to prove that bridge.

External Lean 4.33.0 candidate. No local Lean execution.
-/

set_option autoImplicit false
set_option Elab.async true

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section
namespace CInfSmall

/-- The frozen class, with exactly the archived admission predicate. -/
def Knu (ν C3 : ℝ) : Set Field := {u0 | SmallDatum ν C3 u0}

@[simp] theorem mem_Knu_iff_smallDatum (ν C3 : ℝ) (u0 : Field) :
    u0 ∈ Knu ν C3 ↔ SmallDatum ν C3 u0 := Iff.rfl

theorem admission_denominator_pos {C3 : ℝ} (hC3 : 0 < C3) :
    0 < 8 * C3 ^ 3 := by
  positivity

/-- Division and multiplicative forms have the identical frozen scope. -/
theorem mem_Knu_iff_mul {ν C3 : ℝ} (hC3 : 0 < C3) (u0 : Field) :
    u0 ∈ Knu ν C3 ↔
      SmoothDatum u0 ∧ 8 * C3 ^ 3 * criticalNorm u0 < ν := by
  change
    (SmoothDatum u0 ∧ criticalNorm u0 < ν / (8 * C3 ^ 3)) ↔ _
  have hd : 0 < 8 * C3 ^ 3 := admission_denominator_pos hC3
  constructor
  · rintro ⟨hs, hb⟩
    refine ⟨hs, ?_⟩
    have hm := (lt_div_iff₀ hd).mp hb
    simpa [mul_comm] using hm
  · rintro ⟨hs, hb⟩
    refine ⟨hs, (lt_div_iff₀ hd).mpr ?_⟩
    simpa [mul_comm] using hb

/-- Expanded physical fields and actual Fourier-series admission. -/
theorem mem_Knu_iff_physical {ν C3 : ℝ} (hC3 : 0 < C3) (u0 : Field) :
    u0 ∈ Knu ν C3 ↔
      SmoothField u0 ∧ MeanZero u0 ∧ Solenoidal u0 ∧
        8 * C3 ^ 3 *
          Real.sqrt (∑' k : Frequency, sobolevTerm (1 / 2 : ℝ) u0 k) < ν := by
  rw [mem_Knu_iff_mul hC3]
  simp only [SmoothDatum, criticalNorm, hNorm, and_assoc]

theorem smoothDatum_of_mem_Knu {ν C3 : ℝ} {u0 : Field}
    (hu0 : u0 ∈ Knu ν C3) : SmoothDatum u0 :=
  hu0.1

theorem criticalNorm_lt_of_mem_Knu {ν C3 : ℝ} {u0 : Field}
    (hu0 : u0 ∈ Knu ν C3) : criticalNorm u0 < ν / (8 * C3 ^ 3) :=
  hu0.2

theorem viscosity_pos_of_mem_Knu {ν C3 : ℝ} {u0 : Field}
    (hC3 : 0 < C3) (hu0 : u0 ∈ Knu ν C3) : 0 < ν := by
  have hb := ((mem_Knu_iff_mul hC3 u0).mp hu0).2
  have hn : 0 ≤ 8 * C3 ^ 3 * criticalNorm u0 :=
    mul_nonneg (le_of_lt (admission_denominator_pos hC3))
      (criticalNorm_nonneg u0)
  exact lt_of_le_of_lt hn hb

/-- Exact seven-eighths margin from the unchanged factor-eight admission. -/
theorem viscosity_margin_of_mem_Knu {ν C3 : ℝ} {u0 : Field}
    (hC3 : 0 < C3) (hu0 : u0 ∈ Knu ν C3) :
    7 * ν / 8 < ν - C3 ^ 3 * criticalNorm u0 := by
  have hb := ((mem_Knu_iff_mul hC3 u0).mp hu0).2
  nlinarith [hb]

theorem viscosity_margin_pos_of_mem_Knu {ν C3 : ℝ} {u0 : Field}
    (hC3 : 0 < C3) (hu0 : u0 ∈ Knu ν C3) :
    0 < ν - C3 ^ 3 * criticalNorm u0 := by
  have hν := viscosity_pos_of_mem_Knu hC3 hu0
  have hm := viscosity_margin_of_mem_Knu hC3 hu0
  nlinarith

theorem frequency_nonneg (k : Frequency) : 0 ≤ frequency k := by
  unfold frequency
  positivity

theorem sobolevTerm_nonneg (s : ℝ) (f : Field) (k : Frequency) :
    0 ≤ sobolevTerm s f k := by
  classical
  unfold sobolevTerm
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg (frequency_nonneg k) _)
      (Finset.sum_nonneg (fun i _ => sq_nonneg ‖fourierCoeff f k i‖))

/-- Equality to the totalized Fourier sum; summability remains separate. -/
theorem criticalNorm_sq_eq_tsum (f : Field) :
    criticalNorm f ^ 2 = ∑' k : Frequency, sobolevTerm (1 / 2 : ℝ) f k := by
  unfold criticalNorm hNorm
  exact Real.sq_sqrt (tsum_nonneg (fun k => sobolevTerm_nonneg _ f k))

/-- The explicit membership predicate supplies actual summability. -/
theorem critical_terms_summable_of_hasSobolevNorm {f : Field}
    (hf : HasSobolevNorm (1 / 2 : ℝ) f) :
    Summable (sobolevTerm (1 / 2 : ℝ) f) :=
  hf.2

/-- Audit theorem: a bare totalized norm does not establish membership. -/
theorem criticalNorm_eq_zero_of_not_summable {f : Field}
    (hf : ¬ Summable (sobolevTerm (1 / 2 : ℝ) f)) :
    criticalNorm f = 0 := by
  unfold criticalNorm hNorm
  rw [tsum_eq_zero_of_not_summable hf]
  exact Real.sqrt_zero

@[simp] theorem fourierCoeff_zero (k : Frequency) (i : Fin 3) :
    fourierCoeff (0 : Field) k i = 0 := by
  simp [fourierCoeff, UnitAddTorus.mFourierCoeff]

@[simp] theorem sobolevTerm_zero (s : ℝ) (k : Frequency) :
    sobolevTerm s (0 : Field) k = 0 := by
  classical
  simp [sobolevTerm]

@[simp] theorem hNorm_zero (s : ℝ) : hNorm s (0 : Field) = 0 := by
  simp [hNorm]

@[simp] theorem criticalNorm_zero : criticalNorm (0 : Field) = 0 := by
  simp [criticalNorm]

/-- Unlike a bare `tsum` calculation, this proves zero's norm membership. -/
theorem hasSobolevNorm_zero (s : ℝ) : HasSobolevNorm s (0 : Field) := by
  refine ⟨MeasureTheory.MemLp.zero, ?_⟩
  have hz : sobolevTerm s (0 : Field) = (fun _ : Frequency => (0 : ℝ)) := by
    funext k
    exact sobolevTerm_zero s k
  rw [hz]
  exact summable_zero

theorem smoothDatum_zero : SmoothDatum (0 : Field) := by
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ ⊤ (fun _ : Vec => (0 : Vec))
    exact contDiff_const
  · simp [MeanZero]
  · simp [Solenoidal, divergence, «partial»]

theorem zero_mem_Knu {ν C3 : ℝ} (hν : 0 < ν) (hC3 : 0 < C3) :
    (0 : Field) ∈ Knu ν C3 := by
  apply (mem_Knu_iff_mul hC3 (0 : Field)).mpr
  refine ⟨smoothDatum_zero, ?_⟩
  simpa using hν

theorem Knu_nonempty {ν C3 : ℝ} (hν : 0 < ν) (hC3 : 0 < C3) :
    (Knu ν C3).Nonempty :=
  ⟨0, zero_mem_Knu hν hC3⟩

end CInfSmall
end
