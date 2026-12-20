import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandConductor
import AHVRCharacterReflection
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Primitive characters with arbitrary imaginary shift

The functional equation and conjugation supply reflection. Applying
reflection twice at the Euler anchor 2 determines the norm of the
phase. The only zero-free region used for the strip is Re s ≥ 1.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Primitive

open LanglandsAssembly TheEndOfRH LanglandsAssembly.AHVRPNTSharpCutoff

section

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- The WX-01 copy uses exactly the same entire normalization. -/
theorem normalization : completion χ = AHVR.Character.completion χ := by
  funext s
  by_cases hχ : χ = 1
  · simp only [completion, AHVR.Character.completion, if_pos hχ]
    rfl
  · simp only [completion, AHVR.Character.completion, if_neg hχ]

theorem reflect (hp : χ.IsPrimitive) (s : ℂ) :
    completion χ (1 - star s) = χ.rootNumber * star (completion χ s) := by
  rw [normalization, AHVR.Character.completion_one_sub χ hp,
    AHVR.Character.completion_inverse_eq_conjugate χ]
  simp only [Function.comp_apply, Complex.star_def, Complex.conj_conj]

theorem phase (hp : χ.IsPrimitive) : ‖χ.rootNumber‖ = 1 := by
  have he (s : ℂ) :
      ‖completion χ (1 - star s)‖ = ‖χ.rootNumber‖ * ‖completion χ s‖ := by
    rw [reflect χ hp, norm_mul, norm_star]
  have hi := he (1 - star (2 : ℂ))
  have hs : 1 - star (1 - star (2 : ℂ)) = 2 := by simp
  rw [hs, he 2, ← mul_assoc] at hi
  have h2 := AHVRPNTStandardCompletionBridge.completion_two_ne_zero χ
  have hu : ‖χ.rootNumber‖ * ‖χ.rootNumber‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr h2) (hi.symm.trans (one_mul _).symm)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [sq, hu, one_pow])

theorem lt_one {s : ℂ} (hz : completion χ s = 0) : s.re < 1 := by
  classical
  by_cases hχ : χ = 1
  · simp only [completion, if_pos hχ] at hz
    exact (OverflowResidueRH.entireRiemannXi_zero_re_mem_Ioo hz).2
  · simp only [completion, if_neg hχ] at hz
    have hu : (N : ℂ)^(s/2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (N : ℂ)))
    apply lt_of_not_ge
    intro hs
    have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
    apply DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl h0),
      (mul_eq_zero.mp hz).resolve_left hu, zero_div]

theorem strip (hp : χ.IsPrimitive) {s : ℂ} (hz : completion χ s = 0) :
    InCriticalStrip s := by
  have hr : completion χ (1 - star s) = 0 := by rw [reflect χ hp, hz, star_zero, mul_zero]
  have hl := lt_one χ hr
  simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re] at hl
  exact ⟨by linarith only [hl], lt_one χ hz⟩

def factor (s : ℂ) : ℂ := by
  classical
  exact if χ = 1 then Xi.factor s
    else (N : ℂ)^(s/2) * DirichletCharacter.gammaFactor χ s

theorem product (hp : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re) :
    factor χ s ≠ 0 ∧ completion χ s = factor χ s * χ.LFunction s := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have hn := (DirichletCharacter.isPrimitive_def _).mp hp
    rw [DirichletCharacter.conductor_one] at hn
    subst N
    simp only [factor, completion, DirichletCharacter.LFunction_modOne_eq]
    exact ⟨Xi.object.unit s hs, Xi.object.product s hs⟩
  have hg : DirichletCharacter.gammaFactor χ s ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs)
    · rw [ho.gammaFactor_def]
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.add_re, Complex.one_re]
      linarith only [hs]
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hv := (eq_div_iff hg).mp
    (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl h0))
  simp only [factor, completion, if_neg hχ]
  refine ⟨mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (N : ℂ)))) hg, ?_⟩
  rw [← hv]
  ring

end

variable (d : PrimitiveDirichletFactor) (t : ℝ)

def twist : WX01.DirichletTwist := ⟨d.modulus, d.nonzero, d.character, t⟩

theorem twist_strip {s : ℂ} (hz : WX01.twistedCompletion d t s = 0) :
    InCriticalStrip s := by
  let _ : NeZero d.modulus := d.nonzero
  have h := strip d.character d.primitive (s := WX01.twistPoint t s) hz
  simpa [InCriticalStrip, WX01.twistPoint] using h

theorem twist_equation (s : ℂ) :
    let _ : NeZero d.modulus := d.nonzero
    WX01.twistedCompletion d t (1 - star s) =
      d.character.rootNumber * star (WX01.twistedCompletion d t s) := by
  let _ : NeZero d.modulus := d.nonzero
  have he : WX01.twistPoint t (1 - star s) = 1 - star (WX01.twistPoint t s) := by
    simp [WX01.twistPoint, Complex.star_def]
    ring
  change completion d.character (WX01.twistPoint t (1 - star s)) =
    d.character.rootNumber * star (completion d.character (WX01.twistPoint t s))
  rw [he]
  exact reflect d.character d.primitive _

def object : Completed (WX01.twistedPrimitiveMarks.nontrivialZero (d,t)) := by
  let _ : NeZero d.modulus := d.nonzero
  have ht (s : ℂ) (hs : 1 < s.re) : 1 < (WX01.twistPoint t s).re := by
    simpa [WX01.twistPoint] using hs
  exact
    { value := WX01.twistedCompletion d t
      entire := WX01.twistedCompletion_entire d t
      factor := fun s => factor d.character (WX01.twistPoint t s)
      unit := fun s hs => (product d.character d.primitive _ (ht s hs)).1
      finitePart := (twist d t).value
      coeff := (twist d t).logCoeff
      support := fun n hn => by
        by_contra h
        exact hn ((twist d t).linear.support n h)
      expansion := (twist d t).expansion
      product := fun s hs => (product d.character d.primitive _ (ht s hs)).2
      equation := ⟨d.character.rootNumber, phase d.character d.primitive, twist_equation d t⟩
      marks := fun _ => ⟨fun h => h.2, fun h => ⟨twist_strip d t h, h⟩⟩ }

theorem order : (object d t).OrderBound :=
  Envelope.order _ (Envelope.twist d t)

def readout : AxisReadout (WX01.twistedPrimitiveMarks.nontrivialZero (d,t)) oddAnchor
    (object d t).slope (arithmetic (object d t).data.stat) :=
  (object d t).model (order d t)

end Primitive

end Secondgen.Admission.OddURH.GrandReadout

end
