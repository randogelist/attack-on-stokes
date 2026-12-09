import AperyZeta5.Arithmetic_uncompiled
import Mathlib.NumberTheory.Real.Irrational

/-! AZ08. Conditional root for the exact Apéry-only zeta-five family.
The result is not an unconditional proof until all named inputs are supplied. -/

namespace AperyZeta5

noncomputable section

def CofinalIntegerForms (x : ℝ) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ a b : ℤ,
    0 < |(a : ℝ) * x - (b : ℝ)| ∧
    |(a : ℝ) * x - (b : ℝ)| < 1 / (B : ℝ)

theorem irrational_of_cofinal_forms (x : ℝ) (H : CofinalIntegerForms x) :
    Irrational x := by
  change x ∉ Set.range ((↑) : ℚ → ℝ)
  rintro ⟨r, hr⟩
  obtain ⟨a, b, hpos, hsmall⟩ := H r.den (Rat.pos r)
  have hd : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast (Rat.pos r)
  have hrep : x = (r.num : ℝ) / (r.den : ℝ) := by
    simpa only [Rat.cast_def] using hr.symm
  let v : ℤ := a * r.num - b * (r.den : ℤ)
  have hv : (v : ℝ) = (r.den : ℝ) * ((a : ℝ) * x - (b : ℝ)) := by
    rw [hrep]
    dsimp [v]
    push_cast
    field_simp [hd.ne'] <;> ring
  have hvp : 0 < |(v : ℝ)| := by
    rw [hv, abs_mul, abs_of_pos hd]
    exact mul_pos hd hpos
  have hvl : |(v : ℝ)| < 1 := by
    rw [hv, abs_mul, abs_of_pos hd]
    calc
      _ < (r.den : ℝ) * (1 / (r.den : ℝ)) := mul_lt_mul_of_pos_left hsmall hd
      _ = 1 := by field_simp [hd.ne']
  have hpI : (0 : ℤ) < |v| := by exact_mod_cast hvp
  have hlI : |v| < (1 : ℤ) := by exact_mod_cast hvl
  omega

theorem cofinal_integer_forms
    (D : Decay) (V : Nonvanishing) (A : ArithmeticAdmission) :
    CofinalIntegerForms zeta5 := by
  intro B hB
  obtain ⟨η, hη, Na, hNa⟩ := A
  obtain ⟨Nd, hNd⟩ := D (η / 2) (by linarith)
  obtain ⟨Nv, hNv⟩ := V
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.log (B : ℝ) / (η / 2))
  obtain ⟨n, hn, hp⟩ := primeIndex_cofinal (Na + Nd + Nv + N0 + 1)
  have hna : Na ≤ n := by omega
  have hnd : Nd ≤ n := by omega
  have hnv : Nv ≤ n := by omega
  have hn0 : N0 ≤ n := by omega
  obtain ⟨w, hw⟩ := hNa n hna hp
  have hs : (0 : ℝ) < (w.scale : ℝ) := by exact_mod_cast w.positive
  have hraw : 0 < |raw n| := abs_pos.mpr (hNv n hnv hp)
  have hn0R : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
  have hlog : Real.log (B : ℝ) < (n : ℝ) * (η / 2) :=
    (div_lt_iff₀ (by linarith : 0 < η / 2)).mp (lt_of_lt_of_le hN0 hn0R)
  have he : -(η / 2) * (n : ℝ) < -Real.log (B : ℝ) := by nlinarith
  refine ⟨w.a, w.b, ?_, ?_⟩
  · rw [integer_error w, abs_mul, abs_of_pos hs]
    exact mul_pos hs hraw
  · rw [integer_error w, abs_mul, abs_of_pos hs]
    calc
      _ ≤ Real.exp ((gamma - η) * (n : ℝ)) *
          Real.exp (-(gamma - η / 2) * (n : ℝ)) :=
        mul_le_mul hw (hNd n hnd) (abs_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(η / 2) * (n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ < Real.exp (-Real.log (B : ℝ)) := Real.exp_lt_exp.mpr he
      _ = 1 / (B : ℝ) := by rw [Real.exp_neg, Real.exp_log hBR, one_div]

/-- Frozen conditional assembly, with exact and noncircular research inputs. -/
theorem APERY_ZETA_5
    (H : AnalyticProviders) (E : PrimeExposure) (A : ArithmeticAdmission) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  irrational_of_cofinal_forms zeta5
    (cofinal_integer_forms (decay_of_estimates H)
      (nonvanishing_of_exposure E) A)

/-- Explicit primitive-content route to the same frozen target. -/
theorem APERY_ZETA_5_of_primitive
    (H : AnalyticProviders) (E : PrimeExposure)
    (N : PrimitiveNormalization) (S : PrimitiveSavings) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  APERY_ZETA_5 H E (admission_of_primitive N S)

end

end AperyZeta5
