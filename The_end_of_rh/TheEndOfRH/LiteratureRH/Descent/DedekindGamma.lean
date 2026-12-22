import TheEndOfRH.LiteratureRH.Descent.DedekindReflection
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Analytic.Order

/-! The inverse archimedean factors of the number field are entire.
Their zero at the origin cancels the reflected pole. Only the functional
equation itself, the meromorphic representative and the half-strip test
remain inputs to the field construction. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindGamma
open Filter NumberField NumberField.InfinitePlace DedekindReflection DedekindEdge
open scoped Topology

variable (K : Type) [Field K] [NumberField K]

def inverseGamma (s : ℂ) : ℂ :=
  (Complex.Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Complex.Gammaℂ s)⁻¹ ^ nrComplexPlaces K

theorem entire : Differentiable ℂ (inverseGamma K) :=
  (Complex.differentiable_Gammaℝ_inv.pow _).mul (Complex.differentiable_Gammaℂ_inv.pow _)

theorem at_zero : inverseGamma K 0 = 0 := by
  have hp : 0 < nrRealPlaces K + nrComplexPlaces K := by
    rw [← card_eq_nrRealPlaces_add_nrComplexPlaces]
    exact Fintype.card_pos
  have hr : Complex.Gammaℝ 0 = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  have hc : Complex.Gammaℂ 0 = 0 := by rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, hr, zero_mul]
  rw [inverseGamma, hr, hc, inv_zero, ← pow_add, zero_pow hp.ne']

theorem nonzero {s : ℂ} (hs : 0 < s.re) : inverseGamma K s ≠ 0 := by
  have hr := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hc : Complex.Gammaℂ s ≠ 0 := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero hr (Complex.Gammaℝ_ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.one_re]; linarith))
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hr)) (pow_ne_zero _ (inv_ne_zero hc))

def scale (s : ℂ) : ℂ :=
  Complex.exp ((Real.log |(discr K : ℝ)| : ℂ) * (1 / 2 - s))

def ratio (s : ℂ) : ℂ := scale K s * inverseGamma K s / inverseGamma K (DedekindReflection.flip s)

theorem regular {s : ℂ} (hs : s.re < 1 / 2) : AnalyticAt ℂ (ratio K) s := by
  have h : 0 < (DedekindReflection.flip s).re := by simp only [DedekindReflection.flip, Complex.sub_re, Complex.one_re]; linarith
  have ha (z : ℂ) : AnalyticAt ℂ (inverseGamma K) z := (entire K).analyticAt z
  have hb : AnalyticAt ℂ (scale K) s := by unfold scale; fun_prop
  have hf : AnalyticAt ℂ DedekindReflection.flip s := by unfold DedekindReflection.flip; fun_prop
  exact (hb.mul (ha s)).div ((ha (DedekindReflection.flip s)).comp hf) (nonzero K h)

theorem factor {s : ℂ} (hs : s.re < 1 / 2) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w s ∧ ∀ᶠ z in 𝓝 s, ratio K z = z * w z := by
  by_cases hz : s = 0
  · subst s
    obtain ⟨w, hw, he⟩ := (regular K hs).exists_eq_sum_add_pow_mul 1
    have h0 : ratio K 0 = 0 := by simp [ratio, at_zero]
    refine ⟨w, hw, Filter.Eventually.of_forall fun z => ?_⟩
    simpa [h0, smul_eq_mul] using he z
  · refine ⟨fun z => ratio K z / z, (regular K hs).div analyticAt_id hz, ?_⟩
    filter_upwards [eventually_ne_nhds hz] with z h
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ h]

/-- Cleared form of the standard completed Dedekind functional equation,
required only on punctured germs to the left of the central line. -/
def Equation (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, s.re < 1 / 2 → ∀ᶠ z in 𝓝[≠] s,
    f z * inverseGamma K (DedekindReflection.flip z) = scale K z * inverseGamma K z * f (DedekindReflection.flip z)

variable {K} {f : ℂ → ℂ}

theorem reflects (eq : Equation K f) : Reflects f := by
  intro s hs
  obtain ⟨w, hw, he⟩ := factor K hs
  refine ⟨w, hw, ?_⟩
  have hb : ∀ᶠ z in 𝓝 s, z.re < 1 / 2 :=
    (Complex.continuous_re.tendsto s).eventually (gt_mem_nhds hs)
  filter_upwards [eq s hs, he.filter_mono nhdsWithin_le_nhds,
    hb.filter_mono nhdsWithin_le_nhds] with z h hz hlt
  have hn : inverseGamma K (DedekindReflection.flip z) ≠ 0 :=
    nonzero K (by simp only [DedekindReflection.flip, Complex.sub_re, Complex.one_re]; linarith)
  change f z = w z * (z * f (DedekindReflection.flip z))
  calc
    f z = ratio K z * f (DedekindReflection.flip z) := by
      rw [ratio, div_mul_eq_mul_div, eq_div_iff hn]
      exact h
    _ = _ := by rw [hz]; ring

def continuation (e : Agrees K f) (hm : ∀ s, MeromorphicAt f s)
    (eq : Equation K f) (hh : Half f) : DedekindContinuation K :=
  DedekindReflection.continuation e hm (reflects eq) hh

#print axioms entire
#print axioms at_zero
#print axioms factor
#print axioms reflects
#print axioms continuation
end TheEndOfRH.LiteratureRH.Descent.DedekindGamma
