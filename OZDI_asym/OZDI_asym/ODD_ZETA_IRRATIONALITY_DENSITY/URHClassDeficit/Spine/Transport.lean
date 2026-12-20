import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHClassDeficit.Spine.RelativeProduct

/-!
# Transport through the completed relative product

A presentation of the archimedean factor on the convergence half-plane
suffices. Clearing that factor gives an entire relative function. Multiplying
by a base continuation constructs an upper continuation even at common
zeros. The strip zero formula precedes any weighted estimate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.ClassDeficit.RelativeCompletion

open NumberField TheEndOfRH LanglandsAssembly
open WX02.ClassTest

variable {H T : Type} [Field H] [NumberField H] [Field T] [NumberField T]
variable (D : RelativeCompletion H T) (G : GammaData)
variable (shifts : ∀ i, 0 ≤ (G.shift i).re)
variable (arch : ∀ s : ℂ, 1 < s.re → D.arch s = exponential G s * gammaProd G s)

def finiteValue : ℂ → ℂ := cleared (fun z => D.value (z + 1/2)) G

theorem finite_entire : Differentiable ℂ (D.finiteValue G) := by
  have hw : Differentiable ℂ (fun z => D.value (z + 1/2)) :=
    D.entire.comp (differentiable_id.add_const (1/2 : ℂ))
  exact cleared_entire hw G

include shifts arch in
theorem finite_right (s : ℂ) (hs : 1 < s.re) :
    D.finiteValue G s = dedekindZeta H s / dedekindZeta T s := by
  have hn := gammaProd_ne_zero shifts (zero_lt_one.trans hs)
  have he : exponential G s ≠ 0 := Complex.exp_ne_zero _
  simp only [finiteValue, cleared, sub_add_cancel]
  rw [D.right s hs, arch s hs, mul_right_comm (exponential G s) (gammaProd G s),
    mul_inv_cancel_right₀ hn, mul_comm (exponential G s), mul_div_cancel_right₀ _ he]

include shifts in
theorem finite_zero_iff (s : ℂ) (hs : 0 < s.re) :
    D.finiteValue G s = 0 ↔ D.value s = 0 := by
  simp only [finiteValue, cleared, sub_add_cancel]
  constructor
  · intro hz
    by_contra hn
    exact (div_ne_zero (mul_ne_zero hn (inv_ne_zero (gammaProd_ne_zero shifts hs)))
      (Complex.exp_ne_zero _)) hz
  · intro hz
    rw [hz, zero_mul, zero_div]

/-- At Re s > 1 the base zeta is an exponential. No cancellation at a
zero is used to continue the upper function. -/
def upper (sh : ∀ i, 0 ≤ (G.shift i).re)
    (ha : ∀ s : ℂ, 1 < s.re → D.arch s = exponential G s * gammaProd G s)
    (A : DedekindContinuation T) : DedekindContinuation H where
  value := fun s => D.finiteValue G s * A.value s
  holomorphic := (D.finite_entire G).differentiableOn.mul A.holomorphic
  euler_agreement := by
    intro s hs
    change D.finiteValue G s * A.value s = dedekindZeta H s
    have hn : dedekindZeta T s ≠ 0 := by
      rw [((WX03.Descent.row_log T).right s hs).2]
      exact Complex.exp_ne_zero _
    rw [D.finite_right G sh ha s hs, A.euler_agreement s hs, div_mul_cancel₀ _ hn]

include shifts arch in
theorem product_off_pole (A : DedekindContinuation T) (B : DedekindContinuation H)
    (s : ℂ) (hs : s ≠ 1) :
    B.value s = D.finiteValue G s * A.value s :=
  B.eqOn_punctured (D.upper G shifts arch A) (show s ∈ ({1}ᶜ : Set ℂ) from hs)

include shifts arch in
theorem upper_zero_iff (A : DedekindContinuation T) (B : DedekindContinuation H)
    (s : ℂ) (hs : InCriticalStrip s) :
    B.value s = 0 ↔ D.value s = 0 ∨ A.value s = 0 := by
  rw [D.product_off_pole G shifts arch A B s (strip_avoids_pole hs),
    mul_eq_zero, D.finite_zero_iff G shifts s hs.1]

include shifts arch in
theorem field (base : DedekindFieldRH T)
    (h : WX06.WeightedLower (Infrastructure.fieldError H - Infrastructure.fieldError T)) :
    DedekindFieldRH H := by
  obtain ⟨A⟩ := base.1
  let B := D.upper G shifts arch A
  refine DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION B ?_
  intro s hs hz
  rcases (D.upper_zero_iff G shifts arch A B s hs).mp hz with rel | old
  · exact D.line h s rel
  · exact base.2 A s hs old

include shifts arch in
theorem base_field (A : DedekindContinuation T) (top : DedekindFieldRH H) :
    DedekindFieldRH T := by
  obtain ⟨B⟩ := top.1
  refine DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION A ?_
  intro s hs hz
  exact top.2 B s hs ((D.upper_zero_iff G shifts arch A B s hs).mpr (Or.inr hz))

include shifts arch in
theorem field_iff (A : DedekindContinuation T)
    (h : WX06.WeightedLower (Infrastructure.fieldError H - Infrastructure.fieldError T)) :
    DedekindFieldRH H ↔ DedekindFieldRH T :=
  ⟨D.base_field G shifts arch A, fun base => D.field G shifts arch base h⟩

#print axioms upper
#print axioms product_off_pole
#print axioms upper_zero_iff
#print axioms field
#print axioms base_field
#print axioms field_iff

end Secondgen.Admission.OddURH.ClassDeficit.RelativeCompletion

end
