import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.Spine.Balance
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Capture
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClearing
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03FieldLog
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassGamma

/-!
# Literal field inputs from the cyclotomic and Euler-log infrastructure

A cyclotomic embedding supplies the actual continuation and its strip line law.
Outside this sector the Euler logarithm, prime-power support and reciprocal
gamma calculation come from the project. The analytic completion and its
Grand test are explicit inputs. Neither construction uses selected family data.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.Infrastructure

open NumberField TheEndOfRH LanglandsAssembly
open WX02.ClassTest
open Filter
open scoped Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

section EmbeddedFields

attribute [local instance] WX03.Cyclotomic.cyclotomicOverQ

def Embedded (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ n : ℕ, Nonempty (K →ₐ[ℚ] CyclotomicField (n + 1) ℚ)

theorem field_of_embedding {n : ℕ} [NeZero n] (f : K →ₐ[ℚ] CyclotomicField n ℚ) :
    DedekindFieldRH K := by
  let _ : IsAbelianGalois ℚ (CyclotomicField n ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {n} ℚ _
  let E := WX03.Abelian.continuation n (CyclotomicField n ℚ) f.fieldRange
  let D : DedekindContinuation K := {
    value := E.value
    holomorphic := E.holomorphic
    euler_agreement := fun s hs => (E.euler_agreement s hs).trans
      (congrFun (WX03.Descent.zeta_congr f.equivFieldRange) s).symm }
  refine DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION D ?_
  intro s hs hz
  rw [WX03.Descent.image_product D f hs, WX03.Abelian.total] at hz
  obtain ⟨χ, _, hχ⟩ := Finset.prod_eq_zero_iff.mp hz
  exact literal_dirichlet_line (WX03.Cyclotomic.factor χ.val) s ⟨hs, hχ⟩

theorem Embedded.field (h : Embedded K) : DedekindFieldRH K := by
  obtain ⟨n, ⟨f⟩⟩ := h
  exact field_of_embedding f

end EmbeddedFields

/-- The factor at one is written separately. The gamma shifts can include
the shift by two absorbing the factor at zero. Only the shifts and scale
of the gamma datum enter this normalization. -/
structure FieldCompletion (K : Type) [Field K] [NumberField K] where
  gamma : GammaData
  shifts : ∀ i, 0 ≤ (gamma.shift i).re
  value : ℂ → ℂ
  entire : Differentiable ℂ value
  right : ∀ s : ℂ, 1 < s.re →
    value s = (s - 1) * exponential gamma s * gammaProd gamma s * dedekindZeta K s
  equation : ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ s : ℂ, value (1 - star s) = ε * star (value s)

/-- A single simple pole at one. This row is fixed by K before a completion
or an estimate is chosen. -/
def onePole : WX06.PoleList := ⟨1, fun _ => 1, fun _ => by simp⟩

def fieldError (K : Type) [Field K] [NumberField K] : ℕ → ℂ :=
  SelectedRealization.cumulative (LSeries.logMul (WX03.Descent.fieldRow K) - onePole.row)

theorem onePole_row (m : ℕ) (hm : 2 ≤ m) : onePole.row m = 1 := by
  have hn : m ≠ 1 := by omega
  change (∑ _ : Fin 1, WX06.PoleList.poleRow 1) m = 1
  rw [Fin.sum_univ_one]
  simp [WX06.PoleList.poleRow, WX06.PoleList.powerRow, LSeries.delta, hn]

theorem field_step (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 1 ≤ m) :
    fieldError K (m+1) - fieldError K m =
      LSeries.logMul (WX03.Descent.fieldRow K) (m+1) - 1 := by
  unfold fieldError
  rw [SelectedRealization.partial_step, Pi.sub_apply,
    onePole_row (m+1) (by omega)]

theorem field_prime (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    fieldError K p.val - fieldError K (p.val - 1) =
      Complex.log (p.val : ℂ) * (WX03.Descent.primeCount K p : ℂ) - 1 := by
  have hp : 2 ≤ p.val := p.property.two_le
  have hs := field_step K (p.val - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p.val), LSeries.logMul,
    WX03.Descent.row_prime K p] at hs
  exact hs

namespace FieldCompletion

variable (D : FieldCompletion K)

def object : GrandReadout.Completed (fun s => D.value s = 0) where
  value := D.value
  entire := D.entire
  factor := fun s => (s - 1) * exponential D.gamma s * gammaProd D.gamma s
  unit := by
    intro s hs
    have h1 : s ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hs
      exact lt_irrefl _ hs
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (Complex.exp_ne_zero _))
      (gammaProd_ne_zero D.shifts (zero_lt_one.trans hs))
  finitePart := dedekindZeta K
  coeff := WX03.Descent.fieldRow K
  support := by
    intro m hm
    by_contra hn
    exact hm (WX03.Descent.row_support K hn)
  expansion := WX03.Descent.row_log K
  product := D.right
  equation := D.equation
  marks := fun _ => Iff.rfl

def continuation : DedekindContinuation K where
  value := fun s => cleared (fun z => D.value (z + 1/2)) D.gamma s / (s - 1)
  holomorphic := by
    have hw : Differentiable ℂ (fun z => D.value (z + 1/2)) :=
      D.entire.comp (differentiable_id.add_const (1/2 : ℂ))
    exact (cleared_entire hw D.gamma).differentiableOn.div
      (differentiable_id.sub_const (1 : ℂ)).differentiableOn
      (fun s hs => sub_ne_zero.mpr (show s ≠ 1 from hs))
  euler_agreement := by
    intro s hs
    have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by
      intro he
      rw [he, Complex.one_re] at hs
      exact lt_irrefl _ hs)
    have hn := gammaProd_ne_zero D.shifts (zero_lt_one.trans hs)
    have he : exponential D.gamma s ≠ 0 := Complex.exp_ne_zero _
    simp only [cleared, sub_add_cancel]
    rw [D.right s hs,
      mul_right_comm ((s - 1) * exponential D.gamma s) (gammaProd D.gamma s),
      mul_inv_cancel_right₀ hn, mul_right_comm (s - 1), mul_div_cancel_right₀ _ he,
      mul_comm (s - 1), mul_div_cancel_right₀ _ h1]

/-- The project gamma inverse is entire. The nonnegative shifts allow
inversion again throughout the open right half-plane. -/
def polar : SelectedRealization.Polar D.object where
  B := onePole
  U := fun s => exponential D.gamma s * gammaProd D.gamma s
  analytic := by
    have hi : Differentiable ℂ (fun s => (gammaProd D.gamma s)⁻¹) := by
      simp only [gammaProd, ← Finset.prod_inv_distrib]
      refine Differentiable.fun_finsetProd fun k _ => ?_
      exact Complex.differentiable_Gammaℝ_inv.comp
        (differentiable_id.add_const (D.gamma.shift k))
    have hd : Differentiable ℂ (fun s : ℂ => s - 1/2) := differentiable_id.sub_const _
    have he : Differentiable ℂ (exponential D.gamma) := (hd.const_mul (D.gamma.scale : ℂ)).cexp
    intro s hs
    change 1/2 < s.re at hs
    have hn := gammaProd_ne_zero D.shifts (show 0 < s.re by linarith)
    have hg : AnalyticAt ℂ (gammaProd D.gamma) s := by
      have hx : AnalyticAt ℂ (gammaProd D.gamma)⁻¹ s := hi.analyticAt s
      have hh := hx.inv (inv_ne_zero hn)
      rw [inv_inv] at hh
      exact hh
    exact (he.analyticAt s).mul hg
  nz := fun s hs => mul_ne_zero (Complex.exp_ne_zero _)
    (gammaProd_ne_zero D.shifts (show 0 < s.re by linarith))
  germ := by
    refine Eventually.of_forall fun s => ?_
    change (s - 1) * exponential D.gamma s * gammaProd D.gamma s =
      (exponential D.gamma s * gammaProd D.gamma s) * onePole.factor s
    have hp : onePole.factor s = s - 1 := by
      change (∏ _ : Fin 1, (s - 1)) = s - 1
      rw [Fin.prod_univ_one]
    rw [hp]
    ring

theorem error_eq : D.polar.error = fieldError K := rfl

theorem field (test : Input D.object) : DedekindFieldRH K := by
  refine DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION D.continuation ?_
  intro s hs hz
  apply test.line s
  change D.value s = 0
  by_contra hn
  change cleared (fun z => D.value (z + 1/2)) D.gamma s / (s - 1) = 0 at hz
  simp only [cleared, sub_add_cancel] at hz
  exact (div_ne_zero (div_ne_zero (mul_ne_zero hn
    (inv_ne_zero (gammaProd_ne_zero D.shifts hs.1))) (Complex.exp_ne_zero _))
    (sub_ne_zero.mpr (strip_avoids_pole hs))) hz

include D in
theorem of_weighted (h : WX06.WeightedLower (fieldError K)) : DedekindFieldRH K :=
  D.field (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr ⟨D.polar, h⟩)))))

include D in
theorem of_even (h : WX06.EvenTest (fieldError K)) : DedekindFieldRH K :=
  D.field (Or.inl (ObjectTest.of_even D.polar h))

end FieldCompletion

/-- A line proof on a represented strip sector discharges the field test
for any one row in that sector, independently of a Grand lift. -/
theorem field_of_row {H : StripLFamily} (hh : UNIVERSAL_RH H.marked)
    (v : Row H) (h : Same v.coeff (WX01.idealCounts K)) : DedekindFieldRH K := by
  obtain ⟨D⟩ := ProjectAttachment.continuation_of_exact v h
  obtain ⟨ha, hp⟩ := (checked_iff K _).mpr h
  refine DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION D ?_
  intro s hs hz
  exact hh v.label s ⟨hs, ((v.transfer D ha hp).zero_iff hs).mpr hz⟩

def ResidualRows (H : StripLFamily) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ¬ Embedded L →
    ∃ v : Row H, Same v.coeff (WX01.idealCounts L)

theorem fields_of_rows {H : StripLFamily} (hh : UNIVERSAL_RH H.marked)
    (rows : ResidualRows H) : ALL_FIELD_DEDEKIND_RH := by
  intro L l nl
  by_cases he : Embedded L
  · exact he.field
  obtain ⟨v, h⟩ := rows L he
  exact field_of_row hh v h

theorem field_of_tower (D : DedekindContinuation K)
    (h : WX02.Tower.Captured D.toLiteralValue) : DedekindFieldRH K := by
  obtain ⟨n, hn⟩ := h
  refine DEDEKIND_FIELD_RH_OF_ONE_CONTINUATION D ?_
  intro s hs hz
  obtain ⟨χ, hχ⟩ := WX02.Tower.shared_of_stage n hs (hn s hs hz)
  exact literal_dirichlet_line χ s ⟨hs, hχ⟩

/-- A field already dealt with by clearing a character product needs
neither a completed gamma model nor an additional prime estimate. -/
def ResidualFieldData : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ Embedded K →
    (∃ D : DedekindContinuation K, WX02.Tower.Captured D.toLiteralValue) ∨
    ∃ D : FieldCompletion K, Input D.object

theorem residual_fields (h : ResidualFieldData) : ALL_FIELD_DEDEKIND_RH := by
  intro K f nf
  by_cases he : Embedded K
  · exact he.field
  rcases h K he with ⟨D, ht⟩ | ⟨D, test⟩
  · exact field_of_tower D ht
  · exact D.field test

theorem all_fields_weighted
    (data : ∀ (L : Type) [Field L] [NumberField L], ¬ Embedded L →
      Nonempty (FieldCompletion L) ∧ WX06.WeightedLower (fieldError L)) :
    ALL_FIELD_DEDEKIND_RH := by
  intro L f nf
  by_cases he : Embedded L
  · exact he.field
  obtain ⟨⟨D⟩, h⟩ := data L he
  exact D.of_weighted h

#print axioms fields_of_rows
#print axioms field_prime
#print axioms field_of_tower
#print axioms all_fields_weighted
#print axioms field_of_embedding
#print axioms FieldCompletion.object
#print axioms FieldCompletion.continuation
#print axioms field_step
#print axioms FieldCompletion.polar
#print axioms FieldCompletion.of_weighted
#print axioms FieldCompletion.of_even
#print axioms FieldCompletion.field
#print axioms residual_fields

end Secondgen.Admission.OddURH.Infrastructure

end

