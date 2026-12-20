import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHClassDeficit.Spine.Rows

/-!
# Section 97.2. The relative Euler product

The Euler logarithm uses the difference of the two field rows at every
index. The quotient is evaluated only in the common convergence region.
Analytic uniqueness then extends the product identity to the right of
the critical line, including common zeros of the two zeta functions.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.ClassDeficit

open Filter NumberField
open scoped Topology

theorem relative_expansion (H T : Type) [Field H] [NumberField H]
    [Field T] [NumberField T] :
    WX03.EulerLog (WX03.Descent.fieldRow H - WX03.Descent.fieldRow T)
      (fun s => dedekindZeta H s / dedekindZeta T s) where
  unit_coeff := by
    rw [Pi.sub_apply, (WX03.Descent.row_log H).unit_coeff,
      (WX03.Descent.row_log T).unit_coeff, sub_self]
  right := by
    intro s hs
    obtain ⟨a, ha⟩ := (WX03.Descent.row_log H).right s hs
    obtain ⟨b, hb⟩ := (WX03.Descent.row_log T).right s hs
    refine ⟨a.sub b, ?_⟩
    rw [ha, hb, LSeries_sub a b, Complex.exp_sub]

def noPoles : WX06.PoleList := ⟨0, Fin.elim0, fun i => Fin.elim0 i⟩

theorem noPoles_row : noPoles.row = 0 := by
  change (∑ i : Fin 0, WX06.PoleList.poleRow (Fin.elim0 i)) = 0
  exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

theorem noPoles_factor (s : ℂ) : noPoles.factor s = 1 := by
  change (∏ i : Fin 0, (s - (Fin.elim0 i : ℂ))) = 1
  exact Finset.prod_eq_one fun i _ => Fin.elim0 i

/-- Analytic data still needed for the completed relative product.
The arithmetic row and the Mellin identity are derived below. -/
structure RelativeCompletion (H T : Type) [Field H] [NumberField H]
    [Field T] [NumberField T] where
  value : ℂ → ℂ
  entire : Differentiable ℂ value
  arch : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ arch {s : ℂ | 1/2 < s.re}
  nz : ∀ s : ℂ, 1/2 < s.re → arch s ≠ 0
  right : ∀ s : ℂ, 1 < s.re →
    value s = arch s * (dedekindZeta H s / dedekindZeta T s)
  equation : ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ s : ℂ, value (1 - star s) = ε * star (value s)

namespace RelativeCompletion

variable {H T : Type} [Field H] [NumberField H] [Field T] [NumberField T]
variable (D : RelativeCompletion H T)

def object : GrandReadout.Completed (fun s => D.value s = 0) where
  value := D.value
  entire := D.entire
  factor := D.arch
  unit := fun s hs => D.nz s (by linarith)
  finitePart := fun s => dedekindZeta H s / dedekindZeta T s
  coeff := WX03.Descent.fieldRow H - WX03.Descent.fieldRow T
  support := by
    intro m hm
    by_contra hn
    apply hm
    rw [Pi.sub_apply, WX03.Descent.row_support H hn,
      WX03.Descent.row_support T hn, sub_self]
  expansion := relative_expansion H T
  product := D.right
  equation := D.equation
  marks := fun _ => Iff.rfl

def polar : SelectedRealization.Polar D.object where
  B := noPoles
  U := D.arch
  analytic := D.analytic
  nz := D.nz
  germ := by
    refine Eventually.of_forall fun s => ?_
    change D.arch s = D.arch s * noPoles.factor s
    rw [noPoles_factor, mul_one]

theorem error_eq :
    D.polar.error = Infrastructure.fieldError H - Infrastructure.fieldError T := by
  change SelectedRealization.cumulative
    (LSeries.logMul (WX03.Descent.fieldRow H - WX03.Descent.fieldRow T) -
      noPoles.row) = _
  rw [noPoles_row, sub_zero, relative_error H T]

theorem line (h : WX06.WeightedLower
    (Infrastructure.fieldError H - Infrastructure.fieldError T)) :
    ∀ s : ℂ, D.value s = 0 → s.re = (1:ℝ)/2 := by
  apply D.polar.line
  rw [D.error_eq]
  exact h

theorem no_right (h : WX06.WeightedLower
    (Infrastructure.fieldError H - Infrastructure.fieldError T)) :
    ∀ s : ℂ, 1/2 < s.re → D.value s ≠ 0 :=
  fun s hs hz => hs.ne (D.line h s hz).symm

/-- A continued product needs to agree with the quotient only for Re s > 1. -/
theorem continued (Q : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ Q {s : ℂ | 1/2 < s.re})
    (hr : ∀ s : ℂ, 1 < s.re → Q s = dedekindZeta H s / dedekindZeta T s) :
    ∀ s : ℂ, 1/2 < s.re → D.value s = D.arch s * Q s := by
  have h₁ : AnalyticOnNhd ℂ D.value {s : ℂ | 1/2 < s.re} :=
    fun s _ => D.entire.analyticAt s
  have h₂ : AnalyticOnNhd ℂ (fun s => D.arch s * Q s) {s : ℂ | 1/2 < s.re} :=
    fun s hs => (D.analytic s hs).mul (ha s hs)
  have hc : IsPreconnected {s : ℂ | 1/2 < s.re} :=
    (convex_halfSpace_re_gt (1/2)).isPreconnected
  have h₃ : (3:ℂ) ∈ {s : ℂ | 1/2 < s.re} := by
    change 1/2 < (3:ℂ).re
    norm_num
  have he : Set.EqOn D.value (fun s => D.arch s * Q s) {s : ℂ | 1/2 < s.re} := by
    refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hc h₃ ?_
    filter_upwards [(Complex.continuous_re.tendsto (3:ℂ)).eventually
      (Ioi_mem_nhds (show (1:ℝ) < (3:ℂ).re by norm_num))] with s hs
    exact (D.right s hs).trans (congrArg (fun z => D.arch s * z) (hr s hs).symm)
  exact fun s hs => he (show s ∈ {z : ℂ | 1/2 < z.re} from hs)

include D in
theorem factor_nonzero {n : ℕ} (L : Fin n → ℂ → ℂ)
    (entire : ∀ i, Differentiable ℂ (L i))
    (hr : ∀ s : ℂ, 1 < s.re → (∏ i, L i s) = dedekindZeta H s / dedekindZeta T s)
    (h : WX06.WeightedLower (Infrastructure.fieldError H - Infrastructure.fieldError T)) :
    ∀ i, ∀ s : ℂ, 1/2 < s.re → L i s ≠ 0 := by
  have hprod : Differentiable ℂ (fun s => ∏ i, L i s) :=
    Differentiable.fun_finsetProd fun i _ => entire i
  have he := D.continued (fun s => ∏ i, L i s) (fun s _ => hprod.analyticAt s) hr
  intro i s hs
  have hn := D.no_right h s hs
  rw [he s hs] at hn
  have hp : (∏ j, L j s) ≠ 0 := by
    intro hz
    exact hn (by rw [hz, mul_zero])
  exact Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)

end RelativeCompletion

#print axioms relative_expansion
#print axioms RelativeCompletion.error_eq
#print axioms RelativeCompletion.line
#print axioms RelativeCompletion.factor_nonzero

end Secondgen.Admission.OddURH.ClassDeficit

end
