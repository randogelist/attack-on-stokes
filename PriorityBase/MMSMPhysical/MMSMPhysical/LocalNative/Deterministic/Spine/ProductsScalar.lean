import MMSMPhysical.LocalNative.main
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
P1, scalar part. The two directions of Cauchy–Schwarz are adapted
from the older FourierProduct argument. The near kernel is measured
at fixed output, the far kernel at fixed left input. No estimate on
a convolution of data occurs among the geometric hypotheses.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative.Deterministic
namespace ProductIntegral

section
variable {G : Type*} [MeasurableSpace G]

/-- Only geometric data: domination and two uniform squared integrals.
For P1 split at min(r,q) ≤ R. In the complementary range q ≥ R,
so the column majorant is 1/(R r^(d-1)) on 0 < R < r. -/
def RowColumn (m : Measure G) (K : G → G → ℝ≥0∞) : Prop :=
  ∃ (L H : G → G → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ⊤ ∧
    Measurable (Function.uncurry L) ∧ Measurable (Function.uncurry H) ∧
    (∀ z w, K z w ≤ L z w + H z w) ∧
    (∀ z, (∫⁻ w, L z w ^ 2 ∂m) ≤ C) ∧
    (∀ w, (∫⁻ z, H z w ^ 2 ∂m) ≤ C)

variable [AddCommGroup G]

def convolutionPart (μ : Measure G) (K : G → G → ℝ≥0∞) (a b : G → ℝ≥0∞) (z : G) :=
  ∫⁻ x, a x * b (z-x) * K z x ∂μ

end

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

private theorem sqCauchy {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω) (f g : Ω → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂m)^2 ≤ (∫⁻ x, (f x)^2 ∂m) * (∫⁻ x, (g x)^2 ∂m) := by
  have h := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq m Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable) 2
  simpa only [Pi.mul_apply,ENNReal.rpow_two,one_div,mul_pow,← Nat.cast_ofNat (R := ℝ) (n := 2),
    ENNReal.rpow_inv_natCast_pow (by decide : (2 : ℕ) ≠ 0),ENNReal.rpow_natCast] using h

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
/-- When one input is the smallest frequency, integrate the squared
weighted kernel at fixed output. Tonelli and translation invariance
then leave the two independent input energies. -/
theorem boundAtOutput (K : G → G → ℝ≥0∞) (a b : G → ℝ≥0∞) (C : ℝ≥0∞)
    (hk : Measurable (Function.uncurry K)) (ha : Measurable a) (hb : Measurable b)
    (row : ∀ z, (∫⁻ x, K z x ^2 ∂μ) ≤ C) :
    (∫⁻ z, (convolutionPart μ K a b z)^2 ∂μ) ≤ C * (∫⁻ x,a x^2 ∂μ) * ∫⁻ y,b y^2 ∂μ := by
  have hm : Measurable (fun z : G × G => (a z.2)^2 * (b (z.1-z.2))^2) := by fun_prop
  have hb' (x : G) : (∫⁻ z, b (z-x)^2 ∂μ) = ∫⁻ y,b y^2 ∂μ := lintegral_sub_right_eq_self (fun y => b y^2) _
  calc
    _ ≤ ∫⁻ z, C * (∫⁻ x, a x ^ 2 * b (z-x)^2 ∂μ) ∂μ := by
      apply lintegral_mono; intro z
      have hh := sqCauchy μ (fun x => a x * b (z-x)) (K z) (by fun_prop)
        (hk.comp (measurable_const.prodMk measurable_id))
      change (∫⁻ x, a x * b (z-x) * K z x ∂μ)^2 ≤ _
      calc
        _ ≤ _ := hh
        _ ≤ _ := by simp only [mul_pow]; rw [mul_comm C]; gcongr; exact row z
    _ = _ := by
      rw [lintegral_const_mul C hm.lintegral_prod_right',lintegral_lintegral_swap (f := fun z x => a x^2 * b (z-x)^2) hm.aemeasurable]
      have eq (x : G) : (∫⁻ z, a x^2 * b (z-x)^2 ∂μ) = a x^2 * ∫⁻ y,b y^2 ∂μ := by
        rw [lintegral_const_mul _ (show Measurable (fun z => b (z-x)^2) by fun_prop),hb']
      simp_rw [eq]
      rw [lintegral_mul_const _ (ha.pow_const _),mul_assoc]

omit [μ.IsAddRightInvariant] in
/-- When the output is the smallest frequency, interchange the direction
of the squared-kernel estimate. This handles the dimension-two endpoint
without an infinite logarithmic tail. -/
theorem boundAtInput (K : G → G → ℝ≥0∞) (a b : G → ℝ≥0∞) (C : ℝ≥0∞)
    (hk : Measurable (Function.uncurry K)) (ha : Measurable a) (hb : Measurable b)
    (col : ∀ x, (∫⁻ z, K z x^2 ∂μ) ≤ C) :
    (∫⁻ z, (convolutionPart μ K a b z)^2 ∂μ) ≤ C * (∫⁻ x,a x^2 ∂μ) * ∫⁻ y,b y^2 ∂μ := by
  have hm : Measurable (fun z : G × G => a z.2 ^2 * K z.1 z.2 ^2) :=
    ((ha.comp measurable_snd).pow_const _).mul (hk.pow_const _)
  let M := ∫⁻ y,b y^2 ∂μ
  calc
    _ ≤ ∫⁻ z, (∫⁻ x, a x^2 * K z x^2 ∂μ) * M ∂μ := by
      apply lintegral_mono; intro z
      have hmK : Measurable (K z) := hk.comp (measurable_const.prodMk measurable_id)
      have hh := sqCauchy μ (fun x => a x*K z x) (fun x => b (z-x)) (ha.mul hmK) (by fun_prop)
      simpa only [convolutionPart,mul_right_comm (a _) (b _) _,mul_pow,
        lintegral_sub_left_eq_self (fun y => b y^2),M] using hh
    _ = (∫⁻ x, a x^2 * (∫⁻ z, K z x^2 ∂μ) ∂μ) * M := by
      rw [lintegral_mul_const _ hm.lintegral_prod_right',lintegral_lintegral_swap (f := fun z x => a x^2 * K z x^2) hm.aemeasurable]
      congr 1; apply lintegral_congr; intro x
      exact lintegral_const_mul _ ((hk.comp (measurable_id.prodMk measurable_const)).pow_const _)
    _ ≤ (∫⁻ x, a x^2 * C ∂μ) * M := by
      gcongr; exact col _
    _ = _ := by rw [lintegral_mul_const _ (ha.pow_const _),mul_comm _ C]


private theorem sqSum (x y : ℝ≥0∞) : (x+y)^2 ≤ 4*(x^2+y^2) := by
  let m := max x y
  have a : x ≤ m := le_max_left _ _
  have b : y ≤ m := le_max_right _ _
  have h : m^2 ≤ x^2+y^2 := by
    rcases le_total x y with e|e
    · rw [show m = y from max_eq_right e]
      exact le_add_left le_rfl
    · rw [show m = x from max_eq_left e]
      exact le_add_right le_rfl
  calc
    _ ≤ (m+m)^2 := by gcongr
    _ = 4*m^2 := by ring
    _ ≤ _ := by gcongr

omit [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem measurablePart {K : G → G → ℝ≥0∞} {a b : G → ℝ≥0∞}
    (hk : Measurable (Function.uncurry K)) (ha : Measurable a) (hb : Measurable b) :
    Measurable (convolutionPart μ K a b) :=
  (((ha.comp measurable_snd).mul (hb.comp (measurable_fst.sub measurable_snd))).mul hk).lintegral_prod_right'

theorem estimate {K : G → G → ℝ≥0∞} (h : RowColumn μ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ (a b : G → ℝ≥0∞), Measurable a → Measurable b →
    (∫⁻ z, (convolutionPart μ K a b z)^2 ∂μ) ≤
      ENNReal.ofReal (D^2) * (∫⁻ x, a x^2 ∂μ) * ∫⁻ y, b y^2 ∂μ := by
  obtain ⟨L,H,C,hc,hl,hh,cover,row,col⟩ := h
  let B := 4 * (C + C)
  have ht : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.mpr ⟨hc,hc⟩)
  let D := Real.sqrt B.toReal + 1
  have hbD : B ≤ ENNReal.ofReal (D^2) := by
    calc
      _ = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal ht).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        dsimp only [D]
        nlinarith [Real.sq_sqrt (show 0 ≤ B.toReal from ENNReal.toReal_nonneg), Real.sqrt_nonneg B.toReal])
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro a b ha hb
  let p := convolutionPart μ L a b
  let q := convolutionPart μ H a b
  have mp : Measurable p := measurablePart hl ha hb
  have mq : Measurable q := measurablePart hh ha hb
  have part (z : G) : convolutionPart μ K a b z ≤ p z + q z := by
    have hm : Measurable (fun x => a x * b (z-x) * L z x) :=
      (ha.mul (hb.comp (measurable_const.sub measurable_id))).mul
        (hl.comp (measurable_const.prodMk measurable_id))
    calc
      _ ≤ ∫⁻ x, a x * b (z-x) * (L z x + H z x) ∂μ :=
        lintegral_mono fun x => mul_le_mul_right (cover z x) _
      _ = _ := by simp_rw [mul_add]; rw [lintegral_add_left hm] <;> rfl
  have hp := boundAtOutput (μ:=μ) L a b C hl ha hb row
  have hq := boundAtInput (μ:=μ) H a b C hh ha hb col
  calc
    _ ≤ ∫⁻ z, 4*(p z^2+q z^2) ∂μ :=
      lintegral_mono (fun z => (pow_le_pow_left' (part z) 2).trans (sqSum ..))
    _ = 4*((∫⁻ z,p z^2 ∂μ)+(∫⁻ z,q z^2 ∂μ)) := by
      have m1 : Measurable (fun z => p z^2) := mp.pow_const _
      have m2 : Measurable (fun z => p z^2+q z^2) := m1.add (mq.pow_const _)
      rw [lintegral_const_mul 4 m2,lintegral_add_left m1]
    _ ≤ 4*((_)+(_)) := mul_le_mul_right (add_le_add hp hq) _
    _ = B * (∫⁻ x, a x^2 ∂μ) * ∫⁻ y, b y^2 ∂μ := by dsimp only [B]; ring
    _ ≤ _ := by gcongr

end ProductIntegral

end MMSMPhysical.LocalNative.Deterministic
end
