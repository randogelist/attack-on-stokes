/-
Adapted for Dedekind zeta from Mathlib.NumberTheory.LSeries.Nonvanishing.
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under the Apache 2.0 license, https://www.apache.org/licenses/LICENSE-2.0
Original authors: Michael Stoll, David Loeffler
-/
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Trig
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.Spine.Fields
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Nonvanishing of a Dedekind continuation on the line Re s = 1 away from 1

Adapted from the horizontal estimates and product argument in Michael
Stoll's Mathlib.NumberTheory.LSeries.Nonvanishing (Apache 2.0). The pole
estimate here uses the number field residue along the real half-line.
The two translated factors use only holomorphy of the continuation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Complex Asymptotics Topology Filter NumberField TheEndOfRH

private theorem pole_horizontal (K : Type) [Field K] [NumberField K] :
    (fun x : ℝ => dedekindZeta K (1 + x)) =O[𝓝[>] 0] fun x => (1 : ℂ) / x := by
  have shift : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
      simpa only [add_zero] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · refine eventually_nhdsWithin_of_forall fun x hx => ?_
      exact lt_add_of_pos_right (1 : ℝ) hx
  have hr : Tendsto (fun x : ℝ => (x : ℂ) * dedekindZeta K (1 + x))
      (𝓝[>] 0) (𝓝 (dedekindZeta_residue K : ℂ)) := by
    simpa only [Function.comp_def, ofReal_add, ofReal_sub, ofReal_one,
      add_sub_cancel_left] using (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp shift
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 0, (x : ℂ) ≠ 0 :=
    eventually_nhdsWithin_of_forall fun x hx =>
      ofReal_ne_zero.mpr (show (0 : ℝ) < x from hx).ne'
  exact (isBigO_mul_iff_isBigO_div hn).mp (hr.isBigO_one ℂ)

variable {K : Type} [Field K] [NumberField K]

private theorem regular_horizontal (D : DedekindContinuation K) {z : ℂ}
    (hz : 1 + z ≠ 1) :
    (fun x : ℝ => D.value (1 + x + z)) =O[𝓝[>] 0] fun _ => (1 : ℂ) := by
  refine IsBigO.mono ?_ nhdsWithin_le_nhds
  simp_rw [add_comm (1 : ℂ), add_assoc]
  have hc : ContinuousAt D.value (1 + z) :=
    (D.holomorphic.differentiableAt (isOpen_compl_singleton.mem_nhds
      (show 1 + z ∈ ({1} : Set ℂ)ᶜ from hz))).continuousAt
  rw [← zero_add (1 + z)] at hc
  exact hc.comp (f := fun x : ℝ => x + (1 + z)) (x := 0) (by fun_prop)
    |>.tendsto.isBigO_one ℂ

private theorem vanishing_horizontal (D : DedekindContinuation K) {z : ℂ}
    (hz : 1 + z ≠ 1) (h : D.value (1 + z) = 0) :
    (fun x : ℝ => D.value (1 + x + z)) =O[𝓝[>] 0] fun x : ℝ => (x : ℂ) := by
  simp_rw [add_comm (1 : ℂ), add_assoc]
  have hd : DifferentiableAt ℂ D.value (1 + z) :=
    D.holomorphic.differentiableAt (isOpen_compl_singleton.mem_nhds
      (show 1 + z ∈ ({1} : Set ℂ)ᶜ from hz))
  have hd' := hd.hasDerivAt
  rw [← zero_add (1 + z)] at hd'
  simpa only [zero_add, h, sub_zero] using
    (Complex.isBigO_comp_ofReal_nhds
      (hd'.comp_add_const 0 _).differentiableAt.isBigO_sub).mono nhdsWithin_le_nhds

private theorem continuation_boundary_at (D : DedekindContinuation K)
    {t : ℝ} (ht : t ≠ 0) : D.value (1 + I * t) ≠ 0 := by
  intro h
  have h₁ : 1 + I * (t : ℂ) ≠ 1 := by
    rw [ne_eq, add_eq_left]
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht)
  have h₂ : 1 + 2 * I * (t : ℂ) ≠ 1 := by
    rw [ne_eq, add_eq_left]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.mpr ht)
  have lower : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0] fun x =>
      dedekindZeta K (1 + x) ^ 3 * D.value (1 + x + I * t) ^ 4 *
        D.value (1 + x + 2 * I * t) := by
    refine IsBigO.of_bound' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    have hx' : 0 < x := hx
    have hr : 1 < (1 + x + I * t : ℂ).re ∧ 1 < (1 + x + 2 * I * t : ℂ).re := by
      simp only [add_re, one_re, ofReal_re, lt_add_iff_pos_right, hx', mul_re, I_re,
        zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero, re_ofNat, im_ofNat,
        mul_one, mul_im, and_self]
    rw [norm_one, D.euler_agreement _ hr.1, D.euler_agreement _ hr.2]
    exact zeta_product K hx' t
  have cancel (x : ℝ) : ((1 / x) ^ 3 * x ^ 4 * 1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [one_div, inv_pow, pow_succ _ 3, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 3 (ofReal_ne_zero.mpr hx)), one_mul, mul_one]
  have upper := (((pole_horizontal K).pow 3).mul
    ((vanishing_horizontal D h₁ h).pow 4)).mul (regular_horizontal D h₂)
  simp only [cancel] at upper
  have impossible := (lower.trans upper).norm_right
  simp only [norm_real] at impossible
  exact isLittleO_irrefl (.of_forall fun _ => one_ne_zero) <|
    impossible.of_norm_right.trans_isLittleO (isLittleO_id_one.mono nhdsWithin_le_nhds)

/-- Every holomorphic continuation agreeing with the ideal series to the
right of one has no zero on the remainder of the boundary line. -/
theorem continuation_boundary (D : TheEndOfRH.DedekindContinuation K)
    {s : ℂ} (hs : s.re = 1) (hne : s ≠ 1) : D.value s ≠ 0 := by
  have he : s = 1 + I * s.im := by
    conv_lhs => rw [← re_add_im s, hs, ofReal_one, mul_comm]
  have ht : s.im ≠ 0 := by
    intro ht
    exact hne (by rw [he, ht, ofReal_zero, mul_zero, add_zero])
  rw [he]
  exact continuation_boundary_at D ht

end Secondgen.Admission.OddURH.O02Riesz

end
