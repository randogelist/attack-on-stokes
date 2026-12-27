import MMSMQuantumExclusion.Spine.Action
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MM22–23. Preterminal energy control and continuation

All differential inputs concern times strictly before the maximal lifetime.
The terminal test uses the integral of Evolution.action, even in the case
in which the maximal time equals the end of the requested closed window.
-/

noncomputable section
open MeasureTheory Set BTierLeanTreeMirror MMSMQuantumExclusion
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal

namespace MMSMPhysical

set_option autoImplicit false

universe u
variable {D : Type u} {U : Evolution D} {ν : MMSM.RealViscosity}

/-- Local well-posedness on bounded high-energy balls, in original time units. -/
def Restart (U : Evolution D) (y : D → ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ δ : ℝ, 0 < δ ∧ ∀ a t, 0 ≤ t →
    ENNReal.ofReal t < U.lifetime a → y a t ≤ R →
    ENNReal.ofReal (t + δ) ≤ U.lifetime a

/-- A bound only on the open preterminal part of the window suffices. -/
theorem survives_of_bound {a : D} {n : ℕ} {y : D → ℝ → ℝ} {R : ℝ}
    (hpos : 0 < U.lifetime a) (hr : Restart U y) (hR : 0 ≤ R)
    (hb : ∀ t, U.active n a t → y a t ≤ R) : a ∈ U.survives n := by
  change ((n + 1 : ℕ) : ℝ≥0∞) < U.lifetime a
  by_contra h
  have hend : U.lifetime a ≤ ((n + 1 : ℕ) : ℝ≥0∞) := le_of_not_gt h
  have hfin : U.lifetime a ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_lt_top _).ne hend
  let T := (U.lifetime a).toReal
  have hT : 0 < T := ENNReal.toReal_pos hpos.ne' hfin
  obtain ⟨δ, hδ, hext⟩ := hr R hR
  let t := max 0 (T - δ / 2)
  have ht : 0 ≤ t := le_max_left _ _
  have htT : t < T := max_lt hT (sub_lt_self _ (half_pos hδ))
  have htL : ENNReal.ofReal t < U.lifetime a :=
    (ENNReal.ofReal_lt_iff_lt_toReal ht hfin).mpr htT
  have htm : t < ((n + 1 : ℕ) : ℝ) :=
    (ENNReal.ofReal_lt_natCast (Nat.succ_ne_zero n)).mp (htL.trans_le hend)
  have hactive : U.active n a t := ⟨ht, htm, htL⟩
  have hstep := hext a t ht htL (hb t hactive)
  have hle : t + δ ≤ T := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hstep
  have hlow : T - δ / 2 ≤ t := le_max_right _ _
  linarith only [hδ, hle, hlow]

/-- The accumulated action up to a real time. Only used on smooth prefixes. -/
def prefixAction (U : Evolution D) (ν : MMSM.RealViscosity) (a : D) (t : ℝ) : ℝ≥0∞ :=
  ((ENNReal.ofReal ν.val) ^ 3)⁻¹ *
    ∫⁻ s : ℝ, if 0 ≤ s ∧ s < t then U.criticalNorm a s ^ 4 else 0

theorem prefixAction_le {a : D} {n : ℕ} {t : ℝ} (ht : U.active n a t)
    (ν : MMSM.RealViscosity) : prefixAction U ν a t ≤ U.action ν n a := by
  classical
  unfold prefixAction Evolution.action
  refine mul_le_mul' le_rfl ?_
  apply lintegral_mono
  intro s
  change (if 0 ≤ s ∧ s < t then U.criticalNorm a s ^ 4 else 0) ≤
    (if U.active n a s then U.criticalNorm a s ^ 4 else 0)
  by_cases hs : 0 ≤ s ∧ s < t
  · have hs' : U.active n a s :=
      ⟨hs.1, hs.2.trans ht.2.1, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt ht.2.2⟩
    simp only [if_pos hs, if_pos hs', le_refl]
  · rw [if_neg hs]
    exact bot_le

/-- The exponent in (104), after absorbing low frequencies into a constant. -/
def clock (U : Evolution D) (ν : MMSM.RealViscosity) (a : D) (c t : ℝ) : ℝ :=
  c * (t + (prefixAction U ν a t).toReal)

def rate (U : Evolution D) (ν : MMSM.RealViscosity) (a : D) (c t : ℝ) : ℝ :=
  c * (1 + (((ENNReal.ofReal ν.val) ^ 3)⁻¹ * U.criticalNorm a t ^ 4).toReal)

/-- Local restart, the fundamental theorem of calculus on smooth prefixes
and the differential inequality after dropping dissipation. -/
structure Growth (U : Evolution D) (ν : MMSM.RealViscosity) where
  energy : D → ℝ → ℝ
  slope : D → ℝ → ℝ
  coeff : D → ℝ
  initial : ∀ a, 0 ≤ energy a 0
  coeff_nonneg : ∀ a, 0 ≤ coeff a
  restart : Restart U energy
  energy_deriv : ∀ a t, 0 ≤ t → ENNReal.ofReal t < U.lifetime a →
    HasDerivWithinAt (energy a) (slope a t) (Ici 0) t
  clock_deriv : ∀ a t, 0 ≤ t → ENNReal.ofReal t < U.lifetime a →
    HasDerivWithinAt (clock U ν a (coeff a)) (rate U ν a (coeff a) t) (Ici 0) t
  growth : ∀ a t, 0 ≤ t → ENNReal.ofReal t < U.lifetime a →
    slope a t ≤ rate U ν a (coeff a) t * energy a t

structure Continuation (U : Evolution D) (ν : MMSM.RealViscosity) extends Growth U ν where
  positive : ∀ a, 0 < U.lifetime a
  bounded_fourth : ∀ a (t : ℝ), 0 ≤ t → ENNReal.ofReal t < U.lifetime a →
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ s ∈ Ico 0 t, U.criticalNorm a s ^ 4 ≤ B

namespace Continuation

variable (H : Continuation U ν)

include H

/-- The integrating factor is decreasing on every compact smooth prefix. -/
theorem integrating_factor (a : D) (t : ℝ)
    (hl : ENNReal.ofReal t < U.lifetime a) :
    AntitoneOn (fun s => H.energy a s * Real.exp (-(clock U ν a (H.coeff a) s))) (Icc 0 t) := by
  let F := clock U ν a (H.coeff a)
  let g := rate U ν a (H.coeff a)
  let y := H.energy a
  let f := fun s => y s * Real.exp (-(F s))
  let df := fun s => H.slope a s * Real.exp (-(F s)) +
    y s * (Real.exp (-(F s)) * -(g s))
  have hpre : ∀ s ∈ Icc 0 t, ENNReal.ofReal s < U.lifetime a :=
    fun _ hs => (ENNReal.ofReal_le_ofReal hs.2).trans_lt hl
  have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (df s) (Icc 0 t) s := by
    intro s hs
    have hy := H.energy_deriv a s hs.1 (hpre s hs)
    have hF := H.clock_deriv a s hs.1 (hpre s hs)
    have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := fun _ hx => hx.1
    exact (hy.mul hF.neg.exp).mono hsub
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f := f) (f' := df) (convex_Icc 0 t)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset) ?_
  intro s hs
  have hs' : s ∈ Icc 0 t := interior_subset hs
  have hg : H.slope a s ≤ g s * y s := H.growth a s hs'.1 (hpre s hs')
  calc
    df s = (H.slope a s - g s * y s) * Real.exp (-(F s)) := by dsimp [df]; ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg) (Real.exp_pos _).le

/-- Grönwall's estimate, with the exponent computed from the actual prefix. -/
theorem energy_bound (a : D) (t : ℝ) (ht : 0 ≤ t)
    (hl : ENNReal.ofReal t < U.lifetime a) :
    H.energy a t ≤ (H.energy a 0 * Real.exp (-(clock U ν a (H.coeff a) 0))) *
      Real.exp (clock U ν a (H.coeff a) t) := by
  have h := H.integrating_factor a t hl (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  change H.energy a t * Real.exp (-(clock U ν a (H.coeff a) t)) ≤
    H.energy a 0 * Real.exp (-(clock U ν a (H.coeff a) 0)) at h
  rw [Real.exp_neg (clock U ν a (H.coeff a) t), ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

/-- A finite action bounds the energy uniformly up to the open endpoint. -/
theorem survives_of_finite (n : ℕ) (a : D) (hf : U.action ν n a ≠ ∞) :
    a ∈ U.survives n := by
  let b := H.energy a 0 * Real.exp (-(clock U ν a (H.coeff a) 0))
  let z := H.coeff a * (((n + 1 : ℕ) : ℝ) + (U.action ν n a).toReal)
  have hb : 0 ≤ b := mul_nonneg (H.initial a) (Real.exp_pos _).le
  refine survives_of_bound (H.positive a) H.restart (mul_nonneg hb (Real.exp_pos z).le) ?_
  intro t ht
  apply (H.energy_bound a t ht.1 ht.2.2).trans
  refine mul_le_mul_of_nonneg_left ?_ hb
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    (add_le_add ht.2.1.le (ENNReal.toReal_mono hf (prefixAction_le ht ν))) (H.coeff_nonneg a)

/-- Compact smooth windows have finite action by domination on a finite interval. -/
theorem finite_of_survives (n : ℕ) (a : D) (ha : a ∈ U.survives n) :
    U.action ν n a ≠ ∞ := by
  classical
  let t : ℝ := ((n + 1 : ℕ) : ℝ)
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hl : ENNReal.ofReal t < U.lifetime a := by
    unfold t
    rw [ENNReal.ofReal_natCast]
    exact ha
  obtain ⟨B, hB, hbound⟩ := H.bounded_fourth a t ht hl
  unfold Evolution.action
  apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero 3
    (ENNReal.ofReal_ne_zero_iff.mpr ν.property)))
  have hdom : (∫⁻ s : ℝ, (Ico 0 t).indicator (fun _ => B) s) ≠ ∞ := by
    rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
    exact ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hdom (lintegral_mono ?_)
  intro s
  change (if U.active n a s then U.criticalNorm a s ^ 4 else 0) ≤
    (Ico 0 t).indicator (fun _ => B) s
  by_cases hs : U.active n a s
  · have hst : s ∈ Ico 0 t := ⟨hs.1, hs.2.1⟩
    rw [if_pos hs, Set.indicator_of_mem hst]
    exact hbound s hst
  · rw [if_neg hs]
    exact bot_le

theorem calibrated : U.Calibrated ν :=
  fun n a => ⟨H.survives_of_finite n a, H.finite_of_survives n a⟩

theorem identify : regularityDomain (U.action ν) = U.regular :=
  U.identify H.calibrated

variable [MeasurableSpace D]

theorem measurable_finite (hm : ∀ n, MeasurableSet (U.survives n)) (n : ℕ) :
    MeasurableSet (finiteRegularity (U.action ν) n) := by
  rw [U.finite_eq H.calibrated n]
  exact hm n

theorem measurable_domain (hm : ∀ n, MeasurableSet (U.survives n)) :
    MeasurableSet (regularityDomain (U.action ν)) := by
  rw [regularityDomain_eq_iInter]
  exact MeasurableSet.iInter (H.measurable_finite hm)

end Continuation
end MMSMPhysical
end
