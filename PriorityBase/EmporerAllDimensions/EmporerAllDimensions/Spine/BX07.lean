import EmporerAllDimensions.Spine.BX03
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # BX07. Finite inputs for exactly transverse fields

Continuation uses real analyticity and almost-everywhere vanishing on an
open set. Finite coefficient recovery uses the ordinary torus transform.
The array operator identification and weighted density remain open.
-/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace EmporerAllDimensions.BX07

variable {d b : ℕ}

def phase : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem phase_ne_zero : phase ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-! ## The shift argument in an arbitrary Euclidean coordinate -/

def shift (t : Fin b → ℝ) (h : Fin b) : Fin b → ℝ :=
  fun j => t j + if j = h then 1 else 0

theorem shift_cast (t : Fin b → ℝ) (h j : Fin b) :
    (shift t h j : ℂ) = (t j : ℂ) + if j = h then 1 else 0 := by
  by_cases hj : j = h <;> simp [shift, hj]

def mode (n : Fin b → ℤ) (t : Fin b → ℝ) : ℂ :=
  Complex.exp (-(∑ j, (n j : ℂ) * (t j : ℂ)) * phase)

theorem mode_shift (n : Fin b → ℤ) (t : Fin b → ℝ) (h : Fin b) :
    mode n (shift t h) = mode n t := by
  have hs : (∑ j, (n j : ℂ) * (shift t h j : ℂ)) =
      (∑ j, (n j : ℂ) * (t j : ℂ)) + (n h : ℂ) := by
    simp [shift_cast, mul_add, Finset.sum_add_distrib, mul_ite]
  unfold mode
  rw [hs, neg_add, add_mul, Complex.exp_add]
  have hp : Complex.exp (-(n h : ℂ) * phase) = 1 := by
    simpa only [phase, Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-(n h))
  rw [hp, mul_one]

def cell (S : Finset (Fin b → ℤ)) (A : (Fin b → ℤ) → Fin d → ℂ)
    (t : Fin b → ℝ) (i : Fin d) : ℂ :=
  ∑ n ∈ S, A n i * mode n t

theorem cell_shift (S : Finset (Fin b → ℤ)) (A : (Fin b → ℤ) → Fin d → ℂ)
    (t : Fin b → ℝ) (h : Fin b) : cell S A (shift t h) = cell S A t := by
  funext i
  simp only [cell, mode_shift]

/-- The injection into the Euclidean coordinates is supplied by the caller.
The cancellation works for any placement of the Euclidean axes. -/
def cellDot (k : Fin d → ℤ) (axes : Fin b → Fin d)
    (t : Fin b → ℝ) (v : Fin d → ℂ) : ℂ :=
  (∑ i, (k i : ℂ) * v i) + ∑ j, (t j : ℂ) * v (axes j)

theorem cellDot_shift (k : Fin d → ℤ) (axes : Fin b → Fin d)
    (t : Fin b → ℝ) (v : Fin d → ℂ) (h : Fin b) :
    cellDot k axes (shift t h) v = cellDot k axes t v + v (axes h) := by
  simp [cellDot, shift_cast, add_mul, Finset.sum_add_distrib, ite_mul, add_assoc]

private theorem coord_analytic (j : Fin b) (t : Fin b → ℝ) :
    AnalyticAt ℝ (fun s : Fin b → ℝ => (s j : ℂ)) t := by
  let L : (Fin b → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  exact (Complex.ofRealCLM.comp L).analyticAt t

private theorem sum_analytic {ι : Type*} (S : Finset ι) (f : ι → (Fin b → ℝ) → ℂ)
    {t : Fin b → ℝ} (hf : ∀ i ∈ S, AnalyticAt ℝ (f i) t) :
    AnalyticAt ℝ (fun s => ∑ i ∈ S, f i s) t := by
  have he : (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, f i := by
    funext s
    simp only [Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum S hf

theorem mode_analytic (n : Fin b → ℤ) (t : Fin b → ℝ) : AnalyticAt ℝ (mode n) t := by
  have hd : AnalyticAt ℝ (fun s : Fin b → ℝ => ∑ j, (n j : ℂ) * (s j : ℂ)) t :=
    sum_analytic Finset.univ (fun j s => (n j : ℂ) * (s j : ℂ))
      (fun j _ => (analyticAt_const (v := (n j : ℂ))).mul (coord_analytic j t))
  have hexp : AnalyticOnNhd ℝ Complex.exp Set.univ := analyticOnNhd_cexp.restrictScalars
  exact (hexp _ (Set.mem_univ _)).comp (hd.neg.mul (analyticAt_const (v := phase)))

theorem cellDot_analytic (k : Fin d → ℤ) (axes : Fin b → Fin d)
    (S : Finset (Fin b → ℤ)) (A : (Fin b → ℤ) → Fin d → ℂ) :
    AnalyticOnNhd ℝ (fun t => cellDot k axes t (cell S A t)) Set.univ := by
  intro t _
  have hv (i : Fin d) : AnalyticAt ℝ (fun s => cell S A s i) t :=
    sum_analytic S (fun n s => A n i * mode n s)
      (fun n _ => (analyticAt_const (v := A n i)).mul (mode_analytic n t))
  have h₁ := sum_analytic (t := t) Finset.univ (fun i s => (k i : ℂ) * cell S A s i)
    (fun i _ => (analyticAt_const (v := (k i : ℂ))).mul (hv i))
  have h₂ := sum_analytic (t := t) Finset.univ (fun j s => (s j : ℂ) * cell S A s (axes j))
    (fun j _ => (coord_analytic j t).mul (hv (axes j)))
  exact h₁.add h₂

/-- Continue the equation from any nonempty open subset of the frequency cell. -/
theorem continue_from_open {f : (Fin b → ℝ) → ℂ}
    {μ : Measure (Fin b → ℝ)} [Measure.IsOpenPosMeasure μ]
    {U : Set (Fin b → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (ha : AnalyticOnNhd ℝ f Set.univ) (hz : f =ᵐ[μ.restrict U] 0) :
    ∀ t, f t = 0 := by
  obtain ⟨x, hx⟩ := hne
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (ha t (Set.mem_univ _)).continuousAt
  have he : Set.EqOn f 0 U :=
    Measure.eqOn_open_of_ae_eq hz hU hc.continuousOn continuousOn_const
  have hlocal : f =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun _ ht => he ht
  have hg := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ x) hlocal
  exact fun t => hg (Set.mem_univ t)

/-- After continuation from the open cube, every noncompact component vanishes. -/
theorem finite_cell_obstruction (k : Fin d → ℤ) (axes : Fin b → Fin d)
    (S : Finset (Fin b → ℤ)) (A : (Fin b → ℤ) → Fin d → ℂ)
    (continued : ∀ t, cellDot k axes t (cell S A t) = 0)
    (t : Fin b → ℝ) (h : Fin b) : cell S A t (axes h) = 0 := by
  have hs := continued (shift t h)
  rw [cell_shift, cellDot_shift, continued t, zero_add] at hs
  exact hs

theorem euclidean_cell_zero (k : Fin d → ℤ)
    (S : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Fin d → ℂ)
    (continued : ∀ t, cellDot k id t (cell S A t) = 0) : cell S A = 0 := by
  funext t h
  exact finite_cell_obstruction k id S A continued t h

theorem finite_cell_obstruction_ae (k : Fin d → ℤ) (axes : Fin b → Fin d)
    (S : Finset (Fin b → ℤ)) (A : (Fin b → ℤ) → Fin d → ℂ)
    {μ : Measure (Fin b → ℝ)} [Measure.IsOpenPosMeasure μ]
    {U : Set (Fin b → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (ht : (fun t => cellDot k axes t (cell S A t)) =ᵐ[μ.restrict U] 0)
    (t : Fin b → ℝ) (h : Fin b) : cell S A t (axes h) = 0 :=
  finite_cell_obstruction k axes S A
    (continue_from_open hU hne (cellDot_analytic k axes S A) ht) t h

section FiniteRecovery

open UnitAddTorus AttackOnStokes.Bridges.D2_TORUS

private theorem mode_at_neg (n : Lattice b) (t : Residual b) :
    mode n (-t) = mFourier n (BX03.torusPoint t) := by
  rw [← BX03.character_eq, BX03.character, mode, neg_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  apply congrArg Complex.exp
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.neg_apply, Complex.ofReal_neg, phase]
  ring

/-- Recover raw coefficients, using only the actual support condition.
The torus integral is evaluated on lifts so no choice of representatives
is needed for the residual coordinate. -/
theorem finite_cell_coeff_zero (S : Finset (Lattice b))
    (A : Lattice b → Fin d → ℂ) (hs : ∀ n ∉ S, A n = 0)
    (i : Fin d) (hz : ∀ t, cell S A t i = 0) (n : Lattice b) : A n i = 0 := by
  let c : Frequency b → ℂ := fun l => A l i
  have hc : Summable (fun l => ‖c l‖) := by
    apply summable_of_ne_finset_zero (s := S)
    intro l hl
    simp [c, hs l hl]
  have hw (t : Residual b) : wave c (BX03.torusPoint t) = 0 := by
    rw [wave_apply hc, tsum_eq_sum (s := S)
      (f := fun l => mFourier l (BX03.torusPoint t) * c l) (fun l hl => by simp [c, hs l hl])]
    simpa only [cell, mode_at_neg, c, mul_comm] using hz (-t)
  change c n = 0
  rw [← coefficient_wave hc n, mFourierCoeff_eq_integral _ n (0 : Residual b)]
  have hzero : (fun t : Residual b =>
      mFourier (-n) (BX03.torusPoint t) • wave c (BX03.torusPoint t)) = 0 := by
    funext t
    simp only [hw, smul_zero, Pi.zero_apply]
  change (∫ t in {t : Residual b | ∀ i, t i ∈ Set.Ioc ((0 : Residual b) i)
      ((0 : Residual b) i + 1)}, mFourier (-n) (BX03.torusPoint t) •
        wave c (BX03.torusPoint t)) = 0
  rw [hzero]
  simp

theorem finite_euclidean_zero (k : Lattice d) (S : Finset (Lattice d))
    (A : Lattice d → Fin d → ℂ) (hs : ∀ n ∉ S, A n = 0)
    {μ : Measure (Residual d)} [Measure.IsOpenPosMeasure μ]
    {U : Set (Residual d)} (hU : IsOpen U) (hne : U.Nonempty)
    (ht : (fun t => cellDot k id t (cell S A t)) =ᵐ[μ.restrict U] 0) : A = 0 := by
  funext n i
  exact finite_cell_coeff_zero S A hs i
    (fun t => finite_cell_obstruction_ae k id S A hU hne ht t i) n

end FiniteRecovery

/-! ## Equation (18) for commuting multipliers -/

section Operators

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def velocity (X : Fin d → V →ₗ[ℂ] V) (F : Fin d → Fin d → V) (i : Fin d) : V :=
  phase • ∑ j, X j (F i j)

theorem velocity_transverse (X : Fin d → V →ₗ[ℂ] V)
    (commute : ∀ i j z, X i (X j z) = X j (X i z))
    (F : Fin d → Fin d → V) (skew : ∀ i j, F i j = -F j i) :
    (∑ i, X i (velocity X F i)) = 0 := by
  let T := ∑ i, ∑ j, X i (X j (F i j))
  have hneg : T = -T := by
    dsimp only [T]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [skew j i, map_neg, map_neg, commute j i]
  have hz : (2 : ℂ) • T = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  have hT : T = 0 := by
    calc
      T = (2 : ℂ)⁻¹ • ((2 : ℂ) • T) := (inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) T).symm
      _ = 0 := by rw [hz, smul_zero]
  simp only [velocity, map_smul, map_sum, ← Finset.smul_sum]
  exact (congrArg (fun z : V => phase • z) hT).trans (smul_zero phase)

end Operators

/-! ## Pointwise recovery before the cutoff is removed -/

def radiusSq (ξ : Fin d → ℝ) : ℝ := ∑ j, (ξ j) ^ 2

def potential (ε : ℝ) (ξ : Fin d → ℝ) (u : Fin d → ℂ) (i j : Fin d) : ℂ :=
  if ε ^ 2 < radiusSq ξ then
    ((ξ j : ℂ) * u i - (ξ i : ℂ) * u j) / (phase * (radiusSq ξ : ℂ))
  else 0

theorem potential_skew (ε : ℝ) (ξ : Fin d → ℝ) (u : Fin d → ℂ) (i j : Fin d) :
    potential ε ξ u i j = -potential ε ξ u j i := by
  unfold potential
  split
  · rw [← neg_div, neg_sub]
  · simp

theorem potential_recovery (ε : ℝ) (ξ : Fin d → ℝ) (u : Fin d → ℂ)
    (ht : (∑ j, (ξ j : ℂ) * u j) = 0) (i : Fin d) :
    phase * (∑ j, (ξ j : ℂ) * potential ε ξ u i j) =
      if ε ^ 2 < radiusSq ξ then u i else 0 := by
  by_cases h : ε ^ 2 < radiusSq ξ
  · have hr : (radiusSq ξ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_of_le_of_lt (sq_nonneg ε) h).ne'
    have hnum : (∑ j, (ξ j : ℂ) * ((ξ j : ℂ) * u i - (ξ i : ℂ) * u j)) =
        (radiusSq ξ : ℂ) * u i := by
      calc
        _ = ∑ j, ((ξ j : ℂ) ^ 2 * u i - (ξ i : ℂ) * ((ξ j : ℂ) * u j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ht,
            mul_zero, sub_zero]
          simp [radiusSq]
    simp only [potential, if_pos h, ← mul_div_assoc]
    rw [← Finset.sum_div, hnum, ← mul_div_assoc]
    apply (div_eq_iff (mul_ne_zero phase_ne_zero hr)).mpr
    ring
  · simp [potential, h]

end EmporerAllDimensions.BX07
