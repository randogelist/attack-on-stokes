import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandEstimates
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandPartition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# WX-04 from the local Euler identity and completion growth

The multiplicity count and the shrinking windows now use the same local
Euler input. Growth enters the tail estimate for the full reading. The
identification of the selected objects and their statistics is still
explicit, as are all six other arguments to the B-tier theorem.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

/-- Convert the pointwise form of the order bound in section 1 to the
dyadic circles used in the inverse-square tail estimate. -/
theorem Completion.growth_of_order {Z : ℂ → Prop} (D : Completion Z) {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 1 ≤ θ) (hlt : θ < 2)
    (hb : ∀ w : ℂ, ‖D.shifted w‖ ≤ Real.exp (C * (1 + ‖w‖)^θ)) : D.Growth := by
  have hlo : (2 : ℝ) ≤ (2 : ℝ)^θ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ
  have hhi : (2 : ℝ)^θ < 4 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    rw [Real.rpow_two] at h
    norm_num at h
    exact h
  refine ⟨C * (15 : ℝ)^θ, (2 : ℝ)^θ, by positivity, hlo, hhi, ?_⟩
  intro n w hw
  have hw' : ‖w‖ = 2 * circleRadius n := by
    simpa only [sub_zero] using mem_sphere_iff_norm.mp hw
  have hr : 1 + ‖w‖ ≤ 15 * (2 : ℝ)^n := by
    rw [hw', circleRadius]
    linarith [one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 2)]
  refine (hb w).trans (Real.exp_le_exp.mpr ?_)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr
    (zero_le_one.trans hθ)) hC).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 15) (by positivity : 0 ≤ (2 : ℝ)^n),
    Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) θ n, mul_assoc]

/-- Each compact test has a limit even without the global growth bound. -/
theorem LocalEuler.compact_limits {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}
    (h : LocalEuler D E) : D.CompactLimits E.stat :=
  compact_of_windows (fun N => (h.clusters N).window h)

theorem LocalEuler.readings_of_growth {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}
    (h : LocalEuler D E) (growth : D.Growth) :
    D.FullExpansion ∧ D.CompactLimits E.stat :=
  h.readings growth h.clusters

variable (D : ∀ g, Completion (selectedFamilies.grand.nontrivialZero g))
    (E : selectedFamilies.grand.Datum → EulerData)
    (euler : ∀ g, LocalEuler (D g) (E g))
    (growth : ∀ g, (D g).Growth)

/-- Readout using the constructed finite statistic. -/
def selected_model_h4_of_growth :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG D g)
      (arithmetic (E g).stat) :=
  selected_model_h4_of_euler D E euler growth (fun g => (euler g).clusters)

/-- Readout using the statistic already attached to each selected object. -/
def selected_h4_of_growth (matchP : TestMatch E) :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG D g) (aG g) :=
  selected_h4_of_euler D E euler growth (fun g => (euler g).clusters) matchP

include euler growth

theorem selected_growth_budget_iff (matchP : TestMatch E) :
    (∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG D g j - aG g j) ≤ 1) ↔
      ∀ g, WX06.MeanTest (bG g) (fG D g) (aG g) :=
  WX06.selected_grand_iff_meanTest (bG := bG) (fG := fG D) (aG := aG)
    (selected_h4_of_growth D E euler growth matchP)

theorem selected_root_of_growth {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (matchP : TestMatch E)
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG D g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root (bG := bG) (fG := fG D) (aG := aG) (bM := bM) (fM := fM) (aM := aM)
    h1 h2 h3 (selected_h4_of_growth D E euler growth matchP) h5 h6 h7

#print axioms Disk.nonvanishing
#print axioms Disk.branch
#print axioms Disk.divide
#print axioms Disk.multiplicity
#print axioms Completion.finite_sites
#print axioms Completion.isolating_disk
#print axioms Disk.partition
#print axioms Approximation.clusters_exist
#print axioms Completion.growth_of_order
#print axioms LocalEuler.clusters
#print axioms LocalEuler.compact_limits
#print axioms LocalEuler.readings_of_growth
#print axioms selected_model_h4_of_growth
#print axioms selected_h4_of_growth
#print axioms selected_growth_budget_iff
#print axioms selected_root_of_growth

end Secondgen.Admission.OddURH.GrandReadout

end
