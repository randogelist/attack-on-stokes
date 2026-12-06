import Frontdoor.ConcreteAdmission
import Frontdoor.LocalizationEdge

/-!
# Specializing the project core to concrete integer residuals

The generic arithmetic/topology input is used only after the actual clipped
cubic system has been admitted. The weight cutoff converts its quantitative
residual into the polynomial envelope consumed by the existing irrationality
edge. The initial residual then gives the actual reciprocal interval.

Dependency: `AX_GENERAL_WITNESSED_FRONTIER_CORE`.
Static source candidate; native verification is pending.
-/

namespace NumberTheory.Frontdoor

theorem residual_of_project_core (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ 1) (c : ℕ → ℕ) (hc : Admissible b s c)
    (n : ℕ) :
    0 < (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ∧
      (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ≤
        2 / ((n : ℝ) + 3)^2 := by
  have hS := cubicSystem_admitted b hb s hs ht
  have core := General.AX_GENERAL_WITNESSED_FRONTIER_CORE (cubicSystem b s) hS
  have hc' : General.Admissible (cubicSystem b s) c :=
    (cubicSystem_admissible b s c).2 hc
  have hres := core.residual c hc' n
  have hres' :
      0 < (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ∧
        (denom b n : ℝ) * value b c - (prefixNum b c n : ℝ) ≤
          2 / (weight b s n : ℝ) := by
    simpa only [cubicSystem_value, cubicSystem_prefixNum, Int.cast_natCast]
      using hres
  have hcutN : (n + 3)^2 ≤ weight b s n :=
    cutoff_le_weight b s n (cubic_cutoff b hb n)
  have hcutR : ((n : ℝ) + 3)^2 ≤ (weight b s n : ℝ) := by
    exact_mod_cast hcutN
  have hsquare : (0 : ℝ) < ((n : ℝ) + 3)^2 := by positivity
  have hw : (0 : ℝ) < (weight b s n : ℝ) := hsquare.trans_le hcutR
  have hbound : (2 : ℝ) / (weight b s n : ℝ) ≤
      2 / ((n : ℝ) + 3)^2 := by
    apply (div_le_div_iff₀ hw hsquare).2
    nlinarith only [hcutR]
  exact ⟨hres'.1, hres'.2.trans hbound⟩

theorem localized_of_project_core (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ 1) (c : ℕ → ℕ) (hc : Admissible b s c) :
    value b c ∈ Set.Ioo (1 / ((b : ℝ) + 1)) (1 / (b : ℝ)) := by
  have hzero := residual_of_project_core b hb s hs ht c hc 0
  norm_num [prefixNum] at hzero
  exact located_of_initial_residual b hb (value b c) hzero

end NumberTheory.Frontdoor
