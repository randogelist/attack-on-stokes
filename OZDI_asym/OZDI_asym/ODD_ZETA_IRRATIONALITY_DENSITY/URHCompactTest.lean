import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHReadout

/-!
# Compactly supported tests at odd arguments

The test equals the resolvent weight on [-N,N], tapers to zero in
the next unit interval on each side, and is everywhere a minorant.
Dominated convergence is used separately at each fixed anchor.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly LanglandsAssembly.PLSIAxiomatic
open scoped Topology

def taper (N : ℕ) (t : ℝ) : ℝ := min 1 (max 0 ((N:ℝ) + 1 - |t|))

theorem oddAnchor_pos (j : ℕ) : 0 < oddAnchor j := by
  unfold oddAnchor
  positivity

theorem taper_bounds (N : ℕ) (t : ℝ) : 0 ≤ taper N t ∧ taper N t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

def oddTest (j N : ℕ) : TestFunction where
  toFun := fun t => taper N t * criticalResolventWeight (oddAnchor j) t
  continuous_toFun := by
    have hw : Continuous (criticalResolventWeight (oddAnchor j)) := by
      unfold criticalResolventWeight
      have hb := oddAnchor_pos j
      exact continuous_const.div (by fun_prop) (fun t => by positivity)
    exact (show Continuous (taper N) by unfold taper; fun_prop).mul hw
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -((N : ℝ)+1)) (b := (N:ℝ)+1)) ?_
    intro t ht
    have h : (N:ℝ) + 1 < |t| := lt_of_not_ge (fun h => ht (abs_le.mp h))
    have hz : taper N t = 0 := by
      unfold taper
      rw [max_eq_left (sub_nonpos.mpr h.le), min_eq_right zero_le_one]
    exact (congrArg (fun x => x * criticalResolventWeight (oddAnchor j) t) hz).trans (zero_mul _)

theorem oddTest_bounds (j N : ℕ) (t : ℝ) :
    0 ≤ oddTest j N t ∧ oddTest j N t ≤ criticalResolventWeight (oddAnchor j) t := by
  have hw : 0 ≤ criticalResolventWeight (oddAnchor j) t :=
    div_nonneg (oddAnchor_pos j).le (by positivity)
  exact ⟨mul_nonneg (taper_bounds N t).1 hw, mul_le_of_le_one_left hw (taper_bounds N t).2⟩

theorem oddTest_tendsto (j : ℕ) (t : ℝ) :
    Tendsto (fun N => oddTest j N t) atTop (𝓝 (criticalResolventWeight (oddAnchor j) t)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)] with N hN
  have hn : 1 ≤ (N:ℝ) + 1 - |t| := by linarith
  change _ = taper N t * _
  rw [taper, min_eq_left (hn.trans (le_max_right _ _)), one_mul]

def testIntegral (D : PoissonLelong.Datum) (j N : ℕ) : ℝ :=
  ∫ t : ℝ, oddTest j N t ∂(criticalTraceMeasure D)

theorem testIntegral_le {D : PoissonLelong.Datum} {j : ℕ}
    (H : ResolventDecomposition D (oddAnchor j)) (N : ℕ) :
    testIntegral D j N ≤ criticalResolvent D (oddAnchor j) := by
  have hi : Integrable (fun t => oddTest j N t) (criticalTraceMeasure D) := by
    refine H.critical_integrable.mono' (oddTest j N).continuous.aestronglyMeasurable ?_
    exact ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (oddTest_bounds j N t).1]
      exact (oddTest_bounds j N t).2
  exact integral_mono hi H.critical_integrable (fun t => (oddTest_bounds j N t).2)

theorem testIntegral_tendsto {D : PoissonLelong.Datum} {j : ℕ}
    (H : ResolventDecomposition D (oddAnchor j)) :
    Tendsto (testIntegral D j) atTop (𝓝 (criticalResolvent D (oddAnchor j))) := by
  refine tendsto_integral_of_dominated_convergence
    (F := fun N t => oddTest j N t) (f := criticalResolventWeight (oddAnchor j))
    (criticalResolventWeight (oddAnchor j))
    (fun N => (oddTest j N).continuous.aestronglyMeasurable) H.critical_integrable
    (fun N => ae_of_all _ fun t => ?_) (ae_of_all _ (oddTest_tendsto j))
  rw [Real.norm_of_nonneg (oddTest_bounds j N t).1]
  exact (oddTest_bounds j N t).2

#print axioms oddTest
#print axioms testIntegral_le
#print axioms testIntegral_tendsto

end Secondgen.Admission.OddURH

end
