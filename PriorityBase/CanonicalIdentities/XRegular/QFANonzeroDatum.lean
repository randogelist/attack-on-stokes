import XRegular.QNSEDPhysicalRestart

namespace AttackOnStokes.QFAEquivalence3

open MeasureTheory MethbokeAddon.QuasiFeffermanA

/-- A compactly supported solenoidal Schwartz field agreeing with a nonzero
constant on the unit ball has a nonzero full-volume physical H¹ velocity. -/
theorem exists_ne_zero_physicalH1Sigma : ∃ d : PhysicalH1Sigma, d.val 0 ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : Space)
  have hdiv : ∀ x, ModifiedNSE.Euclidean.divergence (fun _ : Space => v) x = 0 := by
    intro x
    simp [ModifiedNSE.Euclidean.divergence, ModifiedNSE.Euclidean.spatialDerivative]
  obtain ⟨a, hagree, _⟩ := D1Transfer.Localization.exists_localized_datum
    (fun _ : Space => v) contDiff_const hdiv (by norm_num : (0 : ℝ) < 1)
  refine ⟨schwartzToPhysicalH1Sigma a.value (localizedDatum_solenoidal a), ?_⟩
  intro h
  have hz : a.value.toLp 2 volume = 0 := h
  have hae := a.value.coeFn_toLp 2 volume
  rw [hz] at hae
  have hfun : (fun x : Space => a.value x) = fun _ => 0 :=
    Measure.eq_of_ae_eq (hae.symm.trans (Lp.coeFn_zero _ _ _)) a.value.continuous continuous_const
  have ha0 : a.value 0 = v := hagree (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))
  exact hv (ha0.symm.trans (congrFun hfun 0))

end AttackOnStokes.QFAEquivalence3
