import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMCell

/-!
The unit-interval identities telescope at the integers. Passing to the
limit on Re w > 1 uses the ordinary zeta series and one improper integral.
-/

noncomputable section
namespace BKQ
open Filter MeasureTheory Set
open scoped Topology

private theorem emAt_interval (w : ℂ) (hw : 1 < w.re) (N : ℕ) (hN : 16 ≤ N) :
    emAt w N - diskEM w = -(emRising w 12 / ((12 : ℕ).factorial : ℂ)) *
      ∫ x : ℝ in (16 : ℝ)..(N : ℝ), emIntegrand w x := by
  have hg := emIntegrand_int w (by linarith)
  induction N, hN using Nat.le_induction with
  | base => simp [emAt_sixteen]
  | succ N hN ih =>
    have hn : (16 : ℝ) ≤ N := by exact_mod_cast hN
    have hu : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have ha : IntervalIntegrable (emIntegrand w) volume 16 (N : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).mpr
        (hg.mono_set Ioc_subset_Ioi_self)
    have hb : IntervalIntegrable (emIntegrand w) volume (N : ℝ) ((N : ℝ) + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
        (hg.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hn)))
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals ha hb,
      mul_add, ← ih, ← emAt_step w hw N hN]
    abel

theorem emAt_right (w : ℂ) (hw : 1 < w.re) :
    riemannZeta w - diskEM w =
      -(emRising w 12 / ((12 : ℕ).factorial : ℂ)) * emIntegral w := by
  have ht : Tendsto (fun n : ℕ => ∫ x : ℝ in (16 : ℝ)..(n : ℝ), emIntegrand w x)
      atTop (𝓝 (emIntegral w)) :=
    intervalIntegral_tendsto_integral_Ioi 16 (emIntegrand_int w (by linarith))
      tendsto_natCast_atTop_atTop
  have hleft := (emAt_limit w hw).sub_const (diskEM w)
  have hright := ht.const_mul (-(emRising w 12 / ((12 : ℕ).factorial : ℂ)))
  apply tendsto_nhds_unique (hleft.congr' ?_) hright
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with N hN
  exact emAt_interval w hw N hN

end BKQ
end
