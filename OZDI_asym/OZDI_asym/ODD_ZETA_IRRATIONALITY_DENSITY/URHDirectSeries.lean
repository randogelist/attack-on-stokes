import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRemove

/-!
# Recover a direct Euler series from exact sparse samples

Mathlib totalizes an L-series to zero at arguments where it diverges.
A nonzero comparison at a sampled point therefore supplies convergence
at that point. No a priori abscissa bound is needed for the input.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter

theorem direct_series_of_sparse {f : ℕ → ℂ} {D : ℂ → ℂ} (hd : DirichletPart D)
    (he : ∃ᶠ j : ℕ in atTop, LSeries f (3+2*(j:ℂ)) = D (3+2*(j:ℂ)))
    {s : ℂ} (hs : 1 < s.re) : LSeriesHasSum f s (D s) := by
  obtain ⟨g, hg⟩ := hd.series.2
  simp only [inv_inv] at hg
  let x (j : ℕ) : ℝ := 3 + 2 * (j : ℝ)
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro j
    unfold x
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have sub : ∃ᶠ j : ℕ in atTop, LSeriesHasSum (f-g) (x j : ℂ) 0 := by
    refine he.mono ?_
    intro j hj
    have hcast : (x j : ℂ) = 3 + 2 * (j : ℂ) := by simp [x]
    rw [← hcast] at hj
    have hright : 1 < (x j : ℂ).re := by
      rw [Complex.ofReal_re]
      unfold x
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hf : LSeriesSummable f (x j : ℂ) := by
      by_contra hn
      exact hd.nonzero hright (hj.symm.trans (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn))
    have hz := hf.LSeriesHasSum.sub (hg _ hright)
    rwa [hj, sub_self] at hz
  obtain ⟨j,hj⟩ := sub.exists
  have ha := hj.LSeriesSummable
  have hab := ha.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hz := lseries_zero_of_frequent ha hx (sub.mono fun _ h => h.LSeries_eq)
  have ev : (fun r : ℝ => LSeries (f-g) (r:ℂ)) =ᶠ[atTop] 0 :=
    Eventually.of_forall fun r => congrFun hz (r:ℂ)
  have hc : ∀ {n : ℕ}, n ≠ 0 → f n = g n := by
    intro n hn
    exact sub_eq_zero.mp ((LSeries_eventually_eq_zero_iff'.mp ev).resolve_right hab.ne n hn)
  have hf := (LSeriesSummable_congr s hc).mpr (hg s hs).LSeriesSummable
  rw [← (hg s hs).LSeries_eq, ← LSeries_congr hc s]
  exact hf.LSeriesHasSum

#print axioms direct_series_of_sparse

end Secondgen.Admission.OddURH

end
