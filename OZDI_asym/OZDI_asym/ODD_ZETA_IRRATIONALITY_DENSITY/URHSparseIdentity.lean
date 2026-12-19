import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInterpolation
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# Uniqueness from an unbounded set of odd samples

After the preceding coefficients vanish, multiplying an L-series by
the next index to the real argument recovers the next coefficient in
the limit. An unbounded sequence of exact zeros forces that limit to
be zero. No estimate for the spacing of the zeros is needed.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter
open scoped Topology

private theorem coefficients_zero_of_frequent {d : ℕ → ℂ}
    (h₀ : d 0 = 0) {s : ℂ} (ha : LSeriesSummable d s)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (he : ∃ᶠ j : ℕ in atTop, LSeries d (x j : ℂ) = 0) : d = 0 := by
  have hab : LSeries.abscissaOfAbsConv d < ⊤ :=
    ha.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  funext n
  change d n = 0
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h₀
    | succ n =>
      have hinit : ∀ m ≤ n, d m = 0 := fun m hm => ih m (Nat.lt_succ_of_le hm)
      have ht := (LSeries.tendsto_cpow_mul_atTop hinit hab).comp hx
      by_contra hn
      obtain ⟨j, hj, hne⟩ := (he.and_eventually (ht.eventually_ne hn)).exists
      exact hne (by simp only [Function.comp_apply, hj, mul_zero])

/-- Since the zeroth coefficient contributes no term, it may be set to zero. -/
theorem lseries_zero_of_frequent {f : ℕ → ℂ} {s : ℂ} (hs : LSeriesSummable f s)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (he : ∃ᶠ j : ℕ in atTop, LSeries f (x j : ℂ) = 0) : LSeries f = 0 := by
  let d : ℕ → ℂ := fun n => if n = 0 then 0 else f n
  have hd : ∀ {n}, n ≠ 0 → d n = f n := fun {n} hn => by simp [d, hn]
  have hsum : LSeriesSummable d s := (LSeriesSummable_congr s hd).mpr hs
  have hdf : LSeries d = LSeries f := funext (LSeries_congr hd)
  rw [← hdf] at he ⊢
  have hz : d = 0 := coefficients_zero_of_frequent (by simp [d]) hsum hx he
  rw [hz, LSeries_zero]

theorem inverse_eq_of_frequent {F G : ℂ → ℂ}
    (hf : HasInverseSeries F) (hg : HasInverseSeries G)
    (he : ∃ᶠ j : ℕ in atTop, samples F j = samples G j)
    {s : ℂ} (hs : 1 < s.re) : F s = G s := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨g, hg⟩ := hg
  let x (j : ℕ) : ℝ := 3 + 2 * (j : ℝ)
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro j
    unfold x
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hz : ∃ᶠ j : ℕ in atTop, LSeries (f - g) (x j : ℂ) = 0 := by
    refine he.mono ?_
    intro j hj
    have hright : 1 < (x j : ℂ).re := by
      rw [Complex.ofReal_re]
      unfold x
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hcast : (x j : ℂ) = 3 + 2 * (j : ℂ) := by simp [x]
    rw [(LSeriesHasSum.sub (hf _ hright) (hg _ hright)).LSeries_eq, sub_eq_zero, hcast]
    exact hj
  have hd := LSeriesHasSum.sub (hf s hs) (hg s hs)
  have hzero := lseries_zero_of_frequent hd.LSeriesSummable hx hz
  have heq := hd.LSeries_eq
  rw [hzero, Pi.zero_apply] at heq
  simpa only [inv_inv] using congrArg (fun z : ℂ => z⁻¹) (sub_eq_zero.mp heq.symm)

#print axioms lseries_zero_of_frequent
#print axioms inverse_eq_of_frequent

end Secondgen.Admission.OddURH

end
