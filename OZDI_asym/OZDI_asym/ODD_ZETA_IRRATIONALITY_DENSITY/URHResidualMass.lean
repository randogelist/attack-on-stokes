import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRemove

/-!
# A coefficient test after removing the Dirichlet part

The absolute mass of the residual coefficients, weighted by 1/√n,
may be estimated on sets of cutoffs of positive lower logarithmic density.
This suffices for absolute convergence strictly to the right of one half.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter

def residualMass (g : ℕ → ℂ) (k : ℕ) : ℝ :=
  ‖g (k+1)‖ / ((k:ℝ)+1)^(1/2:ℝ)

def MassTest (g : ℕ → ℂ) (N : ℕ) (w : ℝ) : Prop :=
  (∑ k ∈ Finset.range N, residualMass g k) ≤ w

theorem residual_summable {g : ℕ → ℂ} (h : FrequentTest (MassTest g))
    {s : ℂ} (hs : 1/2 < s.re) : LSeriesSummable g s := by
  have hn : ∀ i, 0 ≤ residualMass g i := fun i => by unfold residualMass; positivity
  have hu := prefix_of_frequent_direct hn h
  have ha := subpower_summable hn hu (sub_pos.mpr hs)
  unfold LSeriesSummable
  rw [← summable_nat_add_iff 1, ← summable_norm_iff]
  refine ha.congr ?_
  intro k
  rw [residualMass, LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero k),
    Nat.cast_add, Nat.cast_one]
  let x := (k:ℝ)+1
  have hp : 0 < x := by unfold x; positivity
  change x ^ (-(s.re - 1/2)) * (‖g (k+1)‖ / x ^ (1/2:ℝ)) = ‖g (k+1)‖ / x ^ s.re
  rw [div_eq_mul_inv ‖g (k+1)‖, div_eq_mul_inv ‖g (k+1)‖,
    ← Real.rpow_neg hp.le, ← Real.rpow_neg hp.le, mul_left_comm,
    ← Real.rpow_add hp, show -(s.re-1/2) + -(1/2:ℝ) = -s.re by ring]

theorem quarter_of_half_series {g : ℕ → ℂ}
    (h : ∀ s : ℂ, 1/2 < s.re → LSeriesSummable g s) :
    Quarter (samples (fun s => (LSeries g s)⁻¹)) := by
  intro x hx hx'
  have hz : 1/2 < (3-2*(x:ℂ)).re := by
    simp
    linarith
  have ht := interpolate (g := g) (f := samples (fun s => (LSeries g s)⁻¹))
    (zero_lt_one.trans_le hx) (fun j => by
      rw [samples, inv_inv]
      exact (h _ (by simp; linarith [Nat.cast_nonneg (α := ℝ) j])).LSeriesHasSum)
    (h _ hz).LSeriesHasSum
  exact ht.summable.norm

theorem right_of_residual_mass {F D : ℂ → ℂ} (hf : RegularRight F)
    (hd : DirichletPart D) {g : ℕ → ℂ}
    (he : ∃ᶠ j : ℕ in atTop,
      D (3+2*(j:ℂ)) / F (3+2*(j:ℂ)) = LSeries g (3+2*(j:ℂ)))
    (hm : FrequentTest (MassTest g))
    {s : ℂ} (hs : 1/2 < s.re) (hn : s ≠ 1) : F s ≠ 0 := by
  have h : ∀ z : ℂ, 1/2 < z.re → LSeriesSummable g z :=
    fun z hz => residual_summable hm hz
  have hg : HasInverseSeries (fun z => (LSeries g z)⁻¹) := by
    refine ⟨g, fun z hz => ?_⟩
    rw [inv_inv]
    exact (h z (by linarith)).LSeriesHasSum
  apply right_of_remainder hf hd hg _ (quarter_of_half_series h) hs hn
  simpa only [Matches, samples, inv_inv] using he

#print axioms residual_summable
#print axioms quarter_of_half_series
#print axioms right_of_residual_mass

end Secondgen.Admission.OddURH

end
