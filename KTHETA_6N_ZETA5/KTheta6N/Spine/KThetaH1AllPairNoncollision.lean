import KTheta6N.Spine.MoEnergyAmend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
Candidate theorem: all frozen circle/arcsine atom curves are pairwise distinct
almost everywhere, for any n, any x, any nonzero smoothing radius.  Handles
self pairs, overlap, coincident supports and tangencies.  This is NOT a proof
of logarithmic integrability or of H1; no Lean execution or audit has occurred.
-/

open MeasureTheory

namespace KTheta.H1AllPairNoncollision
noncomputable section

/-- Every level set of sine on the real line is countable. -/
theorem sin_level_countable (b : ℝ) : Set.Countable {t : ℝ | Real.sin t = b} := by
  by_cases h : ∃ a : ℝ, Real.sin a = b
  · obtain ⟨a, ha⟩ := h
    let f : ℤ → ℝ := fun k => 2 * (k : ℝ) * Real.pi + a
    let g : ℤ → ℝ := fun k => (2 * (k : ℝ) + 1) * Real.pi - a
    refine ((Set.countable_range f).union (Set.countable_range g)).mono ?_
    intro t ht
    have heq : Real.sin a = Real.sin t := ha.trans ht.symm
    obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp heq
    · left
      exact ⟨k, hk.symm⟩
    · right
      exact ⟨k, hk.symm⟩
  · refine Set.countable_empty.mono ?_
    intro t ht
    exact (h ⟨t, ht⟩).elim

/-- Every level set of cosine on the real line is countable. -/
theorem cos_level_countable (b : ℝ) : Set.Countable {t : ℝ | Real.cos t = b} := by
  by_cases h : ∃ a : ℝ, Real.cos a = b
  · obtain ⟨a, ha⟩ := h
    let f : ℤ → ℝ := fun k => 2 * (k : ℝ) * Real.pi + a
    let g : ℤ → ℝ := fun k => 2 * (k : ℝ) * Real.pi - a
    refine ((Set.countable_range f).union (Set.countable_range g)).mono ?_
    intro t ht
    have heq : Real.cos a = Real.cos t := ha.trans ht.symm
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp heq
    · left
      exact ⟨k, hk.symm⟩
    · right
      exact ⟨k, hk.symm⟩
  · refine Set.countable_empty.mono ?_
    intro t ht
    exact (h ⟨t, ht⟩).elim

set_option maxRecDepth 4096 in
/-- Every actual comparison radius is strictly positive. -/
theorem comparison_radius_pos (j : Fin 10) : 0 < MoEnergyAmend.comparisonRadius j := by
  fin_cases j <;> norm_num [MoEnergyAmend.comparisonRadius, Frontier.Arch.radii]

/-- Each actual atom curve has countable fibres when eps is nonzero. -/
theorem atom_fibre_countable (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ)
    (heps : eps ≠ 0) (k : Fin (6*n) ⊕ Fin 10) (w : ℂ) :
    Set.Countable {t : ℝ | MoEnergyAmend.atomCurve n x eps k t = w} := by
  cases k with
  | inl i =>
      refine (sin_level_countable (w.im / eps)).mono ?_
      intro t ht
      have hnode_im : (((x i : ℂ)^2)).im = 0 := by
        simp [pow_two, Complex.mul_im]
      have him : eps * Real.sin t = w.im := by
        have h := congrArg Complex.im ht
        simpa [MoEnergyAmend.atomCurve, Complex.add_im, Complex.mul_im, hnode_im] using h
      change Real.sin t = w.im / eps
      apply (eq_div_iff heps).2
      nlinarith only [him]
  | inr j =>
      let d : ℝ := (MoEnergyAmend.comparisonRadius j)^2 / 2
      have hd : 0 < d := by
        dsimp [d]
        have hr := comparison_radius_pos j
        positivity
      refine (cos_level_countable (w.re / d - 1)).mono ?_
      intro t ht
      change (((MoEnergyAmend.comparisonRadius j)^2 / 2 *
        (1 + Real.cos t) : ℝ) : ℂ) = w at ht
      have hre : d * (1 + Real.cos t) = w.re := by
        have h := congrArg Complex.re ht
        simpa only [Complex.ofReal_re, d] using h
      have hquot : 1 + Real.cos t = w.re / d := by
        apply (eq_div_iff hd.ne').2
        nlinarith only [hre]
      change Real.cos t = w.re / d - 1
      linarith only [hquot]

/-- For any ordered pair of actual atoms the curves differ a.e. under the
actual product measure.  This proves the noncollision input only. -/
theorem all_atom_pairs_ae_ne (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ)
    (heps : eps ≠ 0) (k l : Fin (6*n) ⊕ Fin 10) :
    ∀ᵐ p ∂(Stage3.Arch.ZeroMass.μcirc.prod Stage3.Arch.ZeroMass.μcirc),
      MoEnergyAmend.atomCurve n x eps k p.1 ≠ MoEnergyAmend.atomCurve n x eps l p.2 := by
  have hcont : Continuous (fun p : ℝ × ℝ =>
      MoEnergyAmend.atomCurve n x eps k p.1 - MoEnergyAmend.atomCurve n x eps l p.2) :=
    ((MoEnergyAmend.atomCurve_continuous n x eps k).comp continuous_fst).sub
      ((MoEnergyAmend.atomCurve_continuous n x eps l).comp continuous_snd)
  have hmeas : MeasurableSet {p : ℝ × ℝ |
      MoEnergyAmend.atomCurve n x eps k p.1 ≠ MoEnergyAmend.atomCurve n x eps l p.2} := by
    simpa only [Set.preimage_setOf_eq, sub_ne_zero] using
      ((isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage hcont).measurableSet
  apply (Measure.ae_prod_iff_ae_ae hmeas).2
  apply Filter.Eventually.of_forall
  intro s
  have hfibre := atom_fibre_countable n x eps heps l (MoEnergyAmend.atomCurve n x eps k s)
  have h := hfibre.ae_notMem Stage3.Arch.ZeroMass.μcirc
  filter_upwards [h] with t ht
  exact Ne.symm ht

end
end KTheta.H1AllPairNoncollision
