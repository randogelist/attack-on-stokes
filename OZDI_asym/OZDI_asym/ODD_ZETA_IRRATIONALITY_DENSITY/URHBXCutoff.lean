import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPrincipalSpine

/-!
# BX-02. Nested cutoffs at every fixed threshold in (0, 1]

For each fixed object and anchor the cutoff may be taken arbitrarily
late. The proof uses only pointwise convergence at that anchor.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory
open scoped Topology

variable {Z : ℂ → Prop} {B full arithmetic : ℕ → ℝ}

/-- On the line the gap is zero, so every positive threshold works
eventually at each fixed anchor. -/
theorem AxisReadout.eventual_cutoffs_of_line (W : AxisReadout Z B full arithmetic)
    (T : ℕ → ℕ → ℝ) (hlim : ∀ j, Tendsto (T j) atTop (𝓝 (arithmetic j)))
    {c : ℝ} (hc : 0 < c) (h : ∀ s, Z s → s.re = (1 : ℝ) / 2) (j : ℕ) :
    ∀ᶠ N in atTop, B j * (full j - T j N) < c := by
  have hz : axisKernel (B j) =ᵐ[W.divisor] (fun _ => 0) := by
    filter_upwards [W.support] with p hp
    obtain ⟨s, hs, he⟩ := hp
    simp [axisKernel, he, h s hs]
  have ht : Tendsto (fun N => B j * (full j - T j N)) atTop
      (𝓝 (B j * (full j - arithmetic j))) :=
    (tendsto_const_nhds.sub (hlim j)).const_mul (B j)
  rw [W.gap, integral_congr_ae hz, integral_zero, mul_zero] at ht
  exact ht.eventually (Iio_mem_nhds hc)

theorem AxisReadout.iff_cutoffs_threshold (W : AxisReadout Z B full arithmetic)
    (T : ℕ → ℕ → ℝ) (hlim : ∀ j, Tendsto (T j) atTop (𝓝 (arithmetic j)))
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (∀ s, Z s → s.re = (1 : ℝ) / 2) ↔
      ∃ᶠ j in atTop, ∃ᶠ N in atTop, B j * (full j - T j N) ≤ c := by
  constructor
  · intro h
    refine (Eventually.of_forall ?_).frequently
    intro j
    exact ((W.eventual_cutoffs_of_line T hlim hc h j).mono fun _ hN => hN.le).frequently
  · intro h
    apply W.of_cutoffs T hlim
    exact h.mono fun _ hj => hj.mono fun _ hN => hN.trans hc1

theorem AxisReadout.iff_nested_cutoffs (W : AxisReadout Z B full arithmetic)
    (T : ℕ → ℕ → ℝ) (hlim : ∀ j, Tendsto (T j) atTop (𝓝 (arithmetic j)))
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (∀ s, Z s → s.re = (1 : ℝ) / 2) ↔
      ∀ J : ℕ, ∃ j ≥ J, ∀ N₀ : ℕ, ∃ N ≥ N₀, B j * (full j - T j N) ≤ c := by
  simpa only [frequently_atTop] using W.iff_cutoffs_threshold T hlim hc hc1

theorem universal_iff_cutoffs_threshold {ι κ : Type} (marked : ι → ℂ → Prop)
    (extra : κ → ℂ → Prop)
    (split : ∀ s, (∃ i, marked i s) ↔ CharacterZero s ∨ ∃ k, extra k s)
    {b f a : κ → ℕ → ℝ} (W : ∀ k, AxisReadout (extra k) (b k) (f k) (a k))
    (T : κ → ℕ → ℕ → ℝ) (hlim : ∀ k j, Tendsto (T k j) atTop (𝓝 (a k j)))
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (∀ i s, marked i s → s.re = (1 : ℝ) / 2) ↔
      ∀ k, ∃ᶠ j in atTop, ∃ᶠ N in atTop, b k j * (f k j - T k j N) ≤ c := by
  rw [universal_iff_sparse_exhaustion marked extra split W]
  exact forall_congr' fun k => (W k).iff_sparse.symm.trans
    ((W k).iff_cutoffs_threshold (T k) (hlim k) hc hc1)

/-- BX-02 in explicit quantifiers. Neither the anchor nor the cutoff
must be shared by different objects. -/
theorem universal_iff_nested_cutoffs {ι κ : Type} (marked : ι → ℂ → Prop)
    (extra : κ → ℂ → Prop)
    (split : ∀ s, (∃ i, marked i s) ↔ CharacterZero s ∨ ∃ k, extra k s)
    {b f a : κ → ℕ → ℝ} (W : ∀ k, AxisReadout (extra k) (b k) (f k) (a k))
    (T : κ → ℕ → ℕ → ℝ) (hlim : ∀ k j, Tendsto (T k j) atTop (𝓝 (a k j)))
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (∀ i s, marked i s → s.re = (1 : ℝ) / 2) ↔
      ∀ k, ∀ J : ℕ, ∃ j ≥ J, ∀ N₀ : ℕ, ∃ N ≥ N₀,
        b k j * (f k j - T k j N) ≤ c := by
  simpa only [frequently_atTop] using
    universal_iff_cutoffs_threshold marked extra split W T hlim hc hc1

#print axioms AxisReadout.eventual_cutoffs_of_line
#print axioms AxisReadout.iff_cutoffs_threshold
#print axioms AxisReadout.iff_nested_cutoffs
#print axioms universal_iff_cutoffs_threshold
#print axioms universal_iff_nested_cutoffs

end Secondgen.Admission.OddURH

end
