import FRONTIER_PRIME.Euler.UnitCylinder

/-! Unfold all nonzero ideals and all translates on a single cylinder. -/
namespace FrontierPrime.Expanded
open MeasureTheory NumberField
set_option autoImplicit false

variable {r c : ℕ} {G : Type} [AddGroup G] [Countable G]
  [AddAction G (LogSpace r c)] [MeasurableConstVAdd G (LogSpace r c)]
  [VAddInvariantMeasure G (LogSpace r c) volume]

private theorem integral_of_positive_sums {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} (f : ι → Ω → ℝ) (hf : ∀ i w, 0 ≤ f i w)
    (hi : ∀ i, Integrable (f i) μ) {a : ℝ} (hs : HasSum (fun i => ∫ w, f i w ∂μ) a) :
    (∫ w, ∑' i, f i w ∂μ) = a := by
  have hn : Summable (fun i => ∫ w, ‖f i w‖ ∂μ) := by
    have hn' (i : ι) (w : Ω) : ‖f i w‖ = f i w := Real.norm_of_nonneg (hf i w)
    simp_rw [hn']
    exact hs.summable
  exact (integral_tsum_of_summable_integral_norm hi hn).symm.trans hs.tsum_eq

theorem unit_cylinder_integral {S : Set (LogSpace r c)} (hS : IsAddFundamentalDomain G S volume)
    (δ : ℝ) {N : ℕ} (hN : N ≠ 0)
    (v : LogSpace r c) (hv : weightedLog v = Real.log (N : ℝ) - δ / 2)
    {x : ℝ} (hx : 2 ≤ x) :
    (∫ u in S, ∑' g : G, orbitWeight v x (g +ᵥ u)) = logCell r c δ N x := by
  refine integral_of_positive_sums (fun (g : G) (u : LogSpace r c) => orbitWeight v x (g +ᵥ u)) ?_ ?_
    (orbit_hasSum hS δ hN v hv hx)
  · intro g u
    unfold orbitWeight
    positivity
  intro g
  have hh : Integrable (orbitWeight v x) (Measure.map (fun u => g +ᵥ u) volume) := by
    rw [(measurePreserving_vadd g volume).map_eq]
    by_contra hn
    exact log_cell_ne_zero r c δ hN hx
      ((orbit_integral δ hN v hv x).symm.trans (integral_undef hn))
  exact (hh.comp_measurable (measurable_const_vadd g)).restrict

abbrev PositiveIdeal (K : Type) [Field K] [NumberField K] :=
  {I : Ideal (𝓞 K) // Ideal.absNorm I ≠ 0}

theorem ideal_cylinder_integral (K : Type) [Field K] [NumberField K]
    {S : Set (LogSpace r c)} (hS : IsAddFundamentalDomain G S volume)
    (δ : ℝ) (v : PositiveIdeal K → LogSpace r c)
    (hv : ∀ I, weightedLog (v I) = Real.log (Ideal.absNorm I.val : ℝ) - δ / 2)
    {x : ℝ} (hx : 2 ≤ x) :
    (∫ u in S, ∑' I : PositiveIdeal K, ∑' g : G, orbitWeight (v I) x (g +ᵥ u)) =
      ∑' I : Ideal (𝓞 K), logCell r c δ (Ideal.absNorm I) x := by
  let w (I : Ideal (𝓞 K)) := logCell r c δ (Ideal.absNorm I) x
  have hs : Summable w := Complex.summable_ofReal.mp (log_cell_sum K r c δ hx).summable
  have hz (I : Ideal (𝓞 K)) (h : I ∉ Set.range (fun J : PositiveIdeal K => J.val)) : w I = 0 := by
    have hn : Ideal.absNorm I = 0 := by
      by_contra hn
      exact h ⟨⟨I,hn⟩,rfl⟩
    simp [w, hn, logCell]
  have hw := (Function.Injective.hasSum_iff (g := fun I : PositiveIdeal K => I.val)
    (f := w) Subtype.val_injective hz).mpr hs.hasSum
  letI : Countable (PositiveIdeal K) := Set.countable_univ_iff.mp
    (hw.summable.countable_support.mono (fun I _ => log_cell_ne_zero r c δ I.property hx))
  let f (I : PositiveIdeal K) (u : LogSpace r c) := ∑' g : G, orbitWeight (v I) x (g +ᵥ u)
  have he (I : PositiveIdeal K) : (∫ u in S, f I u) = w I.val :=
    unit_cylinder_integral hS δ I.property _ (hv I) hx
  refine integral_of_positive_sums f ?_ ?_ (hw.congr_fun he)
  · intro I u
    unfold f
    refine tsum_nonneg (fun g => ?_)
    unfold orbitWeight
    positivity
  intro I
  by_contra hn
  exact log_cell_ne_zero r c δ I.property hx ((he I).symm.trans (integral_undef hn))

end FrontierPrime.Expanded