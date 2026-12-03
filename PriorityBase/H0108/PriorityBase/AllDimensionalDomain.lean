import ModifiedNSE.AllDimensions

/-! Cross-domain comparison on individual finite windows. Cutoff indices may
differ on the two domains, and the comparator datum may depend on the window. -/

namespace PriorityBase.AllDimensionalDomain
open ModifiedNSE ModifiedNSE.AllDimensions Filter
open scoped ENNReal NNReal

/-- Actual cutoff peaks on the target window are affinely bounded by source
peaks on a jointly cofinal set of cutoff pairs. -/
def CofinalComparison (target source : ℕ → ℝ → ℝ≥0∞) (H L : ℝ) : Prop :=
  ∃ C E : ℝ≥0, ∀ n : ℕ, ∃ N ≥ n, ∃ M ≥ n,
    WindowComparison.peak target H N ≤
      (C : ℝ≥0∞) * WindowComparison.peak source L M + (E : ℝ≥0∞)

/-- A finite readout at cutoff N. The cap tends to infinity together with the
target cutoff, including along every cofinal sequence. -/
def CappedComparison (target source : ℕ → ℝ → ℝ≥0∞) (H L : ℝ) : Prop :=
  ∃ C E : ℝ≥0, ∀ n : ℕ, ∃ N ≥ n, ∃ M ≥ n,
    min (WindowComparison.peak target H N) (N : ℝ≥0∞) ≤
      (C : ℝ≥0∞) * WindowComparison.peak source L M + (E : ℝ≥0∞)

private theorem eventual_bound {q : ℕ → ℝ → ℝ≥0∞} {field : ℝ → ℝ≥0∞}
    {τ : ℝ≥0∞} {H : ℝ} (s : WindowComparison.Inputs q field τ)
    (hH : 0 ≤ H) (h : ENNReal.ofReal H < τ) :
    ∃ B : ℝ≥0, ∀ᶠ N : ℕ in atTop, WindowComparison.peak q H N ≤ B := by
  obtain ⟨B,hB,fieldBound⟩ := s.compact H hH h
  lift B to ℝ≥0 using hB.ne
  refine ⟨B+1, ?_⟩
  filter_upwards [s.upper H hH h] with N hN
  apply iSup_le
  intro t
  exact (hN t.val t.property).trans (by simpa using add_le_add_left (fieldBound t.val t.property) 1)

theorem finite_peak_of_capped_comparison {target source : ℕ → ℝ → ℝ≥0∞}
    {field : ℝ → ℝ≥0∞} {τ : ℝ≥0∞} {H L : ℝ}
    (cmp : CappedComparison target source H L) (src : WindowComparison.Inputs source field τ)
    (hL : 0 ≤ L) (before : ENNReal.ofReal L < τ) :
    WindowComparison.peakLimit target H < ⊤ := by
  obtain ⟨C,E,pairs⟩ := cmp
  obtain ⟨B,hB⟩ := eventual_bound src hL before
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 hB
  let K : ℝ≥0 := C * B + E
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (ENNReal.coe_ne_top (r := K))
  have hits : ∃ᶠ N : ℕ in atTop, WindowComparison.peak target H N ≤ K := by
    apply frequently_atTop.2
    intro n
    obtain ⟨N,hN,M,hM,hpair⟩ := pairs (max n (max k n₀))
    have hkN : k ≤ N := (le_max_left k n₀).trans ((le_max_right n _).trans hN)
    have cap : (K : ℝ≥0∞) < N := hk.trans_le (by exact_mod_cast hkN)
    have hs := h₀ M ((le_max_right k n₀).trans ((le_max_right n _).trans hM))
    have h : min (WindowComparison.peak target H N) (N : ℝ≥0∞) ≤ K :=
      hpair.trans (by simpa [K] using add_le_add_left (mul_le_mul_right hs (C : ℝ≥0∞)) (E : ℝ≥0∞))
    exact ⟨N,(le_max_left _ _).trans hN,(min_le_iff.mp h).resolve_right cap.not_ge⟩
  exact (liminf_le_of_frequently_le' hits).trans_lt ENNReal.coe_lt_top

/-- On a smooth source window the uncapped finite-cutoff comparison suffices. -/
theorem finite_peak_of_comparison {target source : ℕ → ℝ → ℝ≥0∞}
    {field : ℝ → ℝ≥0∞} {τ : ℝ≥0∞} {H L : ℝ}
    (cmp : CofinalComparison target source H L) (src : WindowComparison.Inputs source field τ)
    (hL : 0 ≤ L) (before : ENNReal.ofReal L < τ) :
    WindowComparison.peakLimit target H < ⊤ := by
  apply finite_peak_of_capped_comparison _ src hL before
  obtain ⟨C,E,h⟩ := cmp
  refine ⟨C,E,fun n => ?_⟩
  obtain ⟨N,hN,M,hM,bound⟩ := h n
  exact ⟨N,hN,M,hM,(min_le_left _ _).trans bound⟩

/-- Once a target window reaches its finite endpoint, its raw peaks separate
from every preterminal source comparator. The separation holds for *all*
sufficiently large pairs of indices, with independently chosen cutoffs. -/
theorem eventual_separation {target source : ℕ → ℝ → ℝ≥0∞}
    {v w : ℝ → ℝ≥0∞} {τ σ : ℝ≥0∞} {H L : ℝ}
    (dst : WindowComparison.Inputs target v τ) (src : WindowComparison.Inputs source w σ)
    (hH : 0 ≤ H) (reaches : τ ≤ ENNReal.ofReal H)
    (hL : 0 ≤ L) (before : ENNReal.ofReal L < σ) (C E : ℝ≥0) :
    ∃ n : ℕ, ∀ N ≥ n, ∀ M ≥ n,
      (C : ℝ≥0∞) * WindowComparison.peak source L M + E < WindowComparison.peak target H N := by
  by_contra! h
  have cmp : CofinalComparison target source H L := ⟨C,E,h⟩
  exact reaches.not_gt ((WindowComparison.peak_lt_top_iff_before dst H hH).mp
    (finite_peak_of_comparison cmp src hL before))

/-- A whole-space comparator for each periodic datum and integer horizon gives
periodic regularity from whole-space regularity at the same viscosity. -/
theorem nseB_of_whole_comparisons {d : ℕ} {ν : ℝ}
    (whole : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (torus : ∀ b : PeriodicDatum d, PeriodicInputs ν b)
    (cmp : ∀ (b : PeriodicDatum d) (n : ℕ), ∃ (a : Euclidean.Datum d) (L : ℝ), 0 ≤ L ∧
      CofinalComparison (Periodic.cutoffCharge (torus b).tower)
        (Euclidean.cutoffCharge (whole a).family) ((n : ℝ) + 1) L) :
    NSE_A d ν → NSE_B d ν := by
  intro hA b
  let t := torus b
  apply (Periodic.regular_iff_lifetime_top t.front).2
  apply (WindowComparison.finite_iff_global
    (Periodic.comparisonInputs t.tower t.estimates t.approximation)).1
  intro n
  obtain ⟨a,L,hL,hcmp⟩ := cmp b n
  let w := whole a
  apply finite_peak_of_comparison hcmp (w.estimates.comparison w.front.toEvolution) hL
  rw [(Euclidean.regular_iff_top w.front).1 (hA a)]
  exact ENNReal.ofReal_lt_top

/-- The converse direction uses periodic comparators for whole-space targets. -/
theorem nseA_of_periodic_comparisons {d : ℕ} {ν : ℝ}
    (whole : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (torus : ∀ b : PeriodicDatum d, PeriodicInputs ν b)
    (cmp : ∀ (a : Euclidean.Datum d) (n : ℕ), ∃ (b : PeriodicDatum d) (L : ℝ), 0 ≤ L ∧
      CofinalComparison (Euclidean.cutoffCharge (whole a).family)
        (Periodic.cutoffCharge (torus b).tower) ((n : ℝ) + 1) L) :
    NSE_B d ν → NSE_A d ν := by
  intro hB a
  let w := whole a
  apply (Euclidean.regular_iff_top w.front).2
  apply (WindowComparison.finite_iff_global (w.estimates.comparison w.front.toEvolution)).1
  intro n
  obtain ⟨b,L,hL,hcmp⟩ := cmp a n
  let t := torus b
  apply finite_peak_of_comparison hcmp (Periodic.comparisonInputs t.tower t.estimates t.approximation) hL
  rw [(Periodic.regular_iff_lifetime_top t.front).1 (hB b)]
  exact ENNReal.ofReal_lt_top

/-- Domain equivalence at arbitrary dimension from raw finite-cutoff estimates
in both directions. The estimates are hypotheses on the actual native equations. -/
theorem nseAB_of_cofinal_comparisons {d : ℕ} {ν : ℝ}
    (whole : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (torus : ∀ b : PeriodicDatum d, PeriodicInputs ν b)
    (toTorus : ∀ (b : PeriodicDatum d) (n : ℕ), ∃ (a : Euclidean.Datum d) (L : ℝ), 0 ≤ L ∧
      CofinalComparison (Periodic.cutoffCharge (torus b).tower)
        (Euclidean.cutoffCharge (whole a).family) ((n : ℝ) + 1) L)
    (toWhole : ∀ (a : Euclidean.Datum d) (n : ℕ), ∃ (b : PeriodicDatum d) (L : ℝ), 0 ≤ L ∧
      CofinalComparison (Euclidean.cutoffCharge (whole a).family)
        (Periodic.cutoffCharge (torus b).tower) ((n : ℝ) + 1) L) :
    NSE_A d ν ↔ NSE_B d ν :=
  ⟨nseB_of_whole_comparisons whole torus toTorus,
    nseA_of_periodic_comparisons whole torus toWhole⟩

private theorem comparisons_iff_all_top {ι κ : Type*} (i₀ : ι)
    {q : ι → ℕ → ℝ → ℝ≥0∞} {f : ι → ℝ → ℝ≥0∞} {σ : ι → ℝ≥0∞}
    {p : κ → ℕ → ℝ → ℝ≥0∞} {g : κ → ℝ → ℝ≥0∞} {τ : κ → ℝ≥0∞}
    (src : ∀ i, WindowComparison.Inputs (q i) (f i) (σ i))
    (dst : ∀ j, WindowComparison.Inputs (p j) (g j) (τ j)) :
    ((∀ i, σ i = ⊤) → ∀ j, τ j = ⊤) ↔
      ∀ (j : κ) (n : ℕ), ∃ (i : ι) (L : ℝ), 0 ≤ L ∧ CappedComparison (p j) (q i) ((n : ℝ) + 1) L := by
  constructor
  · intro transfer j n
    by_cases h : ∀ i, σ i = ⊤
    · obtain ⟨B,hB⟩ := eventual_bound (dst j) (H := (n : ℝ) + 1) (by positivity)
        (by rw [transfer h j]; exact ENNReal.ofReal_lt_top)
      obtain ⟨n₀,h₀⟩ := eventually_atTop.1 hB
      refine ⟨i₀,0,le_rfl,0,B,fun k => ?_⟩
      refine ⟨max k n₀,le_max_left _ _,k,le_rfl,?_⟩
      simpa only [ENNReal.coe_zero, zero_mul, zero_add] using (min_le_left _ ((max k n₀ : ℕ) : ℝ≥0∞)).trans (h₀ _ (le_max_right k n₀))
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp h
      let L := (σ i).toReal
      have late : ¬ ENNReal.ofReal L < σ i := by
        rw [show ENNReal.ofReal L = σ i from ENNReal.ofReal_toReal hi]
        exact lt_irrefl _
      refine ⟨i,L,ENNReal.toReal_nonneg,1,0,fun k => ?_⟩
      have exists_large : ∃ M ≥ k, (k : ℝ≥0∞) ≤ WindowComparison.peak (q i) L M := by
        by_contra! bounded
        have tail : ∀ᶠ M : ℕ in atTop, WindowComparison.peak (q i) L M ≤ k :=
          eventually_atTop.2 ⟨k,fun M hM => (bounded M hM).le⟩
        exact late ((WindowComparison.peak_lt_top_iff_before (src i) L ENNReal.toReal_nonneg).1
          ((liminf_le_of_frequently_le' tail.frequently).trans_lt (ENNReal.natCast_lt_top k)))
      obtain ⟨M,hM,large⟩ := exists_large
      exact ⟨k,le_rfl,M,hM,by simpa using (min_le_right _ _).trans large⟩
  · intro cmp h j
    apply (WindowComparison.finite_iff_global (dst j)).1
    intro n
    obtain ⟨i,L,hL,hcmp⟩ := cmp j n
    apply finite_peak_of_capped_comparison hcmp (src i) hL
    rw [h i]
    exact ENNReal.ofReal_lt_top

/-- Exact cutoff characterization. Its forward proof separates the case of
global source regularity from the existence of a failed source datum. Estimates
proved directly on the native cutoffs give the reverse implication. -/
theorem nseAB_iff_capped_comparisons {d : ℕ} {ν : ℝ}
    (whole : ∀ a : Euclidean.Datum d, WholeSpaceInputs ν a)
    (torus : ∀ b : PeriodicDatum d, PeriodicInputs ν b) :
    (NSE_A d ν ↔ NSE_B d ν) ↔
      (∀ (b : PeriodicDatum d) (n : ℕ), ∃ (a : Euclidean.Datum d) (L : ℝ), 0 ≤ L ∧
        CappedComparison (Periodic.cutoffCharge (torus b).tower)
          (Euclidean.cutoffCharge (whole a).family) ((n : ℝ) + 1) L) ∧
      (∀ (a : Euclidean.Datum d) (n : ℕ), ∃ (b : PeriodicDatum d) (L : ℝ), 0 ≤ L ∧
        CappedComparison (Euclidean.cutoffCharge (whole a).family)
          (Periodic.cutoffCharge (torus b).tower) ((n : ℝ) + 1) L) := by
  let a₀ : Euclidean.Datum d := ⟨0,fun x => by
    simp [Euclidean.divergence, Euclidean.spatialDerivative]⟩
  let b₀ : PeriodicDatum d := ⟨0, by
    refine ⟨contDiff_const,?_,by simp⟩
    intro x
    simp [Periodic.divergence, Periodic.coordinateDerivative]⟩
  have wholeTop : NSE_A d ν ↔ ∀ a, (whole a).lifetime = ⊤ :=
    forall_congr' fun a => Euclidean.regular_iff_top (whole a).front
  have torusTop : NSE_B d ν ↔ ∀ b, (torus b).lifetime = ⊤ :=
    forall_congr' fun b => Periodic.regular_iff_lifetime_top (torus b).front
  have w := fun a => (whole a).estimates.comparison (whole a).front.toEvolution
  have t := fun b => Periodic.comparisonInputs (torus b).tower (torus b).estimates (torus b).approximation
  have forward := comparisons_iff_all_top a₀ w t
  have backward := comparisons_iff_all_top b₀ t w
  constructor
  · intro eq
    exact ⟨forward.mp (torusTop.mp ∘ eq.mp ∘ wholeTop.mpr),
      backward.mp (wholeTop.mp ∘ eq.mpr ∘ torusTop.mpr)⟩
  · rintro ⟨toTorus,toWhole⟩
    exact ⟨torusTop.mpr ∘ (forward.mpr toTorus) ∘ wholeTop.mp,
      wholeTop.mpr ∘ (backward.mpr toWhole) ∘ torusTop.mp⟩

end PriorityBase.AllDimensionalDomain
