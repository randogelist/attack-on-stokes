import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.supplication_01.CantorImage
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.EMetricSpace.Diam

/-! CS04 analytic extraction candidate. Branch limits are taken in the complete
domain; their images belong to the analytic set itself, not just its closure.
Prepared source only; native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped ENNReal Topology

theorem cs04_uncountable_split (S : Set ℝ) (hu : ¬ S.Countable) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      ¬ (U ∩ S).Countable ∧ ¬ (V ∩ S).Countable := by
  classical
  obtain ⟨B, hcB, _, hB⟩ := TopologicalSpace.exists_countable_basis ℝ
  let small : Set (Set ℝ) := {U ∈ B | (U ∩ S).Countable}
  let W := ⋃ U ∈ small, U
  have hsmall : (W ∩ S).Countable := by
    simp only [W, iUnion_inter]
    apply Countable.biUnion
    · exact hcB.mono (sep_subset _ _)
    · exact fun U hU => hU.2
  let D := S \ W
  have hD : ¬ D.Countable := by
    intro h
    apply hu
    apply (h.union hsmall).mono
    intro x hx
    by_cases hw : x ∈ W
    · exact Or.inr ⟨hw, hx⟩
    · exact Or.inl ⟨hx, hw⟩
  have hlocal (x : ℝ) (hx : x ∈ D) (U : Set ℝ) (ho : IsOpen U)
      (hxU : x ∈ U) : ¬ (U ∩ S).Countable := by
    intro hU
    obtain ⟨V, hVB, hxV, hVU⟩ := hB.mem_nhds_iff.mp (ho.mem_nhds hxU)
    have hVs : (V ∩ S).Countable := hU.mono
      (fun z hz => ⟨hVU hz.1, hz.2⟩)
    exact hx.2 (mem_biUnion (show V ∈ small from ⟨hVB, hVs⟩) hxV)
  have hInf : D.Infinite := fun hfin => hD hfin.countable
  obtain ⟨x, hx, y, hy, hxy⟩ := hInf.nontrivial
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hxy
  exact ⟨U, V, hU, hV, hd, hlocal x hx U hU hxU, hlocal y hy V hV hyV⟩

/-- Countable-basis refinement preserves uncountable image and controls the
closure and diameter in the domain metric. -/
theorem cs04_shrink_large_open {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] (f : X → ℝ) (U : Set X)
    (ho : IsOpen U) (hu : ¬ (f '' U).Countable)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ ¬ (f '' V).Countable ∧
      closure V ⊆ U ∧ Metric.ediam V ≤ ε := by
  classical
  obtain ⟨B, hcB, _, hB⟩ := TopologicalSpace.exists_countable_basis X
  let good : Set (Set X) :=
    {V ∈ B | closure V ⊆ U ∧ Metric.ediam V ≤ ε}
  have hr : 0 < ε / 2 := by
    rw [ENNReal.div_pos_iff]
    exact ⟨ne_of_gt hε, by simp⟩
  have hcover : U ⊆ ⋃ V ∈ good, V := by
    intro x hx
    have hxball : x ∈ Metric.eball x (ε / 2) := Metric.mem_eball_self hr
    obtain ⟨V, hVB, hxV, hV⟩ := hB.exists_closure_subset
      ((ho.inter Metric.isOpen_eball).mem_nhds ⟨hx, hxball⟩)
    have hsub : closure V ⊆ U := fun z hz => (hV hz).1
    have hd : Metric.ediam V ≤ ε := by
      calc
        Metric.ediam V ≤ Metric.ediam (Metric.eball x (ε / 2)) :=
          Metric.ediam_mono (fun z hz => (hV (subset_closure hz)).2)
        _ ≤ 2 * (ε / 2) := Metric.ediam_eball_le
        _ = ε := by rw [mul_comm, ENNReal.div_mul_cancel] <;> norm_num
    exact mem_biUnion (show V ∈ good from ⟨hVB, hsub, hd⟩) hxV
  have hlarge : ∃ V ∈ good, ¬ (f '' V).Countable := by
    by_contra hn
    push_neg at hn
    have hgood : good.Countable := hcB.mono (sep_subset _ _)
    have hc : (⋃ V ∈ good, f '' V).Countable := hgood.biUnion hn
    apply hu
    apply hc.mono
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨V, hVG, hxV⟩ := mem_biUnion.mp (hcover hx)
    exact mem_biUnion hVG ⟨x, hxV, rfl⟩
  obtain ⟨V, hV, hVlarge⟩ := hlarge
  exact ⟨V, hB.isOpen hV.1, hVlarge, hV.2.1, hV.2.2⟩

theorem cs04_split_large_open {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] (f : X → ℝ) (hf : Continuous f)
    (U : Set X) (ho : IsOpen U) (hu : ¬ (f '' U).Countable)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V W : Set X,
      (IsOpen V ∧ ¬ (f '' V).Countable ∧ closure V ⊆ U ∧ Metric.ediam V ≤ ε) ∧
      (IsOpen W ∧ ¬ (f '' W).Countable ∧ closure W ⊆ U ∧ Metric.ediam W ≤ ε) ∧
      Disjoint (f '' V) (f '' W) := by
  obtain ⟨A, B, hoA, hoB, hd, hA, hB⟩ := cs04_uncountable_split (f '' U) hu
  have hlarge (C : Set ℝ) (hC : ¬ (C ∩ f '' U).Countable) :
      ¬ (f '' (U ∩ f ⁻¹' C)).Countable := by
    intro hc
    apply hC
    apply hc.mono
    rintro z ⟨hz, x, hx, rfl⟩
    exact ⟨x, ⟨hx, hz⟩, rfl⟩
  obtain ⟨V, hv, hvL, hvC, hvD⟩ :=
    cs04_shrink_large_open f (U ∩ f ⁻¹' A) (ho.inter (hoA.preimage hf))
      (hlarge A hA) hε
  obtain ⟨W, hw, hwL, hwC, hwD⟩ :=
    cs04_shrink_large_open f (U ∩ f ⁻¹' B) (ho.inter (hoB.preimage hf))
      (hlarge B hB) hε
  refine ⟨V, W, ⟨hv, hvL, fun x hx => (hvC hx).1, hvD⟩,
    ⟨hw, hwL, fun x hx => (hwC hx).1, hwD⟩, ?_⟩
  apply hd.mono
  · rintro y ⟨x, hx, rfl⟩
    exact (hvC (subset_closure hx)).2
  · rintro y ⟨x, hx, rfl⟩
    exact (hwC (subset_closure hx)).2

/-- The scheme controls disjoint images of siblings, hence injectivity of
the composition, even when the original continuous map has large fibers. -/
theorem cs04_large_image_cantor {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] (f : X → ℝ) (hf : Continuous f)
    (hu : ¬ (range f).Countable) :
    ∃ g : (ℕ → Bool) → X, Continuous g ∧ Injective (f ∘ g) := by
  classical
  obtain ⟨u, _, upos', hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have upos := fun n => (upos' n).1
  let Patch := {U : Set X // IsOpen U ∧ ¬ (f '' U).Countable}
  choose C0 C1 h0 h1 hdisj using
    fun {U : Set X} (ho : IsOpen U) (hlarge : ¬ (f '' U).Countable)
        {ε : ℝ≥0∞} (he : 0 < ε) => cs04_split_large_open f hf U ho hlarge he
  let DP : List Bool → Patch := fun l => by
    induction l with
    | nil => exact ⟨univ, isOpen_univ, by simpa only [image_univ] using hu⟩
    | cons a l ih =>
      cases a
      · exact ⟨C0 ih.property.1 ih.property.2 (upos (l.length + 1)),
          (h0 _ _ _).1, (h0 _ _ _).2.1⟩
      · exact ⟨C1 ih.property.1 ih.property.2 (upos (l.length + 1)),
          (h1 _ _ _).1, (h1 _ _ _).2.1⟩
  let A : List Bool → Set X := fun l => (DP l).val
  have hanti : CantorScheme.ClosureAntitone A := by
    intro l a
    cases a
    · exact (h0 _ _ _).2.2.1
    · exact (h1 _ _ _).2.2.1
  have hdiam : CantorScheme.VanishingDiam A := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · simp
    rw [eventually_atTop]
    refine ⟨1, fun m hm => ?_⟩
    rw [Nat.one_le_iff_ne_zero] at hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    dsimp
    cases x n
    · convert! (h0 _ _ _).2.2.2
      rw [PiNat.res_length]
    · convert! (h1 _ _ _).2.2.2
      rw [PiNat.res_length]
  have hsep (l : List Bool) :
      Pairwise fun a b => Disjoint (f '' A (a :: l)) (f '' A (b :: l)) := by
    rintro (a | a) (b | b) hab <;> try contradiction
    · exact hdisj _ _ _
    · exact (hdisj _ _ _).symm
  have hne (l : List Bool) : (A l).Nonempty := by
    by_contra h
    have hz : A l = ∅ := by simpa only [nonempty_iff_ne_empty, not_not] using h
    exact (DP l).property.2 (by rw [show (DP l).val = ∅ from hz, image_empty]; exact countable_empty)
  have hdom : ∀ x : ℕ → Bool, x ∈ (CantorScheme.inducedMap A).1 := by
    intro x
    rw [hanti.map_of_vanishingDiam hdiam hne]
    exact mem_univ x
  let g : (ℕ → Bool) → X := fun x => (CantorScheme.inducedMap A).2 ⟨x, hdom x⟩
  refine ⟨g, ?_, ?_⟩
  · apply hdiam.map_continuous.comp
    fun_prop
  · intro x y heq
    have he : f (g x) = f (g y) := heq
    apply PiNat.res_injective
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [PiNat.res_succ, PiNat.res_succ]
      by_cases hxy : x n = y n
      · rw [hxy, ih]
      · exfalso
        have hx : f (g x) ∈ f '' A (x n :: PiNat.res x n) :=
          ⟨g x, by simpa only [PiNat.res_succ] using
            CantorScheme.map_mem ⟨x, hdom x⟩ (n + 1), rfl⟩
        have hy : f (g y) ∈ f '' A (y n :: PiNat.res x n) :=
          ⟨g y, by simpa only [PiNat.res_succ, ih] using
            CantorScheme.map_mem ⟨y, hdom y⟩ (n + 1), rfl⟩
        exact Set.disjoint_left.mp (hsep (PiNat.res x n) hxy) hx (by rw [he]; exact hy)

theorem cs04_analyticInjectiveLift_native : CS04AnalyticInjectiveLift := by
  intro f hf hu
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ℕ → ℕ)
  exact cs04_large_image_cantor f hf hu

theorem cs04_analyticCantor_native : CS04AnalyticCantor :=
  cs04_analyticCantor_of_injectiveLift cs04_analyticInjectiveLift_native

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
