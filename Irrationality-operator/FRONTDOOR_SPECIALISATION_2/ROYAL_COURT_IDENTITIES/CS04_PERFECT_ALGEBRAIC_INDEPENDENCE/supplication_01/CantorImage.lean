import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.«main-endpoints».Endpoint
import Mathlib.Topology.Homeomorph.Lemmas

/-! Shared CS04 Cantor-image and scheme adapters. Prepared source only;
neither analytic extraction nor perfect fusion is asserted without its provider. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open Set Filter Function Topology TopologicalSpace MeasureTheory

/-- A continuous injection of Cantor space gives all three carrier properties. -/
theorem cs04_cantorCopy_range (f : (ℕ → Bool) → ℝ)
    (hf : Continuous f) (hi : Injective f) : RCCantorCopy (range f) := by
  classical
  have hc : IsCompact (range f) := isCompact_range hf
  refine ⟨hc, ⟨hc.isClosed, ?_⟩, ?_⟩
  · rw [preperfect_iff_nhds]
    rintro _ ⟨x, rfl⟩ U hU
    have hpre : f ⁻¹' U ∈ 𝓝 x := hf.continuousAt.preimage_mem_nhds hU
    obtain ⟨V, ⟨y, n, rfl⟩, hx, hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).mem_nhds_iff.mp hpre
    let x' : ℕ → Bool := Function.update x n (!(x n))
    have hx' : x' ∈ PiNat.cylinder y n := by
      intro i hil
      change Function.update x n (!(x n)) i = y i
      rw [Function.update_of_ne (ne_of_lt hil)]
      exact hx i hil
    have hn : x' ≠ x := by
      intro he
      have hh := congrFun he n
      change Function.update x n (!(x n)) n = x n at hh
      rw [Function.update_self] at hh
      cases h : x n <;> simp [h] at hh
    exact ⟨f x', ⟨hsub hx', ⟨x', rfl⟩⟩, fun h => hn (hi h)⟩
  · let g : (ℕ → Bool) → range f := fun x => ⟨f x, ⟨x, rfl⟩⟩
    have hg : Continuous g := hf.subtype_mk _
    have hb : Bijective g := by
      constructor
      · intro x y h
        exact hi (congrArg Subtype.val h)
      · rintro ⟨z, ⟨x, rfl⟩⟩
        exact ⟨x, Subtype.ext rfl⟩
    exact ⟨((isHomeomorph_iff_continuous_bijective).2 ⟨hg, hb⟩).homeomorph g⟩

/-- Finalize a nested disjoint shrinking real scheme. The returned map
retains exact membership in every branch node for subsequent relation avoidance. -/
theorem cs04_cantorCopy_of_scheme (A : List Bool → Set ℝ)
    (hdiam : CantorScheme.VanishingDiam A)
    (hanti : CantorScheme.ClosureAntitone A)
    (hdisj : CantorScheme.Disjoint A)
    (hne : ∀ l, (A l).Nonempty) :
    ∃ g : (ℕ → Bool) → ℝ,
      Continuous g ∧ Injective g ∧ RCCantorCopy (range g) ∧
      ∀ x n, g x ∈ A (PiNat.res x n) := by
  have hdom : ∀ x : ℕ → Bool, x ∈ (CantorScheme.inducedMap A).1 := by
    intro x
    rw [hanti.map_of_vanishingDiam hdiam hne]
    exact mem_univ x
  let g : (ℕ → Bool) → ℝ :=
    fun x => (CantorScheme.inducedMap A).2 ⟨x, hdom x⟩
  have hc : Continuous g := by
    apply hdiam.map_continuous.comp
    fun_prop
  have hi : Injective g := by
    intro x y h
    exact congrArg Subtype.val (hdisj.map_injective h)
  exact ⟨g, hc, hi, cs04_cantorCopy_range g hc hi,
    fun x n => CantorScheme.map_mem ⟨x, hdom x⟩ n⟩

/-- Narrow analytic extraction to a Cantor lift in the Baire domain, not a
perfect subset of the closure of the analytic set. This remains a provider. -/
def CS04AnalyticInjectiveLift : Prop :=
  ∀ f : (ℕ → ℕ) → ℝ, Continuous f → ¬ (range f).Countable →
    ∃ g : (ℕ → Bool) → (ℕ → ℕ), Continuous g ∧ Injective (f ∘ g)

theorem cs04_analyticCantor_of_injectiveLift
    (hlift : CS04AnalyticInjectiveLift) : CS04AnalyticCantor := by
  intro S hs hu
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, hfs⟩
  · exact (hu countable_empty).elim
  · obtain ⟨g, hg, hi⟩ := hlift f hf (by simpa only [hfs] using hu)
    refine ⟨range (f ∘ g), ?_, cs04_cantorCopy_range (f ∘ g) (hf.comp hg) hi⟩
    rintro z ⟨x, rfl⟩
    rw [← hfs]
    exact ⟨g x, rfl⟩

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
