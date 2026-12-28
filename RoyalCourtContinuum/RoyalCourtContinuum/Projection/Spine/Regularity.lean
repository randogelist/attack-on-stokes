import RoyalCourtContinuum.Projection.Spine.Sampling
import RoyalCourtContinuum.Projection.Spine.Universal

/-! Regularity with the tests indexed by the subsets of α. A single
finite-range self-map of α fixes only finitely many subsets by preimage. -/
set_option autoImplicit false
namespace RoyalCourtContinuum.Projection
noncomputable section
open scoped Cardinal
universe u

variable {α β : Type u}

/-- The family indexed by A of large sets {i | A ∈ t i} is point finite. -/
def TestRegular (α : Type u) (V : Ultrafilter β) : Prop :=
  ∃ t : β → Finset (Set α), ∀ A : Set α, {i | A ∈ t i} ∈ V

/-- Finite-range self-maps fix each subset by preimage on a large set of indices. -/
def FiniteApproximation (α : Type u) (V : Ultrafilter β) : Prop :=
  ∃ f : β → α → α, (∀ i, (Set.range (f i)).Finite) ∧
    ∀ A : Set α, {i | f i ⁻¹' A = A} ∈ V

def SamplesAt (α : Type u) (V : Ultrafilter β) : Prop :=
  ∃ q : β → Ultrafilter α → α, (∀ i, (Set.range (q i)).Finite) ∧
    ∀ A : Set α, {i | ∀ U : Ultrafilter α, q i U ∈ A ↔ A ∈ U} ∈ V

theorem finite_fixed (f : α → α) (h : (Set.range f).Finite) :
    {A : Set α | f ⁻¹' A = A}.Finite := by
  classical
  letI : Fintype ↥(Set.range f) := h.fintype
  let pull (T : Set ↥(Set.range f)) : Set α :=
    {x | (⟨f x,x,rfl⟩ : ↥(Set.range f)) ∈ T}
  apply (Set.finite_range pull).subset
  intro A hA
  exact ⟨{y | y.val ∈ A}, (show f ⁻¹' A = A from hA)⟩

theorem approx_of_samples {V : Ultrafilter β} (h : SamplesAt α V) :
    FiniteApproximation α V := by
  obtain ⟨q,hq,ht⟩ := h
  refine ⟨fun i x => q i (pure x), ?_, ?_⟩
  · intro i
    apply (hq i).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨pure x,rfl⟩
  · intro A
    apply large_mono (ht A)
    intro i hi
    apply Set.ext
    intro x
    exact (hi (pure x)).trans Ultrafilter.mem_pure

theorem regular_of_approx {V : Ultrafilter β} (h : FiniteApproximation α V) :
    TestRegular α V := by
  classical
  obtain ⟨f,hf,ht⟩ := h
  refine ⟨fun i => (finite_fixed (f i) (hf i)).toFinset, ?_⟩
  intro A
  apply large_mono (ht A)
  intro i hi
  exact (Set.Finite.mem_toFinset (finite_fixed (f i) (hf i))).mpr hi


theorem samples_of_regular [Infinite α] {V : Ultrafilter β} (h : TestRegular α V) :
    SamplesAt α V := by
  obtain ⟨t,ht⟩ := h
  choose q hq htest using fun i => finite_sampler α (t i)
  refine ⟨q,hq,?_⟩
  intro A
  apply large_mono (ht A)
  intro i hi
  exact htest i A hi

theorem samples_iff_regular [Infinite α] (V : Ultrafilter β) :
    SamplesAt α V ↔ TestRegular α V :=
  ⟨fun h => regular_of_approx (approx_of_samples h), samples_of_regular⟩

theorem approx_iff_regular [Infinite α] (V : Ultrafilter β) :
    FiniteApproximation α V ↔ TestRegular α V :=
  ⟨regular_of_approx, fun h => approx_of_samples (samples_of_regular h)⟩

theorem universal_of_tables {V : Ultrafilter β} {q : β → Ultrafilter α → α}
    (ht : ∀ A : Set α, {i | ∀ U : Ultrafilter α, q i U ∈ A ↔ A ∈ U} ∈ V)
    (U : Ultrafilter α) : V.map (fun i => q i U) = U := by
  apply Ultrafilter.eq_of_le
  apply Filter.le_def.mpr
  intro A ha
  change {i | q i U ∈ A} ∈ V
  exact large_mono (ht A) (fun i hi => (hi U).mpr ha)

theorem universal_of_samples {V : Ultrafilter β} (h : SamplesAt α V) : UniversalOn α V := by
  obtain ⟨q,_,ht⟩ := h
  exact fun U => ⟨fun i => q i U, universal_of_tables ht U⟩

theorem size_of_finite_cover [Infinite β] (t : β → Set (Set α))
    (hf : ∀ i, (t i).Finite) (h : ∀ A : Set α, ∃ i, A ∈ t i) :
    (2 : Cardinal.{u}) ^ #α ≤ #β := by
  have ht : (⋃ i, t i) = Set.univ :=
    Set.eq_univ_of_forall (fun A => Set.mem_iUnion.mpr (h A))
  have small (i : β) : #(t i) ≤ #β := by
    letI : Fintype ↥(t i) := (hf i).fintype
    exact Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk β)
  have he : #(⋃ i, t i) ≤ #β := by
    calc
      _ ≤ Cardinal.sum (fun i => #(t i)) := Cardinal.mk_iUnion_le_sum_mk (f := t)
      _ ≤ Cardinal.sum (fun _ : β => #β) := Cardinal.sum_le_sum _ _ small
      _ = #β * #β := Cardinal.sum_const' _ _
      _ = #β := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk β)
  rw [ht, Cardinal.mk_univ, Cardinal.mk_set] at he
  exact he

theorem size_of_regular [Infinite β] {V : Ultrafilter β} (h : TestRegular α V) :
    (2 : Cardinal.{u}) ^ #α ≤ #β := by
  obtain ⟨t,ht⟩ := h
  apply size_of_finite_cover (fun i => (↑(t i) : Set (Set α))) (fun i => (t i).finite_toSet)
  intro A
  exact Ultrafilter.nonempty_of_mem (ht A)

theorem sampler_iff_size [Infinite α] [Infinite β] :
    CoherentSampler α β ↔ (2 : Cardinal.{u}) ^ #α ≤ #β := by
  constructor
  · rintro ⟨V,q,hq,ht⟩
    exact size_of_regular ((samples_iff_regular (α := α) V).mp ⟨q,hq,ht⟩)
  · exact sampler_of_le

/-- Each subset needs just one witness, with no ultrafilter in the definition. -/
def FiniteCover (α β : Type u) : Prop :=
  ∃ f : β → α → α, (∀ i, (Set.range (f i)).Finite) ∧
    ∀ A : Set α, ∃ i, f i ⁻¹' A = A

theorem cover_iff_size [Infinite α] [Infinite β] :
    FiniteCover α β ↔ (2 : Cardinal.{u}) ^ #α ≤ #β := by
  constructor
  · rintro ⟨f,hf,ht⟩
    exact size_of_finite_cover (fun i => {A : Set α | f i ⁻¹' A = A})
      (fun i => finite_fixed (f i) (hf i)) ht
  · intro h
    obtain ⟨V,q,hq,ht⟩ := sampler_of_le h
    obtain ⟨f,hf,hfix⟩ := approx_of_samples (α := α) (V := V) ⟨q,hq,ht⟩
    exact ⟨f,hf,fun A => Ultrafilter.nonempty_of_mem (hfix A)⟩

end
end RoyalCourtContinuum.Projection
