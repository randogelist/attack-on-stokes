import BTierLeanTreeMirror.NativeImports.Nativizer02.SeriesCore
import Mathlib.MeasureTheory.Measure.NullMeasurable

open Set Function Filter Encodable MeasureTheory ENNReal
open scoped ENNReal Function BigOperators
set_option autoImplicit false

namespace BTierLeanTreeMirror.NativeImports.Nativizer02.CountableCore

theorem hasSum_comap_iff {γ δ : Type*} {g : γ → δ} (hg : Injective g)
    {f : δ → ℝ≥0∞} {a : ℝ≥0∞} {L : SummationFilter δ}
    (hf : ∀ x, x ∉ Set.range g → f x = 0) :
    HasSum (f ∘ g) a (L.comap ⟨g, hg⟩) ↔ HasSum f a L := by
  simp only [HasSum, SummationFilter.comap_filter, tendsto_map'_iff, comp_apply,
    Embedding.coeFn_mk, Function.comp_def]
  refine tendsto_congr fun s ↦ ?_
  rw [s.sum_preimage]
  exact fun x _ h ↦ hf x h

theorem hasSum_iff {γ δ : Type*} {g : γ → δ} (hg : Injective g)
    {f : δ → ℝ≥0∞} {a : ℝ≥0∞}
    (hf : ∀ x, x ∉ Set.range g → f x = 0) :
    HasSum (f ∘ g) a ↔ HasSum f a := by
  rw [← hasSum_comap_iff hg hf, SummationFilter.comap_unconditional]

theorem tsum_eq_of_injective {γ δ : Type*} {g : γ → δ} (hg : Injective g)
    {f : δ → ℝ≥0∞} (hf : ∀ y, y ∉ Set.range g → f y = 0) :
    (∑' x, f (g x)) = ∑' y, f y := by
  have hs : HasSum f (∑' y, f y) := SeriesCore.summable.hasSum
  exact ((hasSum_iff hg hf).2 hs).tsum_eq

theorem tsum_extend_zero {γ δ : Type*} {g : γ → δ} (hg : Injective g)
    (f : γ → ℝ≥0∞) :
    (∑' y, Function.extend g f (fun _ : δ => 0) y) = ∑' x, f x := by
  have hz : ∀ y, y ∉ Set.range g → Function.extend g f (fun _ : δ => 0) y = 0 := by
    intro y hy
    exact Function.extend_apply' f (fun _ : δ => 0) y hy
  calc
    (∑' y, Function.extend g f (fun _ : δ => 0) y) =
        ∑' x, Function.extend g f (fun _ : δ => 0) (g x) :=
      (tsum_eq_of_injective hg hz).symm
    _ = ∑' x, f x := tsum_congr fun x => hg.extend_apply f (fun _ : δ => 0) x

section Encoding

variable {α β : Type*} [Encodable β]

theorem iSup_decode₂ [CompleteLattice α] (f : β → α) :
    ⨆ (i : ℕ) (b ∈ decode₂ β i), f b = (⨆ b, f b) := by
  rw [iSup_comm]
  simp only [mem_decode₂, iSup_iSup_eq_right]

theorem iUnion_decode₂ (f : β → Set α) :
    ⋃ (i : ℕ) (b ∈ decode₂ β i), f b = ⋃ b, f b :=
  iSup_decode₂ f

theorem iUnion_decode₂_cases {f : β → Set α} {C : Set α → Prop}
    (H0 : C ∅) (H1 : ∀ b, C (f b)) {n} :
    C (⋃ b ∈ decode₂ β n, f b) :=
  match decode₂ β n with
  | none => by
    simp only [Option.mem_def, iUnion_of_empty, iUnion_empty, reduceCtorEq]
    exact H0
  | some b => by
    convert! H1 b
    simp

theorem iUnion_decode₂_disjoint_on {f : β → Set α}
    (hd : Pairwise (Disjoint on f)) :
    Pairwise (Disjoint on fun i => ⋃ b ∈ decode₂ β i, f b) := by
  rintro i j ij
  refine disjoint_left.mpr fun x => ?_
  suffices ∀ a, encode a = i → x ∈ f a → ∀ b, encode b = j → x ∉ f b by
    simpa [decode₂_eq_some]
  rintro a rfl ha b rfl hb
  exact (hd (mt (congr_arg encode) ij)).le_bot ⟨ha, hb⟩

theorem tsum_iSup_decode₂ [CompleteLattice α] (m : α → ℝ≥0∞)
    (m0 : m ⊥ = 0) (s : β → α) :
    ∑' i : ℕ, m (⨆ b ∈ decode₂ β i, s b) = ∑' b : β, m (s b) := by
  rw [← tsum_extend_zero (@encode_injective β _)]
  refine tsum_congr fun n ↦ ?_
  rcases em (n ∈ Set.range (encode : β → ℕ)) with ⟨a, rfl⟩ | hn
  · simp [encode_injective.extend_apply]
  · rw [extend_apply' _ _ _ hn]
    rw [← decode₂_ne_none_iff, ne_eq, not_not] at hn
    simp [hn, m0]

theorem tsum_iUnion_decode₂ (m : Set α → ℝ≥0∞) (m0 : m ∅ = 0)
    (s : β → Set α) :
    ∑' i : ℕ, m (⋃ b ∈ decode₂ β i, s b) = ∑' b : β, m (s b) :=
  tsum_iSup_decode₂ m m0 s

end Encoding

theorem rel_iUnion_tsum {α β : Type*} [Countable β]
    (m : Set α → ℝ≥0∞) (m0 : m ∅ = 0) (R : ℝ≥0∞ → ℝ≥0∞ → Prop)
    (m_iUnion : ∀ s : ℕ → Set α, R (m (⋃ i, s i)) (∑' i, m (s i)))
    (s : β → Set α) : R (m (⋃ b, s b)) (∑' b, m (s b)) := by
  cases nonempty_encodable β
  rw [← iUnion_decode₂, ← tsum_iUnion_decode₂ m m0 s]
  exact m_iUnion _

section NaturalDisjointification

variable {α : Type*}

def disjointedNat (f : ℕ → Set α) (n : ℕ) : Set α :=
  {x | x ∈ f n ∧ ∀ j < n, x ∉ f j}

theorem disjointedNat_subset (f : ℕ → Set α) (n : ℕ) :
    disjointedNat f n ⊆ f n := fun _ h => h.1

theorem disjoint_disjointedNat (f : ℕ → Set α) :
    Pairwise (Disjoint on disjointedNat f) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

theorem iUnion_disjointedNat (f : ℕ → Set α) :
    (⋃ n, disjointedNat f n) = ⋃ n, f n := by
  classical
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn.1⟩
  · intro hx
    have hex : ∃ n : ℕ, x ∈ f n := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    intro j hj hjmem
    exact (not_le_of_gt hj) (Nat.find_min' hex hjmem)

theorem outerMeasure_iUnion_le {ι : Type*} [Countable ι]
    (m : OuterMeasure α) (s : ι → Set α) :
    m (⋃ i, s i) ≤ ∑' i, m (s i) := by
  refine rel_iUnion_tsum (fun t => m t) m.empty (· ≤ ·) (fun t => ?_) s
  calc
    m (⋃ i, t i) = m (⋃ i, disjointedNat t i) := by rw [iUnion_disjointedNat]
    _ ≤ ∑' i, m (disjointedNat t i) := m.iUnion_nat _ (disjoint_disjointedNat t)
    _ ≤ ∑' i, m (t i) :=
      SeriesCore.tsum_le_tsum fun i => m.mono (disjointedNat_subset t i)

end NaturalDisjointification

end BTierLeanTreeMirror.NativeImports.Nativizer02.CountableCore
