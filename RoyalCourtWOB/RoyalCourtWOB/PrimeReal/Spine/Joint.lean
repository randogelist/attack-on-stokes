import RoyalCourtWOB.PrimeReal.Spine.BX37
import RoyalCourtWOB.PrimeReal.Spine.RootBoundary
import RoyalCourtWOB.PrimeReal.Spine.MarkerChoice

/-!
Input positions for the harmonic construction. The marker digits are
chosen here, after the reserve and the free positions have been fixed.
The arithmetic conditions involve no ultrafilter or inner model.
-/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
noncomputable section
open scoped Classical
universe u

structure Positions where
  filler : ℕ → ℕ
  free : ℕ → ℕ
  candidates : Set ℕ
  reserve : ReserveIndices filler
  increasing : StrictMono free
  roots : ∀ i, Root (free i) ∧ 2^50 < free i
  spare : ∀ r ∈ candidates, Root r ∧ 2^50 < r
  unbounded : ∀ n : ℕ, ∃ r ∈ candidates, n < r
  apart : ∀ i j, free i ≠ filler j
  free_out : ∀ i, free i ∉ candidates
  filler_out : ∀ i, filler i ∉ candidates

def Layout.values (p : Layout) : Set ℕ → ℝ := z (weight ∘ p.marker)

def Layout.spaced (p : Layout) : Prop :=
  MarkerGap (weight ∘ p.marker) ∧
  Fast (weight ∘ p.marker) (commonDen (weight ∘ p.marker))

theorem Positions.layout (a : Positions) :
    ∃ p : Layout, p.free = a.free ∧ p.filler = a.filler ∧
      (∀ i, p.marker i ∈ a.candidates) ∧ p.spaced := by
  obtain ⟨s,hm,hs,hg,hf⟩ :=
    BX32_markers a.candidates (fun r hr => (a.spare r hr).1) a.unbounded
  let p : Layout := {
    filler := a.filler
    free := a.free
    marker := s
    reserve := a.reserve
    free_mono := a.increasing
    marker_mono := hm
    free_root := a.roots
    marker_root := fun i => a.spare _ (hs i)
    distinct := by
      intro i j he
      apply a.free_out i
      rw [he]
      exact hs j
    free_away := a.apart
    marker_away := by
      intro i j he
      apply a.filler_out j
      rw [← he]
      exact hs i
  }
  exact ⟨p,rfl,rfl,hs,hg,hf⟩

/-- All four assertions are calculated for the same marker sequence. -/
theorem Layout.decoding (p : Layout) (h : p.spaced) :
    Function.Injective p.values ∧ BinaryCode p.values ∧ Separated p.values ∧
      ∀ n : ℕ, ∃ q : ℚ, p.values {n} = (q : ℝ) :=
  ⟨(BX32 h.1).1, (BX32 h.1).2, BX36_series h.1 h.2,
    fun n => ⟨_, z_singleton (weight ∘ p.marker) n⟩⟩

def PrimeRepresentation (p : Layout) : Prop :=
  (∀ A : Set ℕ,
    (∀ r ∈ p.support A, Root r) ∧ mass (p.support A) = 1/2 ∧
    (∀ n, p.free n ∈ p.support A ↔ n ∈ A) ∧
    (∀ n, p.marker n ∈ p.support A ↔ n ∈ A) ∧
    mass (p.support A ∩ Set.range p.marker) = p.values A) ∧
  Function.Injective p.support ∧
  (∀ N : ℕ, ∃ m : ℕ, ∀ A B : Set ℕ,
    (∀ i < m, i ∈ A ↔ i ∈ B) → ∀ r < N, r ∈ p.support A ↔ r ∈ p.support B) ∧
  (∀ X : ℕ, 0 < X → 1 ≤ 2 * (tailCap X : ℝ) * 3^(reserveThrough p.reserved X).card)

theorem Layout.representation (p : Layout) : PrimeRepresentation p :=
  ⟨BX33_prime p,p.injective,p.support_finite,p.lower⟩

/-- In particular, the arithmetic part has no set-theoretic parameters. -/
theorem BX31_to_BX36 (a : Positions) :
    ∃ p : Layout, p.free = a.free ∧ p.filler = a.filler ∧ p.spaced ∧
      PrimeRepresentation p ∧ BinaryCode p.values ∧
      (∀ U, Ultra U ↔ ∃ f, Normalized p.values f ∧ Decodes p.values f = U) ∧
      (∀ U, Ultra U ∧ Free U ↔ ∃ f, Functional p.values f ∧ Decodes p.values f = U ∧
        ∀ g, Functional p.values g → Decodes p.values g = U →
          Set.EqOn f g {x | InDomain p.values x}) := by
  obtain ⟨p,hf,he,_,h⟩ := a.layout
  obtain ⟨hi,hb,hs,hr⟩ := p.decoding h
  exact ⟨p,hf,he,h,p.representation,hb,BX35 hb hi,BX36 hs hb hr⟩

/-- The old graph is specified only at inputs with old presentations. -/
def PrimeSeparation (p : Layout) (M : House) (O V : Family)
    (inside : (ℝ → ℚ) → Prop) (ι : Type u) : Prop :=
  PrimeRepresentation p ∧ Function.Injective p.values ∧ BinaryCode p.values ∧
  LocalSolutions O V p.values inside ι ∧
  (∃ f, Functional p.values f ∧ Prescribed O V p.values f) ∧
  ¬ ∃ f, inside f ∧ Functional p.values f ∧ Prescribed O V p.values f

theorem BX37_joint {M : House} {O V : Family} {ι : Type u}
    {inside : (ℝ → ℚ) → Prop} (p : Layout) (h : p.spaced) (t : OldTrace O V)
    (vis : Visibility M p.values inside) (pool : Supply M ι)
    (block : ∀ U, M.family U → Ultra U → ExtendsFamily V U → False) :
    PrimeSeparation p M O V inside ι := by
  obtain ⟨hi,hb,hs,_⟩ := p.decoding h
  exact ⟨p.representation,hi,hb,BX37 t hs hb vis pool block⟩

/-- Version of the blocked requirements (60) with an arbitrary layer
index. It suffices that every demand is an old accepted set. -/
theorem BX35_demands {κ : Type*} {M : House} {O V : Family} {ι : Type u}
    {inside : (ℝ → ℚ) → Prop} (p : Layout) (h : p.spaced) (t : OldTrace O V)
    (vis : Visibility M p.values inside) (pool : Supply M ι)
    (B : κ → Set ℕ) (hB : ∀ i, V (B i)) (s : Set κ) (hc : s.Countable) :
    ∃ f : ι → ℝ → ℚ,
      (∀ i, inside (f i) ∧ Normalized p.values (f i) ∧
        (∀ j ∈ s, f i (p.values (B j)) = 1) ∧ (∀ n : ℕ, f i (p.values {n}) = 0)) ∧
      (∀ i j, i ≠ j → ¬ BelowRK (Decodes p.values (f i)) (Decodes p.values (f j))) := by
  obtain ⟨_,_,hs,hr⟩ := p.decoding h
  let G := fun j => p.values (B j)
  have old : ∀ x ∈ G '' s, OldPoint O p.values x := by
    rintro _ ⟨j,_,rfl⟩
    refine ⟨0,[(1,B j)],?_,by simp [G, eval]⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact t.old _ (hB j)
  obtain ⟨f,hf,hapart,hagree⟩ := BX37_countable t hs vis pool (G '' s) (hc.image G) old
  obtain ⟨g,_,hg⟩ := BX37_outer t hs
  refine ⟨f,fun i => ⟨(hf i).1,(hf i).2.1.normalized,?_,?_⟩,hapart⟩
  · intro j hj
    have e : f i (p.values (B j)) = g (p.values (B j)) :=
      hagree g hg i (show G j ∈ G '' s from ⟨j,hj,rfl⟩)
    exact e.trans ((hg.code _ (t.old _ (hB j))).trans ((vote_one_iff _ _).mpr (hB j)))
  · intro n
    obtain ⟨q,hq⟩ := hr n
    rw [hq]
    exact (hf i).2.1.rational q

end
end RoyalCourtWOB.PrimeReal
