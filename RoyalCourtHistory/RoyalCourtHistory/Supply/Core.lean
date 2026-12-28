import RoyalCourtHistory.Supply.Matrix

/-! Compactness and finite tests for both versions of the construction. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section

abbrev Idx := Set ℕ
abbrev Test := ℕ → Prop
abbrev Rule := Set Test
def Holds (U : Point) (A : Rule) : Prop := ∀ q ∈ A, U.large q

structure Pattern where
  dom : Finset Idx
  val : Idx → Bool
  cols : Idx → Finset Idx

def Pattern.test (p : Pattern) (π : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i ∈ p.dom, makeMatrix.bit i (π n) = p.val i) ∧
  ∀ i ∈ p.dom, ∀ b ∈ p.cols i, makeMatrix.link i b (p.cols i).card (π n)

def principalAt (n : ℕ) : Point where
  large p := p n
  all := True.intro
  mono := fun {_p _q} h k => k n h
  both := fun {_p _q} h k => ⟨h,k⟩
  neg _ := Iff.rfl

open Filter in
theorem finLimit {I : Type} (V : Finset I → Point) :
    ∃ P : Point, ∀ q : Test, (∃ s : Finset I, ∀ u, s ⊆ u → (V u).large q) → P.large q := by
  classical
  let L := Ultrafilter.of (atTop : Filter (Finset I))
  let F : Filter (Finset I) := L
  let P : Point :=
    { large := fun q => {s | (V s).large q} ∈ F
      all := mem_of_superset univ_mem (fun s _ => (V s).all)
      mono := by
        intro p q hp h
        exact mem_of_superset hp (fun s hs => (V s).mono hs h)
      both := by
        intro p q hp hq
        exact mem_of_superset (inter_mem hp hq) (fun s hs => (V s).both hs.1 hs.2)
      neg := by
        intro q
        have e : {s | (V s).large (fun n => ¬ q n)} = {s | (V s).large q}ᶜ := by
          ext s
          exact (V s).neg q
        change {s | (V s).large (fun n => ¬ q n)} ∈ F ↔ {s | (V s).large q} ∉ F
        rw [e]
        exact Ultrafilter.compl_mem_iff_notMem (f := L) }
  refine ⟨P,?_⟩
  rintro q ⟨s,hs⟩
  have h : {u | (V u).large q} ∈ (atTop : Filter (Finset I)) :=
    mem_of_superset (mem_atTop s) (fun u hu => hs u hu)
  exact Ultrafilter.of_le (atTop : Filter (Finset I)) h

end
end RoyalCourtHistory.Supply
