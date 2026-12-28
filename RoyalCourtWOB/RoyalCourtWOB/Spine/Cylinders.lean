import RoyalCourtWOB.Spine.CantorLimit

/-! A finite word represents a nonempty clopen subset of Cantor space.
A closed relation with singleton or empty vertical sections can be avoided
by shrinking any prescribed pair of cylinders. -/
namespace RoyalCourtWOB.Fusion

open FiniteRoute
set_option autoImplicit false

abbrev Cell := Σ d : ℕ, Word d

def stem (d : ℕ) (x : Vertex) : Cell := ⟨d, trunc d x⟩

def body (c : Cell) : Set Vertex := {x | c.2 = trunc c.1 x}

def pad (c : Cell) (b : Bool) : Vertex :=
  fun i => if h : i < c.1 then c.2 ⟨i,h⟩ else b

theorem pad_mem (c : Cell) (b : Bool) : pad c b ∈ body c := by
  change c.2 = trunc c.1 (pad c b)
  funext j
  simp [trunc, pad, j.isLt]

theorem two_points (c : Cell) : pad c false ≠ pad c true := by
  intro he
  have hh := congrFun he c.1
  simp [pad] at hh

theorem stem_mem (x : Vertex) (d : ℕ) (y : Vertex) :
    y ∈ body (stem d x) ↔ PathTest.agree d x y :=
  (agree_iff d x y).symm

theorem stem_sub {c : Cell} {x : Vertex} (hx : x ∈ body c)
    {d : ℕ} (h : c.1 ≤ d) : body (stem d x) ⊆ body c := by
  intro y hy
  have he := agree_shrink h x y ((stem_mem x d y).mp hy)
  exact Eq.trans (show c.2 = trunc c.1 x from hx) ((agree_iff _ _ _).mp he)

theorem body_closed (c : Cell) : IsClosed (body c) := by
  have he : body c = {y | PathTest.agree c.1 (pad c false) y} := by
    ext y
    have hh : c.2 = trunc c.1 (pad c false) := pad_mem c false
    change c.2 = trunc c.1 y ↔ PathTest.agree c.1 (pad c false) y
    rw [agree_iff, ← hh]
  rw [he]
  exact (agree_clopen _ _).isClosed

def narrow (n : ℕ) (c : Cell) : Cell := stem (max n c.1) (pad c false)

theorem narrow_sub (n : ℕ) (c : Cell) : body (narrow n c) ⊆ body c :=
  stem_sub (pad_mem c false) (le_max_right _ _)

theorem narrow_small (n : ℕ) (c : Cell) {x y : Vertex}
    (hx : x ∈ body (narrow n c)) (hy : y ∈ body (narrow n c)) :
    PathTest.agree n x y := by
  let d := max n c.1
  have hx' : trunc d (pad c false) = trunc d x := hx
  have hy' : trunc d (pad c false) = trunc d y := hy
  exact agree_shrink (le_max_left n c.1) _ _ ((agree_iff d _ _).mpr (hx'.symm.trans hy'))

def Functional (R : Set Edge) : Prop :=
  ∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z

def Avoids (R : Set Edge) (c e : Cell) : Prop :=
  ∀ x ∈ body c, ∀ y ∈ body e, (x,y) ∉ R

/-- A missing pair is already excluded at some common finite width. -/
theorem finite_gap {R : Set Edge} (hc : IsClosed R) {x y : Vertex}
    (hm : (x,y) ∉ R) : ∃ d, Avoids R (stem d x) (stem d y) := by
  let bad : ℕ → Set Edge := fun n =>
    {z | z ∈ R ∧ PathTest.agree n x z.1 ∧ PathTest.agree n y z.2}
  have closed (n : ℕ) : IsClosed (bad n) :=
    hc.inter (((agree_clopen n x).isClosed.preimage continuous_fst).inter
      ((agree_clopen n y).isClosed.preimage continuous_snd))
  have step (n : ℕ) : bad (n+1) ⊆ bad n := by
    intro z hz
    exact ⟨hz.1, hz.2.1.1, hz.2.2.1⟩
  have hempty : ∃ n, ¬ (bad n).Nonempty := by
    by_contra hn
    have hne (n : ℕ) : (bad n).Nonempty := by
      by_contra hh
      exact hn ⟨n, hh⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      bad step hne (closed 0).isCompact closed
    have hall : ∀ n, z ∈ bad n := Set.mem_iInter.mp hz
    have hx : x = z.1 := PathTest.eq_of_agree (fun n => (hall n).2.1)
    have hy : y = z.2 := PathTest.eq_of_agree (fun n => (hall n).2.2)
    apply hm
    rw [hx, hy]
    exact (hall 0).1
  obtain ⟨n, hn⟩ := hempty
  refine ⟨n, ?_⟩
  intro u hu v hv h
  exact hn ⟨(u,v), h, (stem_mem x n u).mp hu, (stem_mem y n v).mp hv⟩

theorem shrink_pair {R : Set Edge} (hc : IsClosed R) (hf : Functional R)
    (c e : Cell) : ∃ u v, body u ⊆ body c ∧ body v ⊆ body e ∧ Avoids R u v := by
  let x := pad c false
  have miss : ∃ y ∈ body e, (x,y) ∉ R := by
    by_cases h : (x, pad e false) ∈ R
    · exact ⟨pad e true, pad_mem e true, fun h' => two_points e (hf _ _ _ h h')⟩
    · exact ⟨pad e false, pad_mem e false, h⟩
  obtain ⟨y, hy, hm⟩ := miss
  obtain ⟨d, hd⟩ := finite_gap hc hm
  let m := max d (max c.1 e.1)
  have hc' : c.1 ≤ m := le_trans (le_max_left c.1 e.1) (le_max_right _ _)
  have he' : e.1 ≤ m := le_trans (le_max_right c.1 e.1) (le_max_right _ _)
  have hdm : d ≤ m := le_max_left _ _
  refine ⟨stem m x, stem m y, stem_sub (pad_mem c false) hc', stem_sub hy he', ?_⟩
  intro a ha b hb
  exact hd a ((stem_mem x d a).mpr (agree_shrink hdm x a ((stem_mem x m a).mp ha)))
    b ((stem_mem y d b).mpr (agree_shrink hdm y b ((stem_mem y m b).mp hb)))

end RoyalCourtWOB.Fusion
