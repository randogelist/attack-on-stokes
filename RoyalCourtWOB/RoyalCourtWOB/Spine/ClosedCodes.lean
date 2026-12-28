import RoyalCourtWOB.Spine.Cylinders
import RoyalCourtWOB.Spine.Table

/-! A closed set of binary sequences is recovered exactly from the
finite cylinders that it meets. Projecting a family of these real codes
is one application of the table operation from r2. -/
namespace RoyalCourtWOB.Codes

open Fusion FiniteRoute
set_option autoImplicit false
noncomputable section

def cylinderCode (K : Set Vertex) : Set ℕ :=
  {n | ∃ c : Cell, Encodable.encode c = n ∧ ∃ x ∈ K, x ∈ body c}

theorem mem_cylinderCode (K : Set Vertex) (c : Cell) :
    Encodable.encode c ∈ cylinderCode K ↔ ∃ x ∈ K, x ∈ body c := by
  constructor
  · rintro ⟨e,he,h⟩
    have hh := Encodable.encode_injective he
    subst e
    exact h
  · exact fun h => ⟨c,rfl,h⟩

theorem closed_recovery {K : Set Vertex} (hk : IsClosed K) (x : Vertex) :
    x ∈ K ↔ ∀ c : Cell, x ∈ body c → Encodable.encode c ∈ cylinderCode K := by
  constructor
  · exact fun c₀ c hc => (mem_cylinderCode K c).mpr ⟨x,c₀,hc⟩
  · intro h
    let V : ℕ → Set Vertex := fun n => K ∩ body (stem n x)
    have hne (n : ℕ) : (V n).Nonempty := by
      obtain ⟨y,hy,hs⟩ := (mem_cylinderCode K (stem n x)).mp (h (stem n x) rfl)
      exact ⟨y,hy,hs⟩
    have hcl (n : ℕ) : IsClosed (V n) := hk.inter (body_closed _)
    have hd (n : ℕ) : V (n+1) ⊆ V n := by
      intro y hy
      have hh := (stem_mem x (n+1) y).mp hy.2
      exact ⟨hy.1, (stem_mem x n y).mpr hh.1⟩
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      V hd hne (hcl 0).isCompact hcl
    have hall : ∀ n, y ∈ V n := Set.mem_iInter.mp hy
    have he : x = y := PathTest.eq_of_agree (fun n => (stem_mem x n y).mp (hall n).2)
    rw [he]
    exact (hall 0).1

def cylinderTest : DigitTest :=
  fun k n x y => k = 1 ∧ ∀ c : Cell, Encodable.encode c = n → x ∈ body c → y 0 n = true

private theorem body_agreement (c : Cell) (x x' : Vertex)
    (h : ∀ j < c.1, x j = x' j) : x ∈ body c ↔ x' ∈ body c := by
  have he : trunc c.1 x = trunc c.1 x' := by
    funext j
    exact h j.val j.isLt
  change c.2 = trunc c.1 x ↔ c.2 = trunc c.1 x'
  rw [he]

theorem cylinder_window : Windowed cylinderTest := by
  intro k n
  by_cases hn : ∃ c : Cell, Encodable.encode c = n
  · obtain ⟨c, hc⟩ := hn
    refine ⟨n + c.1 + 1, ?_⟩
    intro x x' y y' hx hy
    have he := body_agreement c x x' (fun j hj => hx j (by omega))
    have hb := hy 0 (by omega) n (by omega)
    constructor
    · rintro ⟨hk, h⟩
      refine ⟨hk, ?_⟩
      intro e hec hm
      have eq := Encodable.encode_injective (hec.trans hc.symm)
      subst e
      exact hb.symm.trans (h c hc (he.mpr hm))
    · rintro ⟨hk, h⟩
      refine ⟨hk, ?_⟩
      intro e hec hm
      have eq := Encodable.encode_injective (hec.trans hc.symm)
      subst e
      exact hb.trans (h c hc (he.mp hm))
  · refine ⟨0, ?_⟩
    intro x x' y y' _ _
    exact ⟨fun h => ⟨h.1, fun c hc => (hn ⟨c,hc⟩).elim⟩,
      fun h => ⟨h.1, fun c hc => (hn ⟨c,hc⟩).elim⟩⟩

def catalog (K : Set Vertex → Prop) : Family :=
  fun s => ∃ T, K T ∧ cylinderCode T = s

theorem project_catalog (K : Set Vertex → Prop) (closed : ∀ T, K T → IsClosed T) :
    projectFamily (catalog K) cylinderTest = (fun s => ∃ T, K T ∧ wordOf s ∈ T) := by
  funext s
  apply propext
  constructor
  · rintro ⟨x,k,y,hs,hy,ht⟩
    have hk : k = 1 := (ht 0).1
    obtain ⟨T, hm, he⟩ := hy 0 (by omega)
    subst s
    rw [word_code]
    refine ⟨T, hm, (closed_recovery (closed T hm) x).mpr ?_⟩
    intro c hc
    rw [he]
    exact (ht (Encodable.encode c)).2 c rfl hc
  · rintro ⟨T, hm, hx⟩
    refine ⟨wordOf s, 1, fun _ => wordOf (cylinderCode T), code_word s, ?_, ?_⟩
    · intro i _
      exact ⟨T, hm, (code_word _).symm⟩
    · intro n
      refine ⟨rfl, ?_⟩
      intro c he hc
      subst n
      change Encodable.encode c ∈ vertexCode (wordOf (cylinderCode T))
      rw [code_word]
      exact (closed_recovery (closed T hm) _).mp hx c hc

end
end RoyalCourtWOB.Codes
