import RoyalCourtWOB.Spine.Projection

/-! The finite edge filter is a single projection of the coded edge family. -/
namespace RoyalCourtWOB.Codes

set_option autoImplicit false
noncomputable section

def unpackEdge (v : Vertex) : Edge :=
  (fun i => v (2*i), fun i => v (2*i+1))

theorem unpack_pair (a b : Vertex) : unpackEdge (pairVertex a b) = (a,b) := by
  apply Prod.ext
  · funext i
    change pairVertex a b (2*i) = a i
    have hm : (2*i) % 2 = 0 := by omega
    have hd : (2*i) / 2 = i := by omega
    simp only [pairVertex, hm, if_true, hd]
  · funext i
    change pairVertex a b (2*i+1) = b i
    have hm : (2*i+1) % 2 ≠ 0 := by omega
    have hd : (2*i+1) / 2 = i := by omega
    simp only [pairVertex, if_neg hm, hd]

def graphFamily (G : Graph) : Family := fun s => G (unpackEdge (wordOf s))

def edgeTest : DigitTest :=
  fun k n x y => (∀ i < k, Cuts (testColor n) (unpackEdge (y i))) → x n = true

theorem edge_window : Windowed edgeTest := by
  intro k n
  obtain ⟨m, hm⟩ := testColor_window n
  refine ⟨k+n+2*m+2, ?_⟩
  intro x x' y y' hx hy
  have hh (i : ℕ) (hi : i < k) :
      Cuts (testColor n) (unpackEdge (y i)) ↔ Cuts (testColor n) (unpackEdge (y' i)) := by
    have ha := hm (unpackEdge (y i)).1 (unpackEdge (y' i)).1
      (fun j hj => hy i (by omega) (2*j) (by omega))
    have hb := hm (unpackEdge (y i)).2 (unpackEdge (y' i)).2
      (fun j hj => hy i (by omega) (2*j+1) (by omega))
    unfold Cuts
    rw [ha, hb]
  unfold edgeTest
  rw [hx n (by omega)]
  constructor
  · intro h hp
    exact h (fun i hi => (hh i hi).mpr (hp i hi))
  · intro h hp
    exact h (fun i hi => (hh i hi).mp (hp i hi))

private theorem list_index (es : List Edge) :
    ∃ (k : ℕ) (f : ℕ → Edge), ∀ e, e ∈ es ↔ ∃ i < k, f i = e := by
  induction es with
  | nil =>
    refine ⟨0, fun _ => (fun _ => false, fun _ => false), ?_⟩
    intro e
    simp
  | cons a es ih =>
    obtain ⟨k, f, hf⟩ := ih
    let g : ℕ → Edge := fun i => if i = k then a else f i
    refine ⟨k+1, g, ?_⟩
    intro e
    rw [List.mem_cons, hf e]
    constructor
    · rintro (he | ⟨i,hi,he⟩)
      · exact ⟨k, by omega, by simp [g, he]⟩
      · exact ⟨i, by omega, by simpa only [g, if_neg (show i ≠ k by omega)] using he⟩
    · rintro ⟨i, hi, he⟩
      by_cases hik : i = k
      · subst i
        left
        simpa [g] using he.symm
      · right
        exact ⟨i, by omega, by simpa only [g, if_neg hik] using he⟩

theorem project_edges (G : Graph) :
    projectFamily (graphFamily G) edgeTest = edgeFilter G := by
  funext s
  apply propext
  constructor
  · rintro ⟨x, k, y, he, hG, hp⟩
    subst s
    let es := (List.range k).map (fun i => unpackEdge (y i))
    refine ⟨es, ?_, ?_⟩
    · intro e h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hh := hG i (List.mem_range.mp hi)
      unfold graphFamily at hh
      rw [word_code] at hh
      exact hh
    · intro n hn
      change x n = true
      apply hp n
      intro i hi
      exact hn (unpackEdge (y i)) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · rintro ⟨es, hG, hsub⟩
    obtain ⟨k, f, hf⟩ := list_index es
    let y : Tape := fun i => pairVertex (f i).1 (f i).2
    have he (i : ℕ) : unpackEdge (y i) = f i := by
      exact unpack_pair (f i).1 (f i).2
    refine ⟨wordOf s, k, y, code_word s, ?_, ?_⟩
    · intro i hi
      unfold graphFamily
      rw [word_code, he]
      exact hG _ ((hf (f i)).mpr ⟨i,hi,rfl⟩)
    · intro n hn
      change n ∈ vertexCode (wordOf s)
      rw [code_word]
      refine hsub (show n ∈ batch es from ?_)
      intro e h
      obtain ⟨i, hi, rfl⟩ := (hf e).mp h
      have hc := hn i hi
      rw [he] at hc
      exact hc

theorem ProjectionClosed.filter_mem {M : Z → Prop} (h : ProjectionClosed M)
    {G : Graph} (hg : M (familyCode (graphFamily G))) :
    M (familyCode (edgeFilter G)) := by
  rw [← project_edges]
  exact h _ _ hg edge_window

theorem traceClosed_of_projection {M : Z → Prop} (h : ProjectionClosed M)
    {G : Graph} (hg : M (familyCode (graphFamily G))) :
    TraceClosed (house M) G where
  filter_mem := h.filter_mem hg
  read_mem := fun _ hU => h.read_mem hU

end
end RoyalCourtWOB.Codes
