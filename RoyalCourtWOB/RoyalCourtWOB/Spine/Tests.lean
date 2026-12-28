import RoyalCourtWOB.Spine.Basic

namespace RoyalCourtWOB

-- Store the newest bit first. Equality of these lists is agreement below k.
private def vertexPrefix : ℕ → Vertex → List Bool
  | 0, _ => []
  | k + 1, v => v k :: vertexPrefix k v

/-- A natural number codes a prefix length and a finite list of accepted words. -/
def testColor (n : ℕ) (v : Vertex) : Prop :=
  ∃ t : ℕ × List (List Bool),
    Encodable.encode t = n ∧ vertexPrefix t.1 v ∈ t.2

private theorem testColor_encode (k : ℕ) (words : List (List Bool)) (v : Vertex) :
    testColor (Encodable.encode (k, words)) v ↔ vertexPrefix k v ∈ words := by
  constructor
  · rintro ⟨t, he, ht⟩
    have h : t = (k, words) := Encodable.encode_injective he
    subst t
    exact ht
  · intro ht
    exact ⟨(k, words), rfl, ht⟩

private theorem prefix_agree {v w : Vertex} {k i : ℕ}
    (h : vertexPrefix k v = vertexPrefix k w) (hi : i < k) : v i = w i := by
  induction k with
  | zero => omega
  | succ k ih =>
    change v k :: vertexPrefix k v = w k :: vertexPrefix k w at h
    obtain ⟨htop, hrest⟩ := List.cons.inj h
    by_cases he : i = k
    · subst i
      exact htop
    · exact ih hrest (by omega)

private theorem pairBound (v w : Vertex) :
    ∃ k : ℕ, ∀ m : ℕ, k ≤ m → vertexPrefix m v = vertexPrefix m w → v = w := by
  by_cases h : v = w
  · exact ⟨0, fun _ _ _ => h⟩
  · have hd : ∃ i : ℕ, v i ≠ w i := by
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hd
    refine ⟨i + 1, ?_⟩
    intro m hm he
    exact (hi (prefix_agree he (show i < m from hm))).elim

private theorem finiteBound {α : Type} (xs : List α) (P : α → ℕ → Prop)
    (h : ∀ x, ∃ k : ℕ, ∀ m : ℕ, k ≤ m → P x m) :
    ∃ k : ℕ, ∀ m : ℕ, k ≤ m → ∀ x ∈ xs, P x m := by
  induction xs with
  | nil =>
    refine ⟨0, ?_⟩
    intro m _ x hx
    simp at hx
  | cons a xs ih =>
    obtain ⟨ka, ha⟩ := h a
    obtain ⟨k, hk⟩ := ih
    refine ⟨max ka k, ?_⟩
    intro m hm x hx
    rcases List.mem_cons.mp hx with he | hx'
    · subst x
      exact ha m (le_trans (le_max_left _ _) hm)
    · exact hk m (le_trans (le_max_right _ _) hm) x hx'

private theorem separatePrefixes (vs : List Vertex) :
    ∃ k : ℕ, ∀ v ∈ vs, ∀ w ∈ vs, vertexPrefix k v = vertexPrefix k w → v = w := by
  have hv : ∀ v : Vertex, ∃ k : ℕ, ∀ m : ℕ, k ≤ m →
      ∀ w ∈ vs, vertexPrefix m v = vertexPrefix m w → v = w := by
    intro v
    exact finiteBound vs (fun w m => vertexPrefix m v = vertexPrefix m w → v = w)
      (pairBound v)
  obtain ⟨k, hk⟩ := finiteBound vs
    (fun v m => ∀ w ∈ vs, vertexPrefix m v = vertexPrefix m w → v = w) hv
  exact ⟨k, hk k le_rfl⟩

private theorem realizeVertices (vs : List Vertex) (c : Vertex → Prop) :
    ∃ n : ℕ, ∀ v ∈ vs, testColor n v ↔ c v := by
  classical
  obtain ⟨k, hk⟩ := separatePrefixes vs
  let positives := vs.filter (fun v => decide (c v))
  have hpos : ∀ v, v ∈ positives ↔ v ∈ vs ∧ c v := by
    intro v
    simp [positives]
  refine ⟨Encodable.encode (k, positives.map (vertexPrefix k)), ?_⟩
  intro v hv
  rw [testColor_encode, List.mem_map]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨hwv, hwc⟩ := (hpos w).mp hw
    have h : w = v := hk w hwv v hv he
    exact h ▸ hwc
  · intro h
    exact ⟨v, (hpos v).mpr ⟨hv, h⟩, rfl⟩

/-- A single test preserves all cuts of the prescribed finite list. -/
theorem realizeTests (edges : List Edge) (c : Vertex → Prop)
    (hc : ∀ e ∈ edges, Cuts c e) :
    ∃ n : ℕ, ∀ e ∈ edges, Cuts (testColor n) e := by
  let vs := edges.map (fun e => e.1) ++ edges.map (fun e => e.2)
  obtain ⟨n, hn⟩ := realizeVertices vs c
  refine ⟨n, ?_⟩
  intro e he
  have h₁ : e.1 ∈ vs := by
    apply List.mem_append.mpr
    exact Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩)
  have h₂ : e.2 ∈ vs := by
    apply List.mem_append.mpr
    exact Or.inr (List.mem_map.mpr ⟨e, he, rfl⟩)
  unfold Cuts
  rw [hn e.1 h₁, hn e.2 h₂]
  exact hc e he

private theorem prefix_from_agreement (v w : Vertex) (k : ℕ)
    (h : ∀ i < k, v i = w i) : vertexPrefix k v = vertexPrefix k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change v k :: vertexPrefix k v = w k :: vertexPrefix k w
    rw [h k (Nat.lt_succ_self k), ih (fun i hi => h i (by omega))]

/-- Every fixed numerical test is a cylinder. Unused natural numbers
give the constantly false predicate and have bound zero. -/
theorem testColor_window (n : ℕ) :
    ∃ k : ℕ, ∀ x y : Vertex, (∀ i < k, x i = y i) → (testColor n x ↔ testColor n y) := by
  by_cases hn : ∃ t : ℕ × List (List Bool), Encodable.encode t = n
  · obtain ⟨⟨k, words⟩, he⟩ := hn
    subst n
    refine ⟨k, ?_⟩
    intro x y h
    rw [testColor_encode, testColor_encode, prefix_from_agreement x y k h]
  · refine ⟨0, ?_⟩
    intro x y _
    constructor
    · rintro ⟨t, ht, _⟩
      exact (hn ⟨t, ht⟩).elim
    · rintro ⟨t, ht, _⟩
      exact (hn ⟨t, ht⟩).elim

end RoyalCourtWOB
