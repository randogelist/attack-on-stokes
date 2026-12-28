import RoyalCourtWOB.Spine.FiniteRoute

/-!
Nested closed boxes in binary Cantor space. The output is defined bit by
bit. Compactness supplies a point for a fixed input only inside the proof
that these bits give a member of every box.
-/

namespace RoyalCourtWOB

set_option autoImplicit false

open scoped Topology

/-- Agreement on the first n coordinates defines a clopen cylinder. -/
theorem agree_clopen (n : ℕ) (x : Vertex) :
    IsClopen {y | PathTest.agree n x y} := by
  induction n with
  | zero => exact isClopen_univ
  | succ n ih =>
    have bit : IsClopen {b : Bool | x n = b} := isClopen_discrete _
    have proj : Continuous (fun y : Vertex => y n) := continuous_apply n
    have cylinder : IsClopen {y : Vertex | x n = y n} :=
      bit.preimage proj
    exact ih.inter cylinder

private theorem bit_eq_of_true_iff (a b : Bool) (h : a = true ↔ b = true) :
    a = b := by
  cases a <;> cases b <;> simp_all

noncomputable def limitMap (B : ℕ → Vertex → Set Vertex) : Vertex → Vertex := by
  classical
  exact fun x k => decide (∀ u ∈ B (k + 1) x, u k = true)

/-- Stability on input prefixes and agreement on output prefixes give
continuity of the limit selected by the nested boxes. -/
theorem limitMap_spec (B : ℕ → Vertex → Set Vertex)
    (closed : ∀ n x, IsClosed (B n x))
    (nonempty : ∀ n x, (B n x).Nonempty)
    (smaller : ∀ n x, B (n+1) x ⊆ B n x)
    (stable : ∀ n x y, PathTest.agree n x y → B n x = B n y)
    (small : ∀ n x, ∀ u ∈ B n x, ∀ v ∈ B n x, PathTest.agree n u v) :
    Continuous (limitMap B) ∧ ∀ n x, limitMap B x ∈ B n x := by
  classical
  let f := limitMap B
  have member : ∀ n x, f x ∈ B n x := by
    intro n x
    obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m => B m x) (fun m => smaller m x) (fun m => nonempty m x)
      (closed 0 x).isCompact (fun m => closed m x)
    have hall : ∀ m, u ∈ B m x := Set.mem_iInter.mp hu
    have heq : f x = u := by
      funext k
      apply bit_eq_of_true_iff
      dsimp only [f, limitMap]
      rw [decide_eq_true_eq]
      constructor
      · intro h
        exact h u (hall (k + 1))
      · intro h v hv
        have hvu : v k = u k := (small (k + 1) x v hv u (hall (k + 1))).2
        exact hvu.trans h
    rw [heq]
    exact hall n
  refine ⟨?_, member⟩
  apply continuous_pi
  intro k
  apply continuous_def.mpr
  intro s _hs
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hN : {y | PathTest.agree (k + 1) x y} ∈ 𝓝 x :=
    (agree_clopen (k + 1) x).isOpen.mem_nhds (PathTest.agree_of_eq (k + 1) x x rfl)
  refine Filter.mem_of_superset hN ?_
  intro y hy
  have hxy : f x ∈ B (k + 1) y := by
    rw [← stable (k + 1) x y hy]
    exact member (k + 1) x
  have heq : f y k = f x k :=
    (small (k + 1) y (f y) (member (k + 1) y) (f x) hxy).2
  change f y k ∈ s
  rw [heq]
  exact hx

theorem cantor_limit (B : ℕ → Vertex → Set Vertex)
    (closed : ∀ n x, IsClosed (B n x))
    (nonempty : ∀ n x, (B n x).Nonempty)
    (smaller : ∀ n x, B (n+1) x ⊆ B n x)
    (stable : ∀ n x y, PathTest.agree n x y → B n x = B n y)
    (small : ∀ n x, ∀ u ∈ B n x, ∀ v ∈ B n x, PathTest.agree n u v) :
    ∃ f : Vertex → Vertex, Continuous f ∧ ∀ n x, f x ∈ B n x := by
  exact ⟨limitMap B, limitMap_spec B closed nonempty smaller stable small⟩

end RoyalCourtWOB
