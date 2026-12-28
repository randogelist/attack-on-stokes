import RoyalCourtWOB.Spine.CylinderExample

/-!
For fixed layer and precision, finitely many eventually-zero inputs
already realize every projected word pair. Existence of a cutoff does
not supply a terminating method to recognize a sufficient cutoff.
-/
namespace RoyalCourtWOB

open Fusion FiniteRoute
set_option autoImplicit false
noncomputable section

universe u

namespace TreeBook

variable {ι : Type u} [LinearOrder ι] (B : TreeBook ι)

def seedAt (m : ℕ) : Vertex := pad (CylinderExample.cellAt m) false

theorem seed_eventually_zero (m : ℕ) :
    ∃ k, ∀ n ≥ k, seedAt m n = false := by
  refine ⟨(CylinderExample.cellAt m).1, ?_⟩
  intro n hn
  simp [seedAt, pad, Nat.not_lt.mpr hn]

theorem seed_hits_open {U : Set Vertex} (ho : IsOpen U) {x : Vertex} (hx : x ∈ U) :
    ∃ m, seedAt m ∈ U := by
  obtain ⟨c,hc⟩ := CylinderExample.open_has_cell ho hx
  refine ⟨Encodable.encode c, hc ?_⟩
  rw [seedAt, CylinderExample.cellAt_encode]
  exact pad_mem c false

def pairAt (i : ι) (x : Vertex) : Edge :=
  (B.imageAt i false x, B.imageAt i true x)

theorem edge_iff_pair (i : ι) (e : Edge) :
    (B.built i).edge e ↔ ∃ x, B.pairAt i x = e := by
  rw [B.built_eq i]
  exact CantorSplit.layer_edges (B.copy_spec i).2.1 e

theorem seed_record (i : ι) (d : ℕ) (e : Edge) (he : (B.built i).edge e) :
    ∃ m, record d (B.pairAt i (seedAt m)) = record d e := by
  obtain ⟨x, rfl⟩ := (B.edge_iff_pair i e).mp he
  let U := fun b : Bool => {y : Vertex |
    PathTest.agree d (B.imageAt i b x) (B.imageAt i b y)}
  have ho : ∀ b, IsOpen (U b) := fun b =>
    (agree_clopen d (B.imageAt i b x)).isOpen.preimage (B.image_embedding i b).1
  have hx : ∀ b, x ∈ U b := fun _ => PathTest.agree_of_eq d _ _ rfl
  obtain ⟨m, hm⟩ := seed_hits_open ((ho false).inter (ho true)) (x := x)
    ⟨hx false, hx true⟩
  refine ⟨m, Prod.ext ?_ ?_⟩
  · exact ((agree_iff d (B.imageAt i false x) (B.imageAt i false (seedAt m))).mp hm.1).symm
  · exact ((agree_iff d (B.imageAt i true x) (B.imageAt i true (seedAt m))).mp hm.2).symm

/-- An upper table need only cover the countable probe sequence. -/
theorem covers_iff_seeds (tab : Tables ι) :
    CoversEdges B.built tab ↔
      ∀ i d m, record d (B.pairAt i (seedAt m)) ∈ tab i d := by
  constructor
  · intro h i d m
    exact h i d _ ((B.edge_iff_pair i _).mpr ⟨seedAt m,rfl⟩)
  · intro h i d e he
    obtain ⟨m,hm⟩ := B.seed_record i d e he
    rw [← hm]
    exact h i d m

def row (i : ι) (d k : ℕ) : List (Pair d) :=
  (List.range k).map (fun m => record d (B.pairAt i (seedAt m)))

theorem mem_row (i : ι) (d k : ℕ) (w : Pair d) :
    w ∈ B.row i d k ↔ ∃ m < k, record d (B.pairAt i (seedAt m)) = w := by
  simp only [row, List.mem_map, List.mem_range]

theorem finite_bound (i : ι) (d : ℕ) (ws : List (Pair d))
    (h : ∀ w ∈ ws, ∃ m, record d (B.pairAt i (seedAt m)) = w) :
    ∃ k, ∀ w ∈ ws, ∃ m < k, record d (B.pairAt i (seedAt m)) = w := by
  induction ws with
  | nil => exact ⟨0, by simp⟩
  | cons w ws ih =>
    obtain ⟨m,hm⟩ := h w (by simp)
    obtain ⟨k,hk⟩ := ih (fun u hu => h u (List.mem_cons.mpr (Or.inr hu)))
    refine ⟨max (m+1) k, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with he | ht
    · subst u
      exact ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _), hm⟩
    · obtain ⟨n,hn,he⟩ := hk u ht
      exact ⟨n, lt_of_lt_of_le hn (le_max_right _ _), he⟩

def rowExact (i : ι) (d k : ℕ) : Prop :=
  ∀ w, w ∈ B.row i d k ↔ ∃ e, (B.built i).edge e ∧ record d e = w

theorem row_exists (i : ι) (d : ℕ) : ∃ k, B.rowExact i d k := by
  have hw : ∀ w ∈ projections B.built i d, ∃ m, record d (B.pairAt i (seedAt m)) = w := by
    intro w h
    obtain ⟨e,he,rfl⟩ := (projections_accurate B.built i d w).mp h
    exact B.seed_record i d e he
  obtain ⟨k,hk⟩ := B.finite_bound i d _ hw
  refine ⟨k, ?_⟩
  intro w
  rw [B.mem_row]
  constructor
  · rintro ⟨m,_,hm⟩
    exact ⟨B.pairAt i (seedAt m), (B.edge_iff_pair i _).mpr ⟨seedAt m,rfl⟩, hm⟩
  · exact fun h => hk w ((projections_accurate B.built i d w).mpr h)

def cutoff (i : ι) (d : ℕ) : ℕ := by
  classical
  exact Nat.find (B.row_exists i d)

def seedTables : Tables ι := fun i d => B.row i d (B.cutoff i d)

theorem seeds_accurate : Accurate B.built B.seedTables := by
  classical
  intro i d
  exact Nat.find_spec (B.row_exists i d)

theorem seed_exclusion :
    ∀ i, ∀ m : ℕ, ∃ d : ℕ, widthOK B.enumeration B.seedTables i m d = true :=
  (numeric_iff_fresh B.enumeration B.seeds_accurate B.all_closed).mpr B.fresh

end TreeBook
end
end RoyalCourtWOB
