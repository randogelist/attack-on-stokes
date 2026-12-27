import FRONTIER10C.BorelPartition.Spine.Diagonal
import FRONTIER10C.BorelPartition.Spine.Slices
import FRONTIER10C.BorelPartition.Spine.Graph
import FRONTIER10C.BorelPartition.Spine.Fusion

/-! Two successive coordinate tests give full branching in every non-small Borel set. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! Refinement of non-small Borel subsets of E. -/
section
variable {I : Type} [TopologicalSpace I] [DiscreteTopology I]

private abbrev Room (E : Set (ℕ → I)) :=
  {D : Set (ℕ → I) // BorelSet D ∧ D ⊆ E ∧ ¬ SmallPartition D}

variable {E : Set (ℕ → I)}

private theorem room_nonempty (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (s : Room E) : s.val.Nonempty := by
  by_contra h
  apply s.property.2.2
  exact small_single hI s.property.1
    ⟨∅, Set.countable_empty, fun x hx => False.elim (h ⟨x, hx⟩)⟩

private theorem one_slice {J : Type} (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (hj : Cardinal.mk J ≤ Cardinal.mk I) (s : Room E) (g : (ℕ → I) → J)
    (hb : ∀ a, BorelSet {x | g x = a}) :
    ∃ t : Room E, t.val ⊆ s.val ∧ ∀ x ∈ t.val, ∀ y ∈ t.val, g x = g y := by
  classical
  have he : ∃ a : J, ¬ SmallPartition (s.val ∩ {x | g x = a}) := by
    by_contra! h
    exact s.property.2.2 (small_fibers hI hj s.val g h)
  obtain ⟨a, ha⟩ := he
  refine ⟨⟨s.val ∩ {x | g x = a}, bp_inter s.property.1 (hb a),
    Set.inter_subset_left.trans s.property.2.1, ha⟩, Set.inter_subset_left, ?_⟩
  intro x hx y hy
  have hx' : g x = a := hx.2
  have hy' : g y = a := hy.2
  exact hx'.trans hy'.symm

/-- At stage k only the kth input symbol and the kth witness symbol
must be fixed. Earlier choices persist because the sets are nested. -/
private theorem fix_coordinate (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (w : (ℕ → I) → (ℕ → ℕ)) (hw : ∀ n k : ℕ, BorelSet {x | w x n = k})
    (s : Room E) (k : ℕ) :
    ∃ t : Room E, t.val ⊆ s.val ∧ ∀ x ∈ t.val, ∀ y ∈ t.val,
      x k = y k ∧ w x k = w y k := by
  obtain ⟨u, hu, he⟩ := one_slice hI (J := I) le_rfl s (fun x => x k)
    (fun a => bp_test k (fun i => i = a))
  obtain ⟨v, hv, hf⟩ := one_slice hI (bp_nat_le hI) u (fun x => w x k) (hw k)
  refine ⟨v, hv.trans hu, ?_⟩
  intro x hx y hy
  exact ⟨he x (hv hx) y (hv hy), hf x hx y hy⟩

/-- Split on a single coordinate and decode each chosen child everywhere
by a function whose preimage of every set is open. -/
private theorem level_split {J : Type} [Nonempty J]
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (s : Room E) (n : ℕ) (hj : Cardinal.mk J ≤ Cardinal.aleph (n : Ordinal.{0})) :
    ∃ (r : (ℕ → I) → J) (t : J → Room E),
      (∀ U : Set J, IsOpen (r ⁻¹' U)) ∧ (∀ j, (t j).val ⊆ s.val) ∧
        ∀ j, ∀ x ∈ (t j).val, r x = j := by
  classical
  obtain ⟨k, hk⟩ := many_slices hI s.property.1 s.property.2.2 n
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (hj.trans hk)
  let a : J → I := fun j => (e j).val
  have ha : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  let t (j : J) : Room E :=
    ⟨s.val ∩ {x | x k = a j}, bp_inter s.property.1 (bp_test k (fun i => i = a j)),
      Set.inter_subset_left.trans s.property.2.1, (e j).property⟩
  refine ⟨fun x => Function.invFun a (x k), t, ?_, fun _ => Set.inter_subset_left, ?_⟩
  · intro U
    exact (isOpen_discrete ((Function.invFun a) ⁻¹' U)).preimage
      (continuous_apply (A := fun _ : ℕ => I) k)
  · intro j x hx
    have h : x k = a j := hx.2
    change Function.invFun a (x k) = j
    rw [h]
    exact Function.leftInverse_invFun ha j

/-- First read a natural number n, then one of ℵ_n symbols.
The second coordinate test may depend on the first answer. -/
private theorem full_split (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (s : Room E) :
    ∃ (read : (ℕ → I) → I) (child : I → Room E),
      Continuous read ∧ (∀ i, (child i).val ⊆ s.val) ∧
        ∀ i, ∀ x ∈ (child i).val, read x = i := by
  classical
  letI : Nonempty I := Cardinal.mk_ne_zero_iff.mp (by
    rw [hI]
    exact (Cardinal.aleph_pos _).ne')
  obtain ⟨e⟩ := (Cardinal.le_def I (Sigma Blocks)).mp (hI.le.trans blocks_size)
  have hn : Cardinal.mk ℕ ≤ Cardinal.aleph ((0 : ℕ) : Ordinal.{0}) := by
    simpa only [Nat.cast_zero, Cardinal.aleph_zero] using Cardinal.mk_nat.le
  obtain ⟨r, t, hr, ht, hrt⟩ := level_split hI s 0 hn
  have hsp (n : ℕ) :
      ∃ (q : (ℕ → I) → Blocks n) (u : Blocks n → Room E),
        (∀ U : Set (Blocks n), IsOpen (q ⁻¹' U)) ∧ (∀ b, (u b).val ⊆ (t n).val) ∧
          ∀ b, ∀ x ∈ (u b).val, q x = b := by
    have hm : Cardinal.mk (Blocks n) = Cardinal.aleph (n : Ordinal.{0}) :=
      Cardinal.mk_out _
    letI : Nonempty (Blocks n) := Cardinal.mk_ne_zero_iff.mp (by
      rw [hm]
      exact (Cardinal.aleph_pos _).ne')
    exact level_split hI (t n) n hm.le
  choose q u hq using hsp
  let read (x : ℕ → I) : I := Function.invFun e ⟨r x, q (r x) x⟩
  let child (i : I) := u (e i).1 (e i).2
  have hsub (i : I) : (child i).val ⊆ (t (e i).1).val :=
    (hq (e i).1).2.1 (e i).2
  refine ⟨read, child, ?_, fun i => (hsub i).trans (ht _), ?_⟩
  · apply continuous_def.mpr
    intro V _
    let W (n : ℕ) : Set (Blocks n) := {b | Function.invFun e ⟨n,b⟩ ∈ V}
    have heq : read ⁻¹' V = ⋃ n : ℕ, (r ⁻¹' {n}) ∩ (q n ⁻¹' W n) := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iUnion.mpr ⟨r x, rfl, hx⟩
      · intro hx
        obtain ⟨n, hn', hb⟩ := Set.mem_iUnion.mp hx
        have h : r x = n := hn'
        subst n
        exact hb
    rw [heq]
    exact isOpen_iUnion fun n => (hr {n}).inter ((hq n).1 (W n))
  · intro i x hx
    have hrx := hrt (e i).1 x (hsub i hx)
    have hqx := (hq (e i).1).2.2 (e i).2 x hx
    have hpair : (⟨r x, q (r x) x⟩ : Sigma Blocks) = e i := by
      rw [hrx, hqx]
    exact (congrArg (Function.invFun e) hpair).trans (Function.leftInverse_invFun e.injective i)

/-- Build a copy closed in the ambient product by working in a closed
graph over E. Its auxiliary coordinate is fixed alongside the input. -/
theorem closedCopy_of_not_small
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    (hE : BorelSet E) (hn : ¬ SmallPartition E) : ClosedCopy E := by
  classical
  obtain ⟨w, hw, hb⟩ := borel_graph hE
  let F : Set ((ℕ → I) × (ℕ → ℕ)) := {z | z.1 ∈ E ∧ z.2 = w z.1}
  have he : Prod.fst '' F = E := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.1
    · exact fun hx => ⟨(x, w x), ⟨hx, rfl⟩, rfl⟩
  let s0 : Room E := ⟨E, hE, Set.Subset.rfl, hn⟩
  let R (s : Room E) : Set ((ℕ → I) × (ℕ → ℕ)) :=
    {z | z.1 ∈ s.val ∧ z.2 = w z.1}
  have hex (s : Room E) : ∃ x, x ∈ s.val := room_nonempty hI s
  choose x hx using hex
  let pt (s : Room E) := (x s, w (x s))
  have hp (s : Room E) : pt s ∈ R s := ⟨hx s, rfl⟩
  have hsub (s : Room E) : R s ⊆ F := fun _ hz => ⟨s.property.2.1 hz.1, hz.2⟩
  choose read child hchild using fun s : Room E => full_split hI s
  choose step hstep using fun (k : ℕ) (s : Room E) (i : I) =>
    fix_coordinate hI w hb (child s i) k
  have hc (s : Room E) : Continuous (read s) := (hchild s).1
  have hnest (k : ℕ) (s : Room E) (i : I) : R (step k s i) ⊆ R s := by
    intro z hz
    exact ⟨(hchild s).2.1 i ((hstep k s i).1 hz.1), hz.2⟩
  have hread (k : ℕ) (s : Room E) (i : I) (z : (ℕ → I) × (ℕ → ℕ))
      (hz : z ∈ R (step k s i)) : read s z.1 = i :=
    (hchild s).2.2 i z.1 ((hstep k s i).1 hz.1)
  have hfix (k : ℕ) (s : Room E) (i : I) (z : (ℕ → I) × (ℕ → ℕ))
      (hz : z ∈ R (step k s i)) :
      z.1 k = (pt (step k s i)).1 k ∧ z.2 k = (pt (step k s i)).2 k := by
    have hzw : z.2 = w z.1 := hz.2
    rw [hzw]
    exact (hstep k s i).2 z.1 hz.1 (x (step k s i)) (hx (step k s i))
  have hcopy : ClosedCopy (Prod.fst '' F) :=
    fusion_copy_of_coordinate (F := F) hw s0 R pt hp hsub step read hc hnest hread hfix
  rw [he] at hcopy
  exact hcopy

end

end
end FRONTIER10C.BorelPartition
