import FRONTIER10C.BorelPartition.Spine.Partitions

/-! Borel partitions for alphabets smaller than the first singular aleph. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Mutual cofinality of two sequences in any linear order is Borel in
the first sequence. Each comparison reads just one discrete coordinate. -/
private theorem bp_cofinal_borel {I B : Type} [TopologicalSpace I]
    [DiscreteTopology I] [LinearOrder B] (f : I → B) (y : ℕ → I) :
    BorelSet {x : ℕ → I |
      (∀ n, ∃ m, f (x n) ≤ f (y m)) ∧ (∀ n, ∃ m, f (y n) ≤ f (x m))} := by
  letI : MeasurableSpace (ℕ → I) := borel (ℕ → I)
  letI : BorelSpace (ℕ → I) := ⟨rfl⟩
  have hall (R : ℕ → ℕ → (ℕ → I) → Prop)
      (hR : ∀ n m, IsOpen {x | R n m x}) :
      MeasurableSet {x | ∀ n, ∃ m, R n m x} := by
    have H : {x | ∀ n, ∃ m, R n m x} = ⋂ n, ⋃ m, {x | R n m x} := by
      ext x
      simp
    rw [H]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => (hR n m).measurableSet
  have h₁ := hall (fun n m x => f (x n) ≤ f (y m)) (fun n m =>
    (isOpen_discrete {a : I | f a ≤ f (y m)}).preimage
      (continuous_apply (A := fun _ : ℕ => I) n))
  have h₂ := hall (fun n m x => f (y n) ≤ f (x m)) (fun n m =>
    (isOpen_discrete {a : I | f (y n) ≤ f a}).preimage
      (continuous_apply (A := fun _ : ℕ => I) m))
  exact h₁.inter h₂

/-- Cut a sequence at the first point outside the downward closure of
its range. The successor cardinal bound guarantees a cut exists. -/
private theorem bp_borel_cut {I B : Type} [TopologicalSpace I]
    [DiscreteTopology I] [LinearOrder B] [WellFoundedLT B]
    (n : ℕ) (hB : Cardinal.aleph (n : Ordinal.{0}) < Cardinal.mk B)
    (hseg : ∀ b : B, Cardinal.mk ↥(Set.Iic b) ≤ Cardinal.aleph (n : Ordinal.{0}))
    (f : I → B) :
    ∃ cut : (ℕ → I) → B, (∀ (x : ℕ → I) (k : ℕ), f (x k) ≤ cut x) ∧
      ∀ b : B, BorelSet {x | cut x = b} := by
  classical
  let L (x : ℕ → I) : Set B := ⋃ k : ℕ, Set.Iic (f (x k))
  have least (x : ℕ → I) :
      ∃ b : B, b ∉ L x ∧ ∀ z, z < b → z ∈ L x := by
    have hsmall : Cardinal.mk ↥(L x) < Cardinal.mk B := by
      calc
        _ ≤ Cardinal.sum (fun k : ℕ => Cardinal.mk ↥(Set.Iic (f (x k)))) :=
          Cardinal.mk_iUnion_le_sum_mk (f := fun k : ℕ => Set.Iic (f (x k)))
        _ ≤ Cardinal.sum (fun _ : ℕ => Cardinal.aleph (n : Ordinal.{0})) :=
          Cardinal.sum_le_sum _ _ (fun k => hseg (f (x k)))
        _ = Cardinal.mk ℕ * Cardinal.aleph (n : Ordinal.{0}) := Cardinal.sum_const' _ _
        _ = Cardinal.aleph (n : Ordinal.{0}) := by
          rw [Cardinal.mk_nat, Cardinal.aleph0_mul_aleph]
        _ < Cardinal.mk B := hB
    have hne : (L x)ᶜ.Nonempty := by
      by_contra hempty
      have hu : L x = Set.univ := Set.eq_univ_of_forall (fun z => by
        by_contra hz
        exact hempty ⟨z, hz⟩)
      rw [hu, Cardinal.mk_univ] at hsmall
      exact lt_irrefl _ hsmall
    obtain ⟨b, hb, hmin⟩ := wellFounded_lt.has_min (L x)ᶜ hne
    refine ⟨b, hb, ?_⟩
    intro z hz
    by_contra hno
    exact hmin z hno hz
  choose cut hout hlo using least
  have hlt (x : ℕ → I) (k : ℕ) : f (x k) < cut x := by
    apply lt_of_not_ge
    intro h
    exact hout x (Set.mem_iUnion.mpr ⟨k, Set.mem_Iic.mpr h⟩)
  have hle (x y : ℕ → I) :
      cut x ≤ cut y ↔ ∀ k, ∃ m, f (x k) ≤ f (y m) := by
    constructor
    · intro h k
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hlo y (f (x k)) ((hlt x k).trans_le h))
      exact ⟨m, Set.mem_Iic.mp hm⟩
    · intro h
      apply le_of_not_gt
      intro hlt'
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hlo x (cut y) hlt')
      obtain ⟨m, hm⟩ := h k
      exact hout y (Set.mem_iUnion.mpr ⟨m, Set.mem_Iic.mpr ((Set.mem_Iic.mp hk).trans hm)⟩)
  refine ⟨cut, fun x k => (hlt x k).le, ?_⟩
  intro b
  by_cases hy : ∃ y, cut y = b
  · obtain ⟨y, rfl⟩ := hy
    have heq : {x | cut x = cut y} = {x : ℕ → I |
        (∀ k, ∃ m, f (x k) ≤ f (y m)) ∧ (∀ k, ∃ m, f (y k) ≤ f (x m))} := by
      ext x
      exact (le_antisymm_iff.trans ((hle x y).and (hle y x)))
    rw [heq]
    exact bp_cofinal_borel f y
  · have heq : {x | cut x = b} = (∅ : Set (ℕ → I)) := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hy ⟨x, hx⟩
    rw [heq]
    letI : MeasurableSpace (ℕ → I) := borel (ℕ → I)
    exact MeasurableSet.empty

/-- At each finite aleph, cut the alphabet into initial segments whose
cardinalities are bounded by the previous aleph. -/
private theorem bp_small_level {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0) (n : ℕ) :
    ∀ (E : Set (ℕ → I)) (A : Set I), BorelSet E →
      Cardinal.mk ↥A ≤ Cardinal.aleph (n : Ordinal.{0}) →
      (∀ x ∈ E, ∀ k : ℕ, x k ∈ A) → SmallPartition E := by
  classical
  induction n with
  | zero =>
    intro E A hE hA hEA
    rw [Nat.cast_zero, Cardinal.aleph_zero] at hA
    exact small_single hI hE ⟨A, Cardinal.le_aleph0_iff_set_countable.mp hA, hEA⟩
  | succ n ih =>
    intro E A hE hA hEA
    let B : Type := (Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{0})).out
    have hB : Cardinal.mk B = Cardinal.aleph ((n + 1 : ℕ) : Ordinal.{0}) :=
      Cardinal.mk_out _
    have hbig : Cardinal.aleph (n : Ordinal.{0}) < Cardinal.mk B := by
      rw [hB, Cardinal.aleph_lt_aleph]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self n)
    have hleI : Cardinal.mk B ≤ Cardinal.mk I := by
      rw [hB, hI, Cardinal.aleph_le_aleph]
      exact (Ordinal.natCast_lt_omega0 _).le
    obtain ⟨ordB, wfB, hord⟩ := Cardinal.exists_ord_eq_type_lt B
    have hseg (b : B) : Cardinal.mk ↥(Set.Iic b) ≤ Cardinal.aleph (n : Ordinal.{0}) := by
      have hh := Cardinal.mk_Iic_lt b hord ((Cardinal.aleph0_le_aleph _).trans hbig.le)
      rw [hB, Nat.cast_succ, ← Cardinal.succ_aleph] at hh
      exact Order.lt_succ_iff.mp hh
    obtain ⟨e⟩ := (Cardinal.le_def ↥A B).mp (hA.trans hB.symm.le)
    letI : Nonempty B := Cardinal.mk_ne_zero_iff.mp ((Cardinal.aleph_pos _).trans hbig).ne'
    let f : I → B := fun a => if ha : a ∈ A then e ⟨a, ha⟩ else Classical.arbitrary B
    have hf (a : I) (ha : a ∈ A) : f a = e ⟨a, ha⟩ := by
      simp only [f, dif_pos ha]
    obtain ⟨cut, hcut, hfiber⟩ := bp_borel_cut n hbig hseg f
    let P (b : B) : Set (ℕ → I) := E ∩ {x | cut x = b}
    have hp (b : B) : SmallPartition (P b) := by
      let S : Set I := {a | a ∈ A ∧ f a ≤ b}
      have hs : Cardinal.mk ↥S ≤ Cardinal.mk ↥(Set.Iic b) := by
        apply Cardinal.mk_le_of_injective (f := fun a : ↥S =>
          (⟨f a.val, Set.mem_Iic.mpr a.property.2⟩ : ↥(Set.Iic b)))
        intro a c h
        have h' : f a.val = f c.val := congrArg Subtype.val h
        rw [hf a.val a.property.1, hf c.val c.property.1] at h'
        have hval := congrArg (fun z : ↥A => z.val) (e.injective h')
        exact Subtype.ext hval
      have hpb : BorelSet (P b) := by
        letI : MeasurableSpace (ℕ → I) := borel (ℕ → I)
        have h₁ : MeasurableSet E := hE
        have h₂ : MeasurableSet {x | cut x = b} := hfiber b
        exact h₁.inter h₂
      refine ih (P b) S hpb (hs.trans (hseg b)) ?_
      intro x hx k
      have hb : cut x = b := hx.2
      exact ⟨hEA x hx.1 k, (hcut x k).trans hb.le⟩
    have hd (b c : B) (hbc : b ≠ c) : Disjoint (P b) (P c) := by
      apply Set.disjoint_left.mpr
      intro x hxb hxc
      have hb : cut x = b := hxb.2
      exact hbc (hb.symm.trans hxc.2)
    have hu : (⋃ b : B, P b) = E := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
        exact hb.1
      · intro hx
        exact Set.mem_iUnion.mpr ⟨cut x, hx, rfl⟩
    rw [← hu]
    exact small_glue hI hleI P hp hd

/-- A Borel set supported by fewer than ℵ_ω symbols has a disjoint
Borel partition into at most ℵ_ω countable-alphabet pieces. -/
theorem small_bounded {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Cardinal.aleph Ordinal.omega0)
    {E : Set (ℕ → I)} (hE : BorelSet E) (A : Set I)
    (hA : Cardinal.mk ↥A < Cardinal.mk I)
    (hEA : ∀ x ∈ E, ∀ n : ℕ, x n ∈ A) : SmallPartition E := by
  by_cases hs : Cardinal.mk ↥A ≤ Cardinal.aleph0
  · exact small_single hI hE ⟨A, Cardinal.le_aleph0_iff_set_countable.mp hs, hEA⟩
  obtain ⟨o, ho⟩ := Cardinal.mem_range_aleph_iff.mpr (not_le.mp hs).le
  rw [hI, ← ho, Cardinal.aleph_lt_aleph] at hA
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hA
  exact bp_small_level hI n E A hE ho.symm.le hEA

end
end FRONTIER10C.BorelPartition
