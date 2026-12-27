import FRONTIER10C.BorelCH.Spine.Statements

/-! Closed projections for Borel sets. The alphabet need not be countable.
    Witnesses are sequences of natural numbers and need not be unique. -/

namespace FRONTIER10C.BorelCH

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace ProjectionCode

variable {X : Type} [TopologicalSpace X]

private def HasCode (A : Set X) : Prop :=
  ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ ∀ x, x ∈ A ↔ ∃ w, (x, w) ∈ F

private theorem closed_code {A : Set X} (h : IsClosed A) : HasCode A := by
  refine ⟨Prod.fst ⁻¹' A, h.preimage continuous_fst, ?_⟩
  intro x
  exact ⟨fun hx => ⟨fun _ => 0, hx⟩, fun ⟨_, hx⟩ => hx⟩

/-- Interleave the countably many witnesses using the natural pairing function. -/
private theorem inter_code (A : ℕ → Set X) (h : ∀ i, HasCode (A i)) :
    HasCode (⋂ i, A i) := by
  classical
  unfold HasCode at h
  choose F hF hm using h
  let row : ℕ → X × (ℕ → ℕ) → X × (ℕ → ℕ) :=
    fun i p => (p.1, fun j => p.2 (Nat.pair i j))
  have hr (i : ℕ) : Continuous (row i) :=
    continuous_fst.prodMk (continuous_pi fun j =>
      (continuous_apply (A := fun _ : ℕ => ℕ) (Nat.pair i j)).comp continuous_snd)
  refine ⟨⋂ i, (row i) ⁻¹' F i, isClosed_iInter fun i => (hF i).preimage (hr i), ?_⟩
  intro x
  constructor
  · intro hx
    choose w hw using fun i => (hm i x).mp (Set.mem_iInter.mp hx i)
    let v : ℕ → ℕ := fun k => w (Nat.unpair k).1 (Nat.unpair k).2
    refine ⟨v, Set.mem_iInter.mpr ?_⟩
    intro i
    change (x, fun j => v (Nat.pair i j)) ∈ F i
    simpa only [v, Nat.unpair_pair] using hw i
  · rintro ⟨v, hv⟩
    refine Set.mem_iInter.mpr fun i => (hm i x).mpr ?_
    exact ⟨fun j => v (Nat.pair i j), Set.mem_iInter.mp hv i⟩

/-- The first digit selects a summand. All subsequent digits witness membership. -/
private theorem union_code (A : ℕ → Set X) (h : ∀ i, HasCode (A i)) :
    HasCode (⋃ i, A i) := by
  classical
  unfold HasCode at h
  choose F hF hm using h
  let tag : X × (ℕ → ℕ) → ℕ := fun p => p.2 0
  let rest : X × (ℕ → ℕ) → X × (ℕ → ℕ) :=
    fun p => (p.1, fun j => p.2 (j + 1))
  have ht : Continuous tag :=
    (continuous_apply (A := fun _ : ℕ => ℕ) 0).comp continuous_snd
  have hr : Continuous rest :=
    continuous_fst.prodMk (continuous_pi fun j =>
      (continuous_apply (A := fun _ : ℕ => ℕ) (j + 1)).comp continuous_snd)
  let D (i : ℕ) := {p : X × (ℕ → ℕ) | tag p ≠ i} ∪ rest ⁻¹' F i
  have hd (i : ℕ) : IsClosed (D i) := by
    have ho : IsOpen ({i} : Set ℕ) := isOpen_discrete _
    exact (ho.isClosed_compl.preimage ht).union ((hF i).preimage hr)
  refine ⟨⋂ i, D i, isClosed_iInter hd, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨w, hw⟩ := (hm i x).mp hi
    let v : ℕ → ℕ := fun k => Nat.casesOn (motive := fun _ => ℕ) k i w
    refine ⟨v, Set.mem_iInter.mpr ?_⟩
    intro j
    change i ≠ j ∨ (x, w) ∈ F j
    by_cases hij : i = j
    · subst j
      exact Or.inr hw
    · exact Or.inl hij
  · rintro ⟨v, hv⟩
    have hdigit := Set.mem_iInter.mp hv (v 0)
    change v 0 ≠ v 0 ∨ (x, fun j => v (j + 1)) ∈ F (v 0) at hdigit
    exact Set.mem_iUnion.mpr ⟨v 0, (hm (v 0) x).mpr
      ⟨fun j => v (j + 1), hdigit.resolve_left (fun hne => hne rfl)⟩⟩

/-- Simultaneous induction gives a code for the set and one for its complement. -/
private theorem paired [PerfectlyNormalSpace X] {A : Set X}
    (hA : @MeasurableSet X (borel X) A) : HasCode A ∧ HasCode Aᶜ := by
  refine MeasurableSpace.generateFrom_induction {U : Set X | IsOpen U}
    (fun U _ => HasCode U ∧ HasCode Uᶜ) ?_ ?_ ?_ ?_ A hA
  · intro U hU _
    change IsOpen U at hU
    refine ⟨?_, closed_code hU.isClosed_compl⟩
    obtain ⟨V, hV, he⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
    have eq : U = ⋃ n, (V n)ᶜ := by
      calc
        U = (Uᶜ)ᶜ := (compl_compl U).symm
        _ = _ := by rw [he, Set.compl_iInter]
    rw [eq]
    exact union_code (fun n => (V n)ᶜ) fun n => closed_code (hV n).isClosed_compl
  · exact ⟨closed_code isClosed_empty, closed_code isOpen_empty.isClosed_compl⟩
  · intro U _ ih
    exact ⟨ih.2, by simpa only [compl_compl] using ih.1⟩
  · intro U _ ih
    refine ⟨union_code U (fun i => (ih i).1), ?_⟩
    rw [Set.compl_iUnion]
    exact inter_code (fun i => (U i)ᶜ) fun i => (ih i).2

end ProjectionCode

/-- A pointwise closed-set representation. No separability assumption on I. -/
theorem borel_witness {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    {E : Set (W I)} (hE : @MeasurableSet (W I) (borel (W I)) E) :
    ∃ F : Set (W I × (ℕ → ℕ)), IsClosed F ∧ ∀ x, x ∈ E ↔ ∃ w, (x, w) ∈ F := by
  letI : PerfectlyNormalSpace (W I) := by
    letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
    infer_instance
  exact (ProjectionCode.paired hE).1

end FRONTIER10C.BorelCH
