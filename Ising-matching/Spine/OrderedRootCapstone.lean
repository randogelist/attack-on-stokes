import «main»
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace IsingMatching

abbrev FiniteObservable := ℕ → ℝ → ℕ → ℝ → ℝ

noncomputable def orderedLevel (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)

noncomputable def orderedRoot (W : FiniteObservable)
    (d : ℕ) (q : ℝ) (n j : ℕ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧ orderedLevel j ≤ W d q n p}

noncomputable def volumeRoot (W : FiniteObservable)
    (d : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  ⨆ n : ℕ, orderedRoot W d q n j

noncomputable def OrderedSolution (W : FiniteObservable)
    (d : ℕ) (q : ℝ) : ℝ :=
  ⨅ j : ℕ, volumeRoot W d q j

structure OrderedBackend (theta : PercolationProbability)
    (W : FiniteObservable) : Prop where
  root_mem : ∀ d q, Admissible d q → ∀ n j,
    orderedRoot W d q n j ∈ Set.Icc 0 1
  root_crossing : ∀ d q, Admissible d q → ∀ n j p,
    p ∈ Set.Icc 0 1 →
    (orderedRoot W d q n j ≤ p ↔ orderedLevel j ≤ W d q n p)
  infinite_identification : ∀ d q, Admissible d q → ∀ p,
    p ∈ Set.Icc 0 1 → theta d q p = ⨅ n : ℕ, W d q n p
  finite_nonneg : ∀ d q, Admissible d q → ∀ n p,
    p ∈ Set.Icc 0 1 → 0 ≤ W d q n p

theorem volumeRoot_crossing {theta W} (B : OrderedBackend theta W)
    (d : ℕ) (q : ℝ) (h : Admissible d q) (j : ℕ) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) :
    volumeRoot W d q j ≤ p ↔ orderedLevel j ≤ theta d q p := by
  have hb : BddAbove (Set.range (fun n => orderedRoot W d q n j)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (B.root_mem d q h n j).2
  have hw : BddBelow (Set.range (fun n => W d q n p)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact B.finite_nonneg d q h n p hp
  rw [B.infinite_identification d q h p hp]
  constructor
  · intro H
    apply le_ciInf
    intro n
    exact (B.root_crossing d q h n j p hp).mp
      (le_trans (le_ciSup hb n) H)
  · intro H
    unfold volumeRoot
    apply ciSup_le
    intro n
    exact (B.root_crossing d q h n j p hp).mpr
      (le_trans H (ciInf_le hw n))

theorem volumeRoot_mem {theta W} (B : OrderedBackend theta W)
    (d : ℕ) (q : ℝ) (h : Admissible d q) (j : ℕ) :
    volumeRoot W d q j ∈ Set.Icc 0 1 := by
  have hb : BddAbove (Set.range (fun n => orderedRoot W d q n j)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (B.root_mem d q h n j).2
  constructor
  · exact le_trans (B.root_mem d q h 0 j).1 (le_ciSup hb 0)
  · exact ciSup_le (fun n => (B.root_mem d q h n j).2)

theorem orderedLevel_below_positive (x : ℝ) (hx : 0 < x) :
    ∃ j : ℕ, orderedLevel j ≤ x := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / x)
  have hd : 0 < (j : ℝ) + 2 := by positivity
  have hh : 1 / x < (j : ℝ) + 2 := by linarith
  have hm := (div_lt_iff₀ hx).mp hh
  refine ⟨j, ?_⟩
  unfold orderedLevel
  apply (div_le_iff₀ hd).mpr
  linarith

theorem ORDERED_ROOT_IDENTIFICATION {theta W} (B : OrderedBackend theta W)
    (d : ℕ) (q : ℝ) (h : Admissible d q) :
    OrderedSolution W d q = p_c theta d q := by
  have hR : ∀ j, volumeRoot W d q j ∈ Set.Icc 0 1 :=
    volumeRoot_mem B d q h
  have hRb : BddBelow (Set.range (volumeRoot W d q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (hR j).1
  have hpositive : ∀ j, 0 < theta d q (volumeRoot W d q j) := by
    intro j
    have hc := (volumeRoot_crossing B d q h j _ (hR j)).mp le_rfl
    exact lt_of_lt_of_le (by unfold orderedLevel; positivity) hc
  have hne : {p : ℝ | p ∈ Set.Icc 0 1 ∧ 0 < theta d q p}.Nonempty :=
    ⟨volumeRoot W d q 0, hR 0, hpositive 0⟩
  have hpb : BddBelow {p : ℝ | p ∈ Set.Icc 0 1 ∧ 0 < theta d q p} :=
    ⟨0, fun _ hp => hp.1.1⟩
  apply le_antisymm
  · unfold p_c pcInf
    apply le_csInf hne
    intro p hp
    obtain ⟨j, hj⟩ := orderedLevel_below_positive (theta d q p) hp.2
    exact le_trans (ciInf_le hRb j)
      ((volumeRoot_crossing B d q h j p hp.1).mpr hj)
  · unfold OrderedSolution
    apply le_ciInf
    intro j
    unfold p_c pcInf
    exact csInf_le hpb ⟨hR j, hpositive j⟩

theorem PC_ORDERED_GENERALIZED_SOLUTION {theta W} (B : OrderedBackend theta W) :
    PC_CRITICAL_THRESHOLD theta (OrderedSolution W) := by
  intro d q h
  exact ORDERED_ROOT_IDENTIFICATION B d q h

theorem PC_ORDERED_SOLUTION_FULFILLS_SLICES {theta W} (B : OrderedBackend theta W) :
    EndpointSliceMatches theta (OrderedSolution W) :=
  ENDPOINT_SLICE_MATCHES theta (OrderedSolution W) (PC_ORDERED_GENERALIZED_SOLUTION B)

theorem PC_ORDERED_EXTERNAL_SOLUTION {theta W} (B : OrderedBackend theta W)
    (bondTheta magnetization : ℝ → ℝ)
    (hb : p_c theta 3 1 = externalBond bondTheta)
    (hi : isingCoupling (p_c theta 3 2) = externalIsing magnetization) :
    ExternalSliceMatches (OrderedSolution W) bondTheta magnetization :=
  EXTERNAL_ENDPOINT_SLICE_MATCHES theta (OrderedSolution W) bondTheta magnetization
    (PC_ORDERED_GENERALIZED_SOLUTION B) hb hi

end IsingMatching
