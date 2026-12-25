import NOWHERE_DENSE_SPECTRAL_SET.SwitchLoss

/-! Compact finite-prefix reduction of B01. Fixed rational budgets,
bounded stage types and explicit deadlines make each prefix a finite
arithmetic feasibility question. Arbitrarily deep feasible prefixes
with ONE common schedule suffice; this does not prove their existence. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology

/-- Countable compact donor specialized to finite discrete stage types.
Each local condition depends only on finitely many initial coordinates. -/
theorem NDS_finite_prefix_compact {E : ℕ → Type*} [∀ i, Fintype (E i)]
    (P : ℕ → (∀ i, E i) → Prop)
    (hlocal : ∀ n x y, (∀ i ≤ n, x i = y i) → (P n x ↔ P n y))
    (h : ∀ N, ∃ x, ∀ n ≤ N, P n x) :
    ∃ x, ∀ n, P n x := by
  classical
  choose w hw using h
  letI : ∀ i, TopologicalSpace (E i) := fun _ => ⊥
  letI : ∀ i, DiscreteTopology (E i) := fun _ => ⟨rfl⟩
  obtain ⟨u,φ,hφ,_,hconv⟩ :=
    NDS_GL_countable_compact_family_subsequence (fun i n => w n i)
      (fun _ => Set.univ) (fun _ => (Set.toFinite _).isCompact)
      (fun _ _ => mem_univ _)
  refine ⟨u,?_⟩
  intro n
  have he (i : ℕ) : ∀ᶠ m in atTop, w (φ m) i = u i := by
    have ho : IsOpen ({u i} : Set (E i)) := isOpen_discrete _
    have hn : ({u i} : Set (E i)) ∈ 𝓝 (u i) := ho.mem_nhds (by simp)
    have ht : ∀ᶠ m in atTop, w (φ m) i ∈ ({u i} : Set (E i)) := hconv i hn
    exact ht.mono (by intro m hm; exact Set.mem_singleton_iff.mp hm)
  have hall : ∀ᶠ m in atTop, ∀ i : Fin (n+1), w (φ m) i.val = u i.val :=
    eventually_all.2 (fun i => he i.val)
  obtain ⟨m,hm,hmn⟩ := (hall.and (eventually_ge_atTop n)).exists
  have hmatch : ∀ i ≤ n, w (φ m) i = u i := fun i hi =>
    hm ⟨i,Nat.lt_succ_of_le hi⟩
  exact (hlocal n (w (φ m)) u hmatch).mp (hw (φ m) n (hmn.trans (hφ.id_le m)))

/-- All indices, deadlines and budgets are fixed before arbitrary-depth
feasibility is asked. The loss budget itself is rational. -/
structure PrefixGridSchedule where
  q : ℕ → ℕ
  r : ℕ → ℕ
  holeMod : ℕ → ℕ
  deadline : ℕ → ℕ
  qPos : ∀ n, 0 < q n
  rPos : ∀ n, 0 < r n
  holePos : ∀ n, 0 < holeMod n
  cofinal : ∀ N m : ℕ, ∃ n, N ≤ n ∧ m < q n
  budget : ℕ → ℚ
  budgetNonneg : ∀ n, 0 ≤ budget n
  budgetFinite : ∑' n, ENNReal.ofReal (budget n : ℝ) ≠ ⊤
  floor : ℚ
  floorPos : 0 < floor

/-- Finite data at each depth: carrier, frequencies, common core and one
hole for each possible carrier digit. -/
abbrev PrefixGridData (d : ℕ) (S : PrefixGridSchedule) (n : ℕ) :=
  Finset (SwitchDigit d (S.q n)) × Finset (SwitchDigit d (S.q n)) ×
    Finset (SwitchDigit d (S.r n)) ×
    (SwitchDigit d (S.q n) → SwitchDigit d (S.holeMod n))

def prefixDecode {d k : ℕ} (a : SwitchDigit d k) : GridIndex d :=
  fun i => (a i).val

def prefixSites {d k : ℕ} (A : Finset (SwitchDigit d k)) : Finset (GridIndex d) :=
  A.image prefixDecode

def prefixA {d : ℕ} {S : PrefixGridSchedule} {n : ℕ}
    (x : PrefixGridData d S n) := prefixSites x.1

def prefixL {d : ℕ} {S : PrefixGridSchedule} {n : ℕ}
    (x : PrefixGridData d S n) := prefixSites x.2.1

def prefixC {d : ℕ} {S : PrefixGridSchedule} {n : ℕ}
    (x : PrefixGridData d S n) := prefixSites x.2.2.1

def prefixHole {d : ℕ} {S : PrefixGridSchedule} {n : ℕ}
    (x : PrefixGridData d S n) (a : SwitchDigit d (S.q n)) :=
  prefixDecode (x.2.2.2 a)

def prefixMass {d : ℕ} (q : ℕ) (A : Finset (GridIndex d)) : ℚ :=
  (A.card : ℚ)*((q : ℚ)⁻¹)^d

theorem NDS_prefixMass_nonneg {d : ℕ} (q : ℕ) (A : Finset (GridIndex d)) :
    0 ≤ prefixMass q A := by unfold prefixMass; positivity

theorem NDS_prefixMass_cast {d : ℕ} (q : ℕ) (A : Finset (GridIndex d)) :
    gridMass q A = ENNReal.ofReal (prefixMass q A : ℝ) := by
  rw [NDS_gridMass_ofReal]
  unfold prefixMass
  push_cast <;> rfl

def PrefixStageGood {d : ℕ} (S : PrefixGridSchedule) (n : ℕ)
    (x : PrefixGridData d S n) : Prop :=
  gridCyclotomicPair (S.q n) (prefixA x) (prefixL x) ∧
  S.floor ≤ prefixMass (S.q n) (prefixA x) ∧
  ∀ a ∈ x.1, gridRefines (S.q n) (S.holeMod n) (prefixDecode a) (prefixHole x a)

def PrefixEdgeGood {d : ℕ} (S : PrefixGridSchedule) (n : ℕ)
    (x : PrefixGridData d S n) (y : PrefixGridData d S (n+1)) : Prop :=
  (∀ c ∈ prefixC x, ∃ a ∈ prefixA x, gridRefines (S.q n) (S.r n) a c) ∧
  (∀ c ∈ prefixC x, ∃ a ∈ prefixA y, gridRefines (S.q (n+1)) (S.r n) a c) ∧
  prefixMass (S.q n) (prefixA x) ≤ prefixMass (S.r n) (prefixC x)+S.budget n ∧
  prefixMass (S.q (n+1)) (prefixA y) ≤ prefixMass (S.r n) (prefixC x)+S.budget n

def PrefixHoleGood {d : ℕ} (S : PrefixGridSchedule) (i j : ℕ)
    (x : PrefixGridData d S i) (y : PrefixGridData d S j) : Prop :=
  S.deadline i ≤ j →
    ∀ a ∈ x.1, ∀ c ∈ prefixA y, gridApart (S.q j) (S.holeMod i) c (prefixHole x a)

def PrefixGridFeasible {d : ℕ} (S : PrefixGridSchedule) (N : ℕ)
    (x : ∀ n, PrefixGridData d S n) : Prop :=
  (∀ i ≤ N, PrefixStageGood S i (x i)) ∧
  (∀ i < N, PrefixEdgeGood S i (x i) (x (i+1))) ∧
  ∀ i ≤ N, ∀ j ≤ N, PrefixHoleGood S i j (x i) (x j)

/-- This condition is genuinely finite-coordinate: padding outside N
has no impact on the tests through depth N. -/
theorem NDS_prefixGrid_local {d : ℕ} (S : PrefixGridSchedule) (N : ℕ)
    (x y : ∀ n, PrefixGridData d S n) (he : ∀ i ≤ N, x i = y i) :
    PrefixGridFeasible S N x ↔ PrefixGridFeasible S N y := by
  have aux (a b : ∀ n, PrefixGridData d S n)
      (hab : ∀ i ≤ N, a i = b i) (h : PrefixGridFeasible S N a) :
      PrefixGridFeasible S N b := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [← hab i hi]
      exact h.1 i hi
    · intro i hi
      rw [← hab i hi.le,← hab (i+1) (Nat.succ_le_of_lt hi)]
      exact h.2.1 i hi
    · intro i hi j hj
      rw [← hab i hi,← hab j hj]
      exact h.2.2 i hi j hj
  exact ⟨aux x y he,aux y x (fun i hi => (he i hi).symm)⟩

/-- Extend genuinely finite array data by empty carriers outside the prefix.
The padding is not required to satisfy any spectral condition. -/
def prefixBlank (d : ℕ) (S : PrefixGridSchedule) (n : ℕ) :
    PrefixGridData d S n :=
  (∅,∅,∅,fun _ _ => ⟨0,S.holePos n⟩)

def prefixExtend {d : ℕ} (S : PrefixGridSchedule) (N : ℕ)
    (u : ∀ i : Fin (N+1), PrefixGridData d S i.val)
    (n : ℕ) : PrefixGridData d S n :=
  if hn : n ≤ N then u ⟨n,Nat.lt_succ_of_le hn⟩ else prefixBlank d S n

/-- Only one fixed schedule is needed, with arbitrary finite feasibility.
Each existential quantifier is over an actual finite dependent product. -/
def B01_finite_prefix : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∃ S : PrefixGridSchedule,
    ∀ N, ∃ u : ∀ i : Fin (N+1), PrefixGridData d S i.val,
      PrefixGridFeasible S N (prefixExtend S N u)

/-- Native finite-to-infinite bridge for the exact B01 receiver. -/
theorem NDS_B01_of_finite_prefix (h : B01_finite_prefix) :
    B01_nonmonotone_arithmetic := by
  obtain ⟨d,hd,S,hfinite⟩ := h
  have hprefix : ∃ x : ∀ n, PrefixGridData d S n,
      ∀ N, PrefixGridFeasible S N x := by
    apply NDS_finite_prefix_compact (PrefixGridFeasible S) (NDS_prefixGrid_local S)
    intro N
    obtain ⟨u,hu⟩ := hfinite N
    let x := prefixExtend S N u
    have hx : PrefixGridFeasible S N x := hu
    refine ⟨x,?_⟩
    intro n hn
    exact ⟨fun i hi => hx.1 i (hi.trans hn),
      fun i hi => hx.2.1 i (hi.trans_le hn),
      fun i hi j hj => hx.2.2 i (hi.trans hn) j (hj.trans hn)⟩
  obtain ⟨x,hx⟩ := hprefix
  have hs (n : ℕ) := (hx n).1 n le_rfl
  have he (n : ℕ) := (hx (n+1)).2.1 n (Nat.lt_succ_self n)
  refine ⟨d,hd,⟨{
    q := S.q
    A := fun n => prefixA (x n)
    L := fun n => prefixL (x n)
    pair := fun n => (hs n).1
    r := S.r
    C := fun n => prefixC (x n)
    rPos := S.rPos
    commonLeft := fun n => (he n).1
    commonRight := fun n => (he n).2.1
    loss := fun n => ENNReal.ofReal (S.budget n : ℝ)
    lossFinite := S.budgetFinite
    costLeft := ?_
    costRight := ?_
    mass := ?_
    cofinal := S.cofinal
    holes := ?_ }⟩⟩
  · intro n
    rw [NDS_prefixMass_cast,NDS_prefixMass_cast,← ENNReal.ofReal_add
      (by exact_mod_cast NDS_prefixMass_nonneg (S.r n) (prefixC (x n)))
      (by exact_mod_cast S.budgetNonneg n)]
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast (he n).2.2.1
  · intro n
    rw [NDS_prefixMass_cast,NDS_prefixMass_cast,← ENNReal.ofReal_add
      (by exact_mod_cast NDS_prefixMass_nonneg (S.r n) (prefixC (x n)))
      (by exact_mod_cast S.budgetNonneg n)]
    apply ENNReal.ofReal_le_ofReal
    exact_mod_cast (he n).2.2.2
  · refine ⟨ENNReal.ofReal (S.floor : ℝ),ENNReal.ofReal_pos.mpr
      (by exact_mod_cast S.floorPos),?_⟩
    intro n
    rw [NDS_prefixMass_cast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (hs n).2.1)
  · intro n a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    refine ⟨S.holeMod n,prefixHole (x n) b,S.holePos n,(hs n).2.2 b hb,
      S.deadline n,?_⟩
    intro m hm c hc
    exact (hx (max n m)).2.2 n (le_max_left _ _) m (le_max_right _ _) hm b hb c hc

theorem NDS_REMOTE_FROM_CXs_AND_FINITE_PREFIX
    (KM : CX_KM_gridLift) (K : CX_GL_compactness)
    (D : CX_LM_test_duality) (C : CX_KLM_convolution_test)
    (S : CX_GL_spectral) (h : B01_finite_prefix) : RemoteEndpoint :=
  NDS_REMOTE_FROM_FIVE_CXs_AND_B01 KM K D C S (NDS_B01_of_finite_prefix h)

#print axioms NDS_finite_prefix_compact
#print axioms NDS_prefixMass_cast
#print axioms NDS_prefixGrid_local
#print axioms NDS_B01_of_finite_prefix
#print axioms NDS_REMOTE_FROM_CXs_AND_FINITE_PREFIX

end NowhereDenseSpectralNative
