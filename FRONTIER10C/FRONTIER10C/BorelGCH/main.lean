import FRONTIER10C.BorelPartition.main

/-!
BorelGCH • PreLean r2. Candidate source, pending native verification.
Place in FRONTIER10C/FRONTIER10C/BorelGCH/main.lean in attack-on-stokes.
Depends on BorelPartition r3. No dependency on BorelCH.
The avoidance construction is adapted from BorelCH r2. A second selection
fixes all witnesses before fusion, so only closed sets enter the recursion.
-/

namespace FRONTIER10C.BorelGCH

set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev W (I : Type) := ℕ → I

def Bor {X : Type} [TopologicalSpace X] (E : Set X) : Prop :=
  @MeasurableSet X (borel X) E

def GCHAt (κ : Cardinal.{0}) : Prop :=
  2 ^ κ = Order.succ κ

/-- This scheme quantifies over the small cardinals in one Lean universe. -/
def GCH : Prop := ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ → GCHAt κ

def Homogeneous (I D : Type) [TopologicalSpace I] [DiscreteTopology I] : Prop :=
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  ∀ A : D → Set (W I), (∀ j, Bor (A j)) →
    ∃ e : W I → W I, Isometry e ∧
      ∀ y z : W I, ∀ j, e y ∈ A j ↔ e z ∈ A j

def Scheme : Prop :=
  ∀ (D I : Type) [TopologicalSpace I] [DiscreteTopology I],
    Cardinal.aleph0 ≤ Cardinal.mk D →
    Cardinal.mk I = Order.succ (Order.succ (Cardinal.mk D)) →
    Homogeneous I D

/-- The horizontal embedding is chosen before the vertical copy. -/
def Hereditary {I D : Type} [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace D] (R : Set (W I × W D)) : Prop :=
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  ∃ e : W I → W I, Isometry e ∧
    ∀ C : Set (W D), BorelPartition.ClosedCopy C →
    ∃ P : Set (W D), P ⊆ C ∧ BorelPartition.ClosedCopy P ∧
      ∀ y z : W I, ∀ x x' : W D, x ∈ P → x' ∈ P →
        ((e y,x) ∈ R ↔ (e z,x') ∈ R)

def Coded {I D : Type} [TopologicalSpace I] (R : Set (W I × W D)) : Prop :=
  ∃ A : D → Set (W I), (∀ j, Bor (A j)) ∧
    ∀ y z : W I, (∀ j, y ∈ A j ↔ z ∈ A j) →
      ∀ x : W D, (y,x) ∈ R ↔ (z,x) ∈ R

section Avoidance

variable {μ : Cardinal.{0}} {I : Type}

def Thin (μ : Cardinal.{0}) {I : Type} (s : Set I) : Prop :=
  Cardinal.mk s ≤ μ

theorem thin_union {J : Type} (hμ : Cardinal.aleph0 ≤ μ) (hJ : Cardinal.mk J ≤ μ)
    (s : J → Set I) (hs : ∀ j, Thin μ (s j)) : Thin μ (⋃ j, s j) := by
  unfold Thin at hs ⊢
  calc
    _ ≤ Cardinal.sum (fun j => Cardinal.mk ↥(s j)) :=
      Cardinal.mk_iUnion_le_sum_mk (f := s)
    _ ≤ Cardinal.sum (fun _ : J => μ) :=
      Cardinal.sum_le_sum _ _ hs
    _ = Cardinal.mk J * μ := Cardinal.sum_const' _ _
    _ ≤ μ := Cardinal.mul_le_of_le hμ hJ le_rfl

theorem outside_thin {I : Type} (hI : Cardinal.mk I = Order.succ μ)
    {s : Set I} (hs : Thin μ s) : ∃ a : I, a ∉ s := by
  by_contra h
  have hu : s = Set.univ := Set.eq_univ_of_forall fun a =>
    Classical.byContradiction fun ha => h ⟨a, ha⟩
  unfold Thin at hs
  rw [hu, Cardinal.mk_univ, hI] at hs
  exact (Order.lt_succ _).not_ge hs

theorem large_embedding {I : Type} (hI : Cardinal.mk I = Order.succ μ)
    {s : Set I} (hs : ¬ Thin μ s) :
    ∃ f : I → I, Function.Injective f ∧ ∀ a, f a ∈ s := by
  unfold Thin at hs
  have hcard : Cardinal.mk I ≤ Cardinal.mk s := by
    rw [hI]
    exact Order.succ_le_of_lt (lt_of_not_ge hs)
  obtain ⟨e⟩ := (Cardinal.le_def I ↥s).mp hcard
  exact ⟨fun a => (e a).1, fun _ _ h => e.injective (Subtype.ext h), fun a => (e a).2⟩

/-- At digit n, the forbidden letters depend only on the first n letters. -/
def Rule (μ : Cardinal.{0}) (B : ℕ → W I → Set I) : Prop :=
  (∀ n x, Thin μ (B n x)) ∧
  ∀ n x y, (∀ k : ℕ, k < n → x k = y k) → B n x = B n y

/-- A single rule catches each word in A at some digit at or after n. -/
def Captured (μ : Cardinal.{0}) (n : ℕ) (A : Set (W I)) : Prop :=
  ∃ B : ℕ → W I → Set I, Rule μ B ∧
    ∀ x ∈ A, ∃ k : ℕ, n ≤ k ∧ x k ∈ B k x

theorem captured_cover {J : Type} (hμ : Cardinal.aleph0 ≤ μ) (hJ : Cardinal.mk J ≤ μ)
    {n : ℕ} {A : Set (W I)} (U : J → Set (W I))
    (hU : ∀ j, Captured μ n (U j)) (hc : ∀ x ∈ A, ∃ j, x ∈ U j) :
    Captured μ n A := by
  classical
  unfold Captured at hU
  choose B hB hh using hU
  refine ⟨fun k x => ⋃ j, B j k x, ⟨?_, ?_⟩, ?_⟩
  · intro k x
    exact thin_union hμ hJ (fun j => B j k x) (fun j => (hB j).1 k x)
  · intro k x y hxy
    exact congrArg (fun V : J → Set I => ⋃ j, V j)
      (funext fun j => (hB j).2 k x y hxy)
  · intro x hx
    obtain ⟨j, hj⟩ := hc x hx
    obtain ⟨k, hk, ha⟩ := hh j x hj
    exact ⟨k, hk, Set.mem_iUnion.mpr ⟨j, ha⟩⟩

/-- Diagonalize by completing each finite prefix with arbitrary future letters. -/
theorem univ_not_captured (hI : Cardinal.mk I = Order.succ μ) :
    ¬ Captured μ 0 (Set.univ : Set (W I)) := by
  classical
  rintro ⟨B, hB, hh⟩
  have he (n : ℕ) (x : W I) : ∃ a : I, a ∉ B n x :=
    outside_thin hI (hB.1 n x)
  choose f hf using he
  obtain ⟨a, _⟩ := outside_thin hI (s := ∅) (by simp [Thin])
  let u : ℕ → W I :=
    Nat.rec (motive := fun _ => W I) (fun _ => a)
      (fun n y k => if k = n then f n y else y k)
  let x : W I := fun n => f n (u n)
  have past (n : ℕ) : ∀ k : ℕ, k < n → x k = u n k := by
    induction n with
    | zero => exact fun k hk => (Nat.not_lt_zero k hk).elim
    | succ n ih =>
      intro k hk
      change x k = (if k = n then f n (u n) else u n k)
      by_cases h : k = n
      · subst k
        simp [x]
      · rw [if_neg h]
        exact ih k (by omega)
  obtain ⟨k, _, hk⟩ := hh x (Set.mem_univ _)
  rw [hB.2 k x (u k) (past k)] at hk
  exact hf k (u k) hk

/-- A cover of an uncaptured set has an uncaptured member.
No regularity or disjointness of the pieces is needed here. -/
theorem free_member {J : Type} (hμ : Cardinal.aleph0 ≤ μ) (hJ : Cardinal.mk J ≤ μ)
    {n : ℕ} {A : Set (W I)} (hA : ¬ Captured μ n A)
    (U : J → Set (W I)) (hc : ∀ x ∈ A, ∃ j, x ∈ U j) :
    ∃ j, ¬ Captured μ n (U j) := by
  classical
  by_contra h
  apply hA
  refine captured_cover hμ hJ U ?_ hc
  intro j
  exact Classical.byContradiction fun hj => h ⟨j, hj⟩

def digitSlice (n : ℕ) (A : Set (W I)) (a : I) : Set (W I) :=
  {x | x ∈ A ∧ x n = a}

/-- If too few successors survived, forbid them now. On all other successors
use the corresponding rule from the next digit onwards. -/
theorem large_next {n : ℕ} {A : Set (W I)} (hA : ¬ Captured μ n A) :
    ¬ Thin μ {a : I | ¬ Captured μ (n + 1) (digitSlice n A a)} := by
  classical
  let S := {a : I | ¬ Captured μ (n + 1) (digitSlice n A a)}
  intro hS
  have aux (a : I) : ∃ B : ℕ → W I → Set I, Rule μ B ∧
      (a ∉ S → ∀ x ∈ digitSlice n A a, ∃ k : ℕ, n + 1 ≤ k ∧ x k ∈ B k x) := by
    by_cases ha : a ∈ S
    · exact ⟨fun _ _ => S, ⟨fun _ _ => hS, fun _ _ _ _ => rfl⟩,
        fun h => (h ha).elim⟩
    · have hcap : Captured μ (n + 1) (digitSlice n A a) :=
        Classical.byContradiction fun h => ha h
      obtain ⟨B, hB, hh⟩ := hcap
      exact ⟨B, hB, fun _ => hh⟩
  choose B hB hh using aux
  let D : ℕ → W I → Set I := fun k x => if n < k then B (x n) k x else S
  refine hA ⟨D, ⟨?_, ?_⟩, ?_⟩
  · intro k x
    by_cases hk : n < k
    · simp only [D, if_pos hk]
      exact (hB (x n)).1 k x
    · simp only [D, if_neg hk]
      exact hS
  · intro k x y hxy
    by_cases hk : n < k
    · simp only [D, if_pos hk]
      rw [hxy n hk]
      exact (hB (y n)).2 k x y hxy
    · simp only [D, if_neg hk]
  · intro x hx
    by_cases ha : x n ∈ S
    · exact ⟨n, le_rfl, by simpa only [D, if_neg (Nat.lt_irrefl n)] using ha⟩
    · obtain ⟨k, hk, hmem⟩ := hh (x n) ha x ⟨hx, rfl⟩
      have hnk : n < k := hk
      exact ⟨k, Nat.le_of_lt hnk, by simpa only [D, if_pos hnk] using hmem⟩

theorem free_nonempty {n : ℕ} {A : Set (W I)} (hA : ¬ Captured μ n A) :
    A.Nonempty := by
  classical
  by_contra h
  have ht : Thin μ (∅ : Set I) := by simp [Thin]
  exact hA ⟨fun _ _ => ∅, ⟨fun _ _ => ht, fun _ _ _ _ => rfl⟩,
    fun x hx => (h ⟨x, hx⟩).elim⟩

end Avoidance

section ClosedFusion

open Filter Topology
variable {μ : Cardinal.{0}} {I : Type}

/-- Within each input cylinder, equality of the next digit is preserved and reflected. -/
def PrefixIso (e : W I → W I) : Prop :=
  ∀ (x y : W I) (n : ℕ), (∀ k : ℕ, k < n → x k = y k) →
    (e x n = e y n ↔ x n = y n)

theorem prefix_firstDiff {e : W I → W I} (he : PrefixIso e)
    {x y : W I} (hxy : x ≠ y) :
    e x ≠ e y ∧ PiNat.firstDiff (e x) (e y) = PiNat.firstDiff x y := by
  let n := PiNat.firstDiff x y
  have hp : ∀ k : ℕ, k < n → x k = y k := PiNat.mem_cylinder_firstDiff x y
  have hn : e x n ≠ e y n := fun h =>
    PiNat.apply_firstDiff_ne hxy ((he x y n hp).mp h)
  have hne : e x ≠ e y := fun h => hn (congrFun h n)
  refine ⟨hne, le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun h => hn (PiNat.apply_eq_of_lt_firstDiff h)
  · apply (PiNat.mem_cylinder_iff_le_firstDiff hne n).mp
    intro k hk
    exact (he x y k (fun j hj => hp j (lt_trans hj hk))).mpr (hp k hk)

/-- A closed set that evades all forbidden-letter rules contains a full copy. -/
theorem fuse_closed [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Order.succ μ)
    {A : Set (W I)} (ha : ¬ Captured μ 0 A) (hA : IsClosed A) :
    ∃ e : W I → W I, PrefixIso e ∧ ∀ x, e x ∈ A := by
  classical
  have branch (n : ℕ) (R : Set (W I)) :
      ∃ f : I → I, ¬ Captured μ n R →
        Function.Injective f ∧ ∀ i, ¬ Captured μ (n + 1) (digitSlice n R (f i)) := by
    by_cases h : Captured μ n R
    · exact ⟨id, fun hn => (hn h).elim⟩
    obtain ⟨f, hf, hs⟩ := large_embedding hI (large_next h)
    exact ⟨f, fun _ => ⟨hf, hs⟩⟩
  choose f h using branch
  let step := fun (n : ℕ) (R : Set (W I)) (a : I) => digitSlice n R (f n R a)
  let run : W I → ℕ → Set (W I) := fun x =>
    Nat.rec (motive := fun _ => Set (W I)) A (fun n R => step n R (x n))
  let e : W I → W I := fun x n => f n (run x n) (x n)
  have hs (x : W I) (n : ℕ) :
      run x (n + 1) = digitSlice n (run x n) (e x n) := rfl
  have free (x : W I) (n : ℕ) : ¬ Captured μ n (run x n) := by
    induction n with
    | zero => exact ha
    | succ n ih => exact (h n (run x n) ih).2 (x n)
  have same (x y : W I) (n : ℕ) :
      (∀ k : ℕ, k < n → x k = y k) → run x n = run y n := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hp
      change step n (run x n) (x n) = step n (run y n) (y n)
      rw [ih (fun k hk => hp k (Nat.lt_succ_of_lt hk)), hp n (Nat.lt_succ_self n)]
  refine ⟨e, ?_, ?_⟩
  · intro x y n hp
    change f n (run x n) (x n) = f n (run y n) (y n) ↔ x n = y n
    rw [same x y n hp]
    exact (h n (run y n) (free y n)).1.eq_iff
  · intro x
    have hm : Antitone (run x) := antitone_nat_of_succ_le fun n => by
      rw [hs x n]
      exact fun _ hy => hy.1
    have hpt (n : ℕ) : ∃ y, y ∈ run x n := free_nonempty (free x n)
    choose p hp using hpt
    have mem (n : ℕ) : p n ∈ A :=
      (hm (Nat.zero_le n) : run x n ⊆ run x 0) (hp n)
    have stable (k n : ℕ) (hkn : k + 1 ≤ n) : p n k = e x k := by
      have hh : p n ∈ run x (k + 1) :=
        (hm hkn : run x n ⊆ run x (k + 1)) (hp n)
      rw [hs x k] at hh
      exact hh.2
    have hu : Tendsto p atTop (𝓝 (e x)) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      exact tendsto_atTop_of_eventually_const (i₀ := k + 1) (stable k)
    exact hA.mem_of_tendsto hu (Eventually.of_forall mem)

end ClosedFusion

section Simultaneous

variable {I D : Type} {μ : Cardinal.{0}}

theorem witness_bound (hD : Cardinal.aleph0 ≤ Cardinal.mk D) :
    Cardinal.mk (D → ℕ → ℕ) ≤ Cardinal.mk (Set D) := by
  let code (w : D → ℕ → ℕ) : Set (D × ℕ × ℕ) :=
    {p | w p.1 p.2.1 = p.2.2}
  have hinj : Function.Injective code := by
    intro w v eq
    funext j n
    have hm : (j, n, v j n) ∈ code v := rfl
    rw [← eq] at hm
    exact hm
  have hn : Cardinal.mk ℕ ≤ Cardinal.mk D := Cardinal.mk_nat.le.trans hD
  have hn2 : Cardinal.mk (ℕ × ℕ) ≤ Cardinal.mk D := by
    simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mul_le_of_le hD hn hn
  have hprod : Cardinal.mk (D × ℕ × ℕ) ≤ Cardinal.mk D := by
    simpa only [Cardinal.mk_prod, Cardinal.lift_id] using
      Cardinal.mul_le_of_le hD (le_refl (Cardinal.mk D)) hn2
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  rw [Cardinal.mk_set, Cardinal.mk_set]
  exact Cardinal.power_le_power_left (by simp) hprod

variable [TopologicalSpace I] [DiscreteTopology I]

/-- At each test choose a side, then fix one closed-graph witness per test.
No intersection of uncountably many Borel sets is assumed Borel. -/
theorem closed_refinement (hD : Cardinal.aleph0 ≤ Cardinal.mk D)
    (hμ : Cardinal.aleph0 ≤ μ) (hc : Cardinal.mk (Set D) ≤ μ)
    (hI : Cardinal.mk I = Order.succ μ)
    (A : D → Set (W I)) (hA : ∀ j, Bor (A j)) :
    ∃ F : Set (W I), IsClosed F ∧ ¬ Captured μ 0 F ∧
      ∀ y ∈ F, ∀ z ∈ F, ∀ j, y ∈ A j ↔ z ∈ A j := by
  classical
  let U (b : Set D) : Set (W I) := {y | ∀ j, y ∈ A j ↔ j ∈ b}
  obtain ⟨b, hb⟩ := free_member hμ hc (univ_not_captured hI) U
    (fun y _ => ⟨{j | y ∈ A j}, fun _ => Iff.rfl⟩)
  let V (j : D) : Set (W I) := if j ∈ b then A j else (A j)ᶜ
  have hV (j : D) : BorelPartition.BorelSet (V j) := by
    letI : MeasurableSpace (W I) := borel (W I)
    have h : MeasurableSet (A j) := hA j
    by_cases hj : j ∈ b
    · rw [show V j = A j from if_pos hj]
      exact h
    · rw [show V j = (A j)ᶜ from if_neg hj]
      exact h.compl
  have side (y : W I) (j : D) : y ∈ V j ↔ (y ∈ A j ↔ j ∈ b) := by
    by_cases hj : j ∈ b <;> simp [V, hj]
  choose w hw using fun j => BorelPartition.borel_graph (hV j)
  let L (t : D → ℕ → ℕ) (j : D) : Set (W I) :=
    {y | y ∈ V j ∧ t j = w j y}
  let K (t : D → ℕ → ℕ) : Set (W I) := ⋂ j, L t j
  have hK (t : D → ℕ → ℕ) : IsClosed (K t) := by
    apply isClosed_iInter
    intro j
    have hm : Continuous (fun y : W I => (y, t j)) :=
      continuous_id.prodMk continuous_const
    exact (hw j).1.preimage hm
  have hcov (y : W I) (hy : y ∈ U b) : ∃ t, y ∈ K t :=
    ⟨fun j => w j y, Set.mem_iInter.mpr fun j => ⟨(side y j).mpr (hy j), rfl⟩⟩
  obtain ⟨t, ht⟩ := free_member hμ ((witness_bound hD).trans hc) hb K hcov
  refine ⟨K t, hK t, ht, ?_⟩
  intro y hy z hz j
  have hyj : y ∈ L t j := Set.mem_iInter.mp hy j
  have hzj : z ∈ L t j := Set.mem_iInter.mp hz j
  exact ((side y j).mp hyj.1).trans ((side z j).mp hzj.1).symm

theorem homogeneous_of_bound (hD : Cardinal.aleph0 ≤ Cardinal.mk D)
    (hμ : Cardinal.aleph0 ≤ μ) (hI : Cardinal.mk I = Order.succ μ)
    (hc : Cardinal.mk (Set D) ≤ μ) : Homogeneous I D := by
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  intro A hA
  obtain ⟨F, hF, hf, hm⟩ := closed_refinement hD hμ hc hI A hA
  obtain ⟨e, he, hmem⟩ := fuse_closed hI hf hF
  have hi : Isometry e := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    by_cases hxy : x = y
    · subst y
      simp
    obtain ⟨hne, hfd⟩ := prefix_firstDiff he hxy
    exact (PiNat.dist_eq_of_ne hne).trans
      ((congrArg (fun k : ℕ => (1 / 2 : ℝ) ^ k) hfd).trans
        (PiNat.dist_eq_of_ne hxy).symm)
  exact ⟨e, hi, fun y z => hm (e y) (hmem y) (e z) (hmem z)⟩

theorem power_bound [Nontrivial I] (h : Homogeneous I D) :
    Cardinal.mk (Set D) < Cardinal.mk I := by
  apply lt_of_not_ge
  intro hle
  obtain ⟨f⟩ := (Cardinal.le_def I (Set D)).mp hle
  let A (j : D) : Set (W I) := {x | j ∈ f (x 0)}
  have hA (j : D) : Bor (A j) := BorelPartition.bp_test 0 (fun i => j ∈ f i)
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  obtain ⟨e, he, hm⟩ := h A hA
  obtain ⟨a, b, hab⟩ := exists_pair_ne I
  let x : W I := fun _ => a
  let y : W I := fun _ => b
  have hd : e x 0 = e y 0 := f.injective (Set.ext fun j => hm x y j)
  have hp : e x ∈ PiNat.cylinder (e y) 1 := by
    intro k hk
    have hk' : k = 0 := by omega
    subst k
    exact hd
  have hx : x ∈ PiNat.cylinder y 1 :=
    PiNat.mem_cylinder_iff_dist_le.mpr
      ((he.dist_eq x y).symm.le.trans (PiNat.mem_cylinder_iff_dist_le.mp hp))
  exact hab (hx 0 Nat.zero_lt_one)

theorem homogeneity_iff (hD : Cardinal.aleph0 ≤ Cardinal.mk D)
    (hμ : Cardinal.aleph0 ≤ μ) (hI : Cardinal.mk I = Order.succ μ) :
    Homogeneous I D ↔ 2 ^ Cardinal.mk D ≤ μ := by
  letI : Nontrivial I := Cardinal.one_lt_iff_nontrivial.mp
    (Cardinal.one_lt_aleph0.trans_le (hμ.trans ((Order.lt_succ μ).le.trans hI.symm.le)))
  constructor
  · intro h
    have hlt := power_bound h
    rw [Cardinal.mk_set, hI, Order.lt_succ_iff] at hlt
    exact hlt
  · intro h
    apply homogeneous_of_bound hD hμ hI
    rw [Cardinal.mk_set]
    exact h

theorem local_iff (hD : Cardinal.aleph0 ≤ Cardinal.mk D)
    (hI : Cardinal.mk I = Order.succ (Order.succ (Cardinal.mk D))) :
    GCHAt (Cardinal.mk D) ↔ Homogeneous I D := by
  rw [homogeneity_iff hD (hD.trans (Order.lt_succ _).le) hI]
  unfold GCHAt
  exact ⟨fun h => h.le, fun h => le_antisymm h
    (Order.succ_le_of_lt (Cardinal.cantor _))⟩

theorem gch_iff_scheme : GCH ↔ Scheme := by
  constructor
  · intro h D I ti di hD hI
    exact (local_iff hD hI).mp (h _ hD)
  · intro h κ hκ
    let D : Type := κ.out
    let I : Type := (Order.succ (Order.succ (Cardinal.mk D))).out
    letI : TopologicalSpace I := ⊥
    letI : DiscreteTopology I := ⟨rfl⟩
    have he : Cardinal.mk D = κ := Cardinal.mk_out _
    have hD : Cardinal.aleph0 ≤ Cardinal.mk D := hκ.trans he.symm.le
    have hI : Cardinal.mk I = Order.succ (Order.succ (Cardinal.mk D)) := Cardinal.mk_out _
    rw [← he]
    exact (local_iff hD hI).mpr (h D I hD hI)

end Simultaneous

/-- Reindex arbitrary tests along an injection, using the empty test elsewhere. -/
theorem pack {I D J : Type} [TopologicalSpace I] (h : Cardinal.mk J ≤ Cardinal.mk D)
    (A : J → Set (W I)) (hA : ∀ j, Bor (A j)) :
    ∃ B : D → Set (W I), (∀ j, Bor (B j)) ∧
      ∀ y z : W I, (∀ j, y ∈ B j ↔ z ∈ B j) →
        ∀ j, y ∈ A j ↔ z ∈ A j := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
  let B (i : D) : Set (W I) :=
    if hi : i ∈ Set.range e then A (Classical.choose hi) else ∅
  have he (j : J) : B (e j) = A j := by
    have hr : e j ∈ Set.range e := ⟨j, rfl⟩
    dsimp only [B]
    rw [dif_pos hr, e.injective (Classical.choose_spec hr)]
  refine ⟨B, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [he]
      exact hA j
    · rw [show B i = ∅ from dif_neg hi]
      letI : MeasurableSpace (W I) := borel (W I)
      exact MeasurableSet.empty
  · intro y z hz j
    simpa only [he] using hz (e j)

end FRONTIER10C.BorelGCH

namespace FRONTIER10C.BorelGCH

set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem code_index_bound {D : Type} (hD : Cardinal.aleph0 ≤ Cardinal.mk D) :
    Cardinal.mk (ℕ × D) ≤ Cardinal.mk D := by
  have hn : Cardinal.mk ℕ ≤ Cardinal.mk D := by
    rw [Cardinal.mk_nat]
    exact hD
  simpa only [Cardinal.mk_prod, Cardinal.lift_id] using
    Cardinal.mul_le_of_le hD hn (le_refl (Cardinal.mk D))

/-- A finite list of coordinate requirements determines a test on the first
factor. Taking the interior makes this test open even for an infinite cylinder. -/
private theorem coded_open {I D : Type} [TopologicalSpace I] [TopologicalSpace D]
    (hD : Cardinal.aleph0 ≤ Cardinal.mk D) {R : Set (W I × W D)}
    (hR : IsOpen R) : Coded R := by
  classical
  let C (t : Finset (ℕ × D)) (x : W D) : Prop := ∀ p ∈ t, x p.1 = p.2
  let A (t : Finset (ℕ × D)) : Set (W I) :=
    interior {y | ∀ x : W D, C t x → (y, x) ∈ R}
  have hA (t : Finset (ℕ × D)) : Bor (A t) := by
    letI : MeasurableSpace (W I) := borel (W I)
    letI : BorelSpace (W I) := ⟨rfl⟩
    have ho : IsOpen (A t) := isOpen_interior
    exact ho.measurableSet
  have hsize : Cardinal.mk (Finset (ℕ × D)) ≤ Cardinal.mk D := by
    letI : Infinite D := Cardinal.aleph0_le_mk_iff.mp hD
    rw [Cardinal.mk_finset_of_infinite]
    exact code_index_bound hD
  obtain ⟨B, hB, hBA⟩ := pack hsize A hA
  have step (y z : W I) (h : ∀ t, y ∈ A t → z ∈ A t)
      (x : W D) (hyx : (y, x) ∈ R) : (z, x) ∈ R := by
    obtain ⟨U, V, hU, hV, hy, hx, hUV⟩ := isOpen_prod_iff.mp hR y x hyx
    obtain ⟨F, v, hv, hsub⟩ := (isOpen_pi_iff (A := fun _ : ℕ => D)).mp hV x hx
    let t : Finset (ℕ × D) := F.image (fun i => (i, x i))
    have hxt : C t x := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      rfl
    have hUt : U ⊆ {a : W I | ∀ b : W D, C t b → (a, b) ∈ R} := by
      intro a ha b hb
      apply hUV
      refine ⟨ha, hsub ?_⟩
      intro i hi
      have heq : b i = x i :=
        hb (i, x i) (Finset.mem_image.mpr ⟨i, Finset.mem_coe.mp hi, rfl⟩)
      change b i ∈ v i
      rw [heq]
      exact (hv i (Finset.mem_coe.mp hi)).2
    have hyt : y ∈ A t := interior_maximal hUt hU hy
    have hz : z ∈ interior {a : W I | ∀ b : W D, C t b → (a, b) ∈ R} := h t hyt
    have hz' : ∀ b : W D, C t b → (z, b) ∈ R := interior_subset hz
    exact hz' x hxt
  refine ⟨B, hB, ?_⟩
  intro y z h x
  have he := hBA y z h
  exact ⟨step y z (fun t => (he t).mp) x, step z y (fun t => (he t).mpr) x⟩

/-- Every jointly Borel relation has its vertical sections determined by
at most |D| Borel tests on the first factor. -/
theorem coded_borel {I D : Type} [TopologicalSpace I] [TopologicalSpace D]
    [DiscreteTopology D] (hD : Cardinal.aleph0 ≤ Cardinal.mk D)
    {R : Set (W I × W D)} (hR : Bor R) : Coded R := by
  classical
  refine MeasurableSpace.generateFrom_induction
    {s : Set (W I × W D) | IsOpen s} (fun s _ => Coded s) ?_ ?_ ?_ ?_ R hR
  · intro s hs _
    exact coded_open hD hs
  · exact coded_open hD isOpen_empty
  · intro s _ ih
    obtain ⟨A, hA, hs⟩ := ih
    refine ⟨A, hA, ?_⟩
    intro y z h x
    exact not_congr (hs y z h x)
  · intro s _ ih
    unfold Coded at ih
    choose A hA htest using ih
    obtain ⟨B, hB, hBA⟩ := pack (code_index_bound hD)
      (fun p : ℕ × D => A p.1 p.2) (fun p => hA p.1 p.2)
    refine ⟨B, hB, ?_⟩
    intro y z h x
    have eq (n : ℕ) : (y, x) ∈ s n ↔ (z, x) ∈ s n :=
      htest n y z (fun j => hBA y z h (n, j)) x
    rw [Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr eq

end FRONTIER10C.BorelGCH

namespace FRONTIER10C.BorelGCH

set_option autoImplicit false

/-- Every first-letter cylinder contains a closed copy, including when the
alphabet consists of a single letter. -/
private theorem rect_head_copy {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (d : D) : BorelPartition.ClosedCopy {x : W D | x 0 = d} := by
  let prepend : W D → W D := fun x =>
    Nat.rec (motive := fun _ => D) d (fun n _ => x n)
  let tail : W D → W D := fun x n => x (n + 1)
  have hp : Continuous prepend := by
    refine continuous_pi fun n => ?_
    cases n with
    | zero =>
      change Continuous (fun _ : W D => d)
      exact continuous_const
    | succ n => exact continuous_apply (A := fun _ : ℕ => D) n
  have ht : Continuous tail := continuous_pi fun n =>
    continuous_apply (A := fun _ : ℕ => D) (n + 1)
  have hl : Function.LeftInverse tail prepend := by
    intro x
    funext n
    rfl
  refine ⟨prepend, hl.isClosedEmbedding ht hp, ?_⟩
  rintro _ ⟨x, rfl⟩
  rfl

/-- The hereditary rectangle principle forces the strict power-set bound.
The same isometry must work for all first-letter cylinders on the right. -/
theorem rect_bound {I D : Type} [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace D] [DiscreteTopology D] [Nontrivial I]
    (h : ∀ R : Set (W I × W D), Bor R → Hereditary R) :
    Cardinal.mk (Set D) < Cardinal.mk I := by
  apply lt_of_not_ge
  intro hle
  obtain ⟨f⟩ := (Cardinal.le_def I (Set D)).mp hle
  let R : Set (W I × W D) := {p | p.2 0 ∈ f (p.1 0)}
  have hR : Bor R := by
    have hu : Continuous (fun p : W I × W D => p.1 0) :=
      (continuous_apply (A := fun _ : ℕ => I) 0).comp continuous_fst
    have hv : Continuous (fun p : W I × W D => p.2 0) :=
      (continuous_apply (A := fun _ : ℕ => D) 0).comp continuous_snd
    have hopen : IsOpen R :=
      (isOpen_discrete {q : I × D | q.2 ∈ f q.1}).preimage (hu.prodMk hv)
    change MeasurableSpace.GenerateMeasurable {U : Set (W I × W D) | IsOpen U} R
    exact MeasurableSpace.GenerateMeasurable.basic _ hopen
  have hh := h R hR
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  obtain ⟨e, he, hevery⟩ := hh
  obtain ⟨a, b, hab⟩ := exists_pair_ne I
  let y : W I := fun _ => a
  let z : W I := fun _ => b
  have heq : e y 0 = e z 0 := by
    apply f.injective
    apply Set.ext
    intro d
    obtain ⟨P, hP, ⟨u, _, hu⟩, hmono⟩ :=
      hevery {x : W D | x 0 = d} (rect_head_copy d)
    let w : W D := fun _ => d
    have hw : u w ∈ P := hu ⟨w, rfl⟩
    have hd : u w 0 = d := hP hw
    have hm : u w 0 ∈ f (e y 0) ↔ u w 0 ∈ f (e z 0) :=
      hmono y z (u w) (u w) hw hw
    rw [hd] at hm
    exact hm
  have hprefix : e y ∈ PiNat.cylinder (e z) 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    exact heq
  have hsource : y ∈ PiNat.cylinder z 1 := by
    apply PiNat.mem_cylinder_iff_dist_le.mpr
    exact (he.dist_eq y z).symm.le.trans (PiNat.mem_cylinder_iff_dist_le.mp hprefix)
  exact hab (hsource 0 Nat.zero_lt_one)

end FRONTIER10C.BorelGCH

namespace FRONTIER10C.BorelGCH

set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {I D : Type} [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace D] [DiscreteTopology D]

/-- Every vertical section is exactly the same along the selected image. -/
theorem common_section (hD : Cardinal.aleph0 ≤ Cardinal.mk D)
    (h : Homogeneous I D) {R : Set (W I × W D)} (hR : Bor R) :
    letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
    ∃ e : W I → W I, Isometry e ∧
      ∀ y z : W I, ∀ x : W D, (e y, x) ∈ R ↔ (e z, x) ∈ R := by
  obtain ⟨A, hA, ht⟩ := coded_borel hD hR
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  obtain ⟨e, he, hm⟩ := h A hA
  exact ⟨e, he, fun y z => ht (e y) (e z) (hm y z)⟩

/-- A fixed isometry works for every vertical closed copy. The chosen cover
member and the vertical subcopy may depend on that copy. -/
def CoverRectangles (I D : Type) [TopologicalSpace I] [DiscreteTopology I]
    [TopologicalSpace D] : Prop :=
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  ∀ U : D → Set (W I × W D), (∀ d, Bor (U d)) →
    (∀ p, ∃ d, p ∈ U d) →
    ∃ e : W I → W I, Isometry e ∧
      ∀ C : Set (W D), BorelPartition.ClosedCopy C →
        ∃ (d : D) (P : Set (W D)), P ⊆ C ∧ BorelPartition.ClosedCopy P ∧
          ∀ y : W I, ∀ x ∈ P, (e y, x) ∈ U d

/-- Apply the compiled cover_on_closedCopy theorem to a common section. -/
theorem covers_of_tests [Nonempty I]
    (hD : Cardinal.mk D = Cardinal.aleph Ordinal.omega0)
    (h : Homogeneous I D) : CoverRectangles I D := by
  classical
  have hd : Cardinal.aleph0 ≤ Cardinal.mk D :=
    (Cardinal.aleph0_le_aleph _).trans hD.symm.le
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  intro U hU hcov
  have hall (d : D) : Coded (U d) := coded_borel hd (hU d)
  unfold Coded at hall
  choose A hA ht using hall
  have hsize : Cardinal.mk (D × D) ≤ Cardinal.mk D := by
    simpa only [Cardinal.mk_prod, Cardinal.lift_id] using (Cardinal.mul_eq_self hd).le
  obtain ⟨B, hB, hBA⟩ := pack hsize
    (fun p : D × D => A p.1 p.2) (fun p => hA p.1 p.2)
  obtain ⟨e, he, hm⟩ := h B hB
  let y₀ : W I := fun _ => Classical.arbitrary I
  let S (d : D) : Set (W D) := {x | (e y₀, x) ∈ U d}
  have hS (d : D) : BorelPartition.BorelSet (S d) := by
    have hc : Continuous (fun x : W D => (e y₀, x)) := continuous_const.prodMk continuous_id
    exact hc.borel_measurable (hU d)
  refine ⟨e, he, ?_⟩
  intro C hC
  obtain ⟨d, hp⟩ := BorelPartition.cover_on_closedCopy hD hC S hS
    (fun x _ => hcov (e y₀, x))
  refine ⟨d, C ∩ S d, Set.inter_subset_left, hp, ?_⟩
  intro y x hx
  have hrel := hBA (e y₀) (e y) (hm y₀ y)
  exact (ht d (e y₀) (e y) (fun j => hrel (d, j)) x).mp hx.2

theorem rectangles_of_covers [Nontrivial D] (h : CoverRectangles I D)
    {R : Set (W I × W D)} (hR : Bor R) : Hereditary R := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  let U (d : D) : Set (W I × W D) := if d = a then R else Rᶜ
  have hb (d : D) : Bor (U d) := by
    letI : MeasurableSpace (W I × W D) := borel (W I × W D)
    have hs : MeasurableSet R := hR
    by_cases hd : d = a
    · rw [show U d = R from if_pos hd]
      exact hs
    · rw [show U d = Rᶜ from if_neg hd]
      exact hs.compl
  have hc (p : W I × W D) : ∃ d, p ∈ U d := by
    by_cases hx : p ∈ R
    · exact ⟨a, by simpa [U] using hx⟩
    · exact ⟨b, by simpa [U, hab.symm] using hx⟩
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  obtain ⟨e, he, hp⟩ := h U hb hc
  refine ⟨e, he, ?_⟩
  intro C hC
  obtain ⟨d, P, hsub, hcopy, hm⟩ := hp C hC
  refine ⟨P, hsub, hcopy, ?_⟩
  intro y z x x' hx hx'
  have side (p : W I × W D) (hz : p ∈ U d) : p ∈ R ↔ d = a := by
    by_cases hd : d = a
    · have hp' : p ∈ R := by simpa [U, hd] using hz
      exact iff_of_true hp' hd
    · have hp' : p ∉ R := by simpa [U, hd] using hz
      exact iff_of_false hp' hd
  exact (side _ (hm y x hx)).trans (side _ (hm z x' hx')).symm

/-- Local GCH at the first singular aleph via the hereditary rectangle test. -/
theorem rectangles_iff (hD : Cardinal.mk D = Cardinal.aleph Ordinal.omega0)
    (hI : Cardinal.mk I = Order.succ (Order.succ (Cardinal.mk D))) :
    GCHAt (Cardinal.aleph Ordinal.omega0) ↔
      ∀ R : Set (W I × W D), Bor R → Hereditary R := by
  have hD' : Cardinal.aleph0 ≤ Cardinal.mk D :=
    (Cardinal.aleph0_le_aleph _).trans hD.symm.le
  have hμ := hD'.trans (Order.lt_succ (Cardinal.mk D)).le
  letI : Nontrivial I := Cardinal.one_lt_iff_nontrivial.mp
    (Cardinal.one_lt_aleph0.trans_le (hμ.trans ((Order.lt_succ _).le.trans hI.symm.le)))
  letI : Nontrivial D := Cardinal.one_lt_iff_nontrivial.mp
    (Cardinal.one_lt_aleph0.trans_le hD')
  rw [← hD, local_iff hD' hI]
  constructor
  · intro h R hR
    exact rectangles_of_covers (covers_of_tests hD h) hR
  · intro h
    have hb := rect_bound h
    rw [hI, Order.lt_succ_iff] at hb
    exact homogeneous_of_bound hD' hμ hI hb

theorem covers_iff (hD : Cardinal.mk D = Cardinal.aleph Ordinal.omega0)
    (hI : Cardinal.mk I = Order.succ (Order.succ (Cardinal.mk D))) :
    GCHAt (Cardinal.aleph Ordinal.omega0) ↔ CoverRectangles I D := by
  have hd : Cardinal.aleph0 ≤ Cardinal.mk D :=
    (Cardinal.aleph0_le_aleph _).trans hD.symm.le
  letI : Nontrivial D := Cardinal.one_lt_iff_nontrivial.mp
    (Cardinal.one_lt_aleph0.trans_le hd)
  have hi := hd.trans (Order.lt_succ (Cardinal.mk D)).le
  letI : Nontrivial I := Cardinal.one_lt_iff_nontrivial.mp
    (Cardinal.one_lt_aleph0.trans_le (hi.trans ((Order.lt_succ _).le.trans hI.symm.le)))
  constructor
  · intro h
    rw [← hD] at h
    exact covers_of_tests hD ((local_iff hd hI).mp h)
  · intro h
    exact (rectangles_iff hD hI).mpr (fun _ hR => rectangles_of_covers h hR)

def RectangleScheme : Prop :=
  ∀ (D I : Type) [TopologicalSpace D] [DiscreteTopology D]
    [TopologicalSpace I] [DiscreteTopology I],
    Cardinal.mk D = Cardinal.aleph Ordinal.omega0 →
    Cardinal.mk I = Order.succ (Order.succ (Cardinal.mk D)) →
    ∀ R : Set (W I × W D), Bor R → Hereditary R

theorem local_rectangles : GCHAt (Cardinal.aleph Ordinal.omega0) ↔ RectangleScheme := by
  constructor
  · intro h D' I' td dd ti di hD hI
    exact (rectangles_iff hD hI).mp h
  · intro h
    let D' : Type := (Cardinal.aleph (Ordinal.omega0 : Ordinal.{0})).out
    let I' : Type := (Order.succ (Order.succ (Cardinal.mk D'))).out
    letI : TopologicalSpace D' := ⊥
    letI : DiscreteTopology D' := ⟨rfl⟩
    letI : TopologicalSpace I' := ⊥
    letI : DiscreteTopology I' := ⟨rfl⟩
    have hD : Cardinal.mk D' = Cardinal.aleph Ordinal.omega0 := Cardinal.mk_out _
    have hI : Cardinal.mk I' = Order.succ (Order.succ (Cardinal.mk D')) := Cardinal.mk_out _
    exact (rectangles_iff hD hI).mpr (h D' I' hD hI)

theorem main : (GCH ↔ Scheme) ∧
    (GCHAt (Cardinal.aleph Ordinal.omega0) ↔ RectangleScheme) :=
  ⟨gch_iff_scheme, local_rectangles⟩

end FRONTIER10C.BorelGCH
