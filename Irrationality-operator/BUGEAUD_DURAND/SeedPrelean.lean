import BUGEAUD_DURAND.FlowPrelean
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
Product-seed prelean. Avoid a general projective extension theorem by
sampling one independent finite coordinate for each possible parent.
An entire finite path is a measurable rectangle of seed coordinates.
No new CI submission; no arithmetic bound asserted.
-/
namespace BugeaudDurand.Seed

open scoped BigOperators ENNReal
open Set MeasureTheory BugeaudDurand.Prefix

/-- A plan specifies the finite hit alphabet of each parent and its child map.
Occupancy supplies positivity, and allowed children extend their parent. -/
structure Plan (depth : ℕ → ℕ) where
  mono : Monotone depth
  root : Word (depth 0)
  choices : ∀ j, Word (depth j) → ℕ
  positive : ∀ j w, 0 < choices j w
  select : ∀ j (w : Word (depth j)), Fin (choices j w) → Word (depth (j+1))
  extendsParent : ∀ j w r,
    restrictWord (mono (Nat.le_succ j)) (select j w r) = w

variable {depth : ℕ → ℕ} (T : Plan depth)

abbrev SeedIndex (depth : ℕ → ℕ) := Σ j : ℕ, Word (depth j)
abbrev SeedSpace := ∀ i : SeedIndex depth, Fin (T.choices i.1 i.2)

/-- The selected word, recursively reading the appropriate independent seed. -/
def path (u : SeedSpace T) : (j : ℕ) → Word (depth j)
  | 0 => T.root
  | j+1 => T.select j (path u j) (u ⟨j,path u j⟩)

theorem path_succ (u : SeedSpace T) (j : ℕ) :
    path T u (j+1) = T.select j (path T u j) (u ⟨j,path T u j⟩) := rfl

theorem BD_path_restrict (u : SeedSpace T) {i j : ℕ} (h : i ≤ j) :
    restrictWord (T.mono h) (path T u j) = path T u i := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact BD_restrict_self _
  | succ j ih =>
    by_cases hi : i = j+1
    · subst i
      exact BD_restrict_self _
    · have h' : i ≤ j := by omega
      rw [← BD_restrict_comp (T.mono h') (T.mono (Nat.le_succ j)),
        path_succ, T.extendsParent]
      exact ih h'

/-- The selected seed for the parent at step i of a prescribed finite path. -/
def prescribedIndex {k : ℕ} (w : Word (depth k)) (i : Fin k) : SeedIndex depth :=
  ⟨i.val, restrictWord (T.mono i.isLt.le) w⟩

/-- The coordinate predicate: the sampled child must be the next prefix of w. -/
def selectionPredicate {k : ℕ} (w : Word (depth k)) (i : SeedIndex depth) :
    Set (Fin (T.choices i.1 i.2)) :=
  if hi : i.1 < k then
    {r | T.select i.1 i.2 r = restrictWord (T.mono (Nat.succ_le_of_lt hi)) w}
  else Set.univ

noncomputable def seedCoordinates {k : ℕ} (w : Word (depth k)) :
    Finset (SeedIndex depth) := by
  classical
  exact Finset.univ.image (prescribedIndex T w)

theorem BD_prescribedIndex_injective {k : ℕ} (w : Word (depth k)) :
    Function.Injective (prescribedIndex T w) := by
  intro i j h
  exact Fin.ext (congrArg Sigma.fst h)

theorem BD_path_event_iff (u : SeedSpace T) {k : ℕ} (w : Word (depth k)) :
    path T u k = w ↔
      restrictWord (T.mono (Nat.zero_le k)) w = T.root ∧
      ∀ i : Fin k, u (prescribedIndex T w i) ∈
        selectionPredicate T w (prescribedIndex T w i) := by
  constructor
  · intro hw
    subst w
    constructor
    · exact BD_path_restrict T u (Nat.zero_le k)
    · intro i
      have h₁ := BD_path_restrict T u i.isLt.le
      have h₂ := BD_path_restrict T u (Nat.succ_le_of_lt i.isLt)
      simp [selectionPredicate, prescribedIndex, i.isLt]
      change T.select i.val (restrictWord (T.mono i.isLt.le) (path T u k))
        (u ⟨i.val, restrictWord (T.mono i.isLt.le) (path T u k)⟩) =
          restrictWord (T.mono (Nat.succ_le_of_lt i.isLt)) (path T u k)
      rw [h₁, h₂]
      rfl
  · rintro ⟨hroot, hsel⟩
    have hall : ∀ i (hi : i ≤ k), path T u i = restrictWord (T.mono hi) w := by
      intro i
      induction i with
      | zero =>
        intro hi
        exact hroot.symm
      | succ i ih =>
        intro hi
        have hlt : i < k := by omega
        have hs := hsel ⟨i,hlt⟩
        simp [selectionPredicate, prescribedIndex, hlt] at hs
        rw [path_succ, ih hlt.le]
        exact hs
    simpa only [BD_restrict_self] using (hall k le_rfl)

/-- Literal event rectangle; fixed root compatibility is automatic on the
actual zero-length starting tree. -/
theorem BD_path_event_rectangle {k : ℕ} (w : Word (depth k))
    (hroot : restrictWord (T.mono (Nat.zero_le k)) w = T.root) :
    {u : SeedSpace T | path T u k = w} =
      Set.pi (seedCoordinates T w : Set (SeedIndex depth)) (selectionPredicate T w) := by
  classical
  ext u
  change (path T u k = w) ↔
    ∀ i ∈ (seedCoordinates T w : Set (SeedIndex depth)),
      u i ∈ selectionPredicate T w i
  rw [BD_path_event_iff]
  simp only [hroot, true_and]
  constructor
  · intro hu i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (show i ∈ seedCoordinates T w from hi)
    exact hu j
  · intro hu j
    apply hu
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Uniform law on one hit alphabet. -/
noncomputable def seedLaw (i : SeedIndex depth) :
    Measure (Fin (T.choices i.1 i.2)) := by
  letI : Nonempty (Fin (T.choices i.1 i.2)) := ⟨⟨0,T.positive i.1 i.2⟩⟩
  exact (PMF.uniformOfFintype (Fin (T.choices i.1 i.2))).toMeasure

instance seedLaw_isProbability (i : SeedIndex depth) :
    IsProbabilityMeasure (seedLaw T i) := by
  unfold seedLaw
  infer_instance

/-- The finite branching's entire stochastic construction is a product law. -/
noncomputable def seedMeasure : Measure (SeedSpace T) :=
  Measure.infinitePi (seedLaw T)

instance seedMeasure_isProbability : IsProbabilityMeasure (seedMeasure T) := by
  unfold seedMeasure
  infer_instance

noncomputable def selectionCount {k : ℕ} (w : Word (depth k)) (i : SeedIndex depth) : ℕ := by
  classical
  exact (Finset.univ.filter (fun r => r ∈ selectionPredicate T w i)).card

theorem BD_seed_factor_mass {k : ℕ} (w : Word (depth k)) (i : SeedIndex depth) :
    seedLaw T i (selectionPredicate T w i) =
      (selectionCount T w i : ENNReal) / (T.choices i.1 i.2 : ENNReal) := by
  classical
  letI : Nonempty (Fin (T.choices i.1 i.2)) := ⟨⟨0,T.positive i.1 i.2⟩⟩
  unfold seedLaw
  first
  | rw [PMF.toMeasure_uniformOfFintype_apply (selectionPredicate T w i)
      ((Set.toFinite _).measurableSet)]
  | rw [PMF.toMeasure_uniformOfFintype_apply (selectionPredicate T w i)]
  all_goals first | simp [selectionCount, Fintype.card_subtype] | exact (Set.toFinite _).measurableSet

/-- Every path probability is an explicit product of normalized selection
counts. This is precisely the finite flow law once the plan is instantiated
with actual hit pairs. -/
theorem BD_seed_path_mass {k : ℕ} (w : Word (depth k))
    (hroot : restrictWord (T.mono (Nat.zero_le k)) w = T.root) :
    seedMeasure T {u | path T u k = w} =
      ∏ i ∈ seedCoordinates T w,
        (selectionCount T w i : ENNReal) / (T.choices i.1 i.2 : ENNReal) := by
  classical
  rw [BD_path_event_rectangle T w hroot, seedMeasure,
    Measure.infinitePi_pi (seedLaw T) (s := seedCoordinates T w)
      (t := selectionPredicate T w) (by intro i hi; exact (Set.toFinite _).measurableSet)]
  apply Finset.prod_congr rfl
  intro i hi
  exact BD_seed_factor_mass T w i

#print axioms BD_path_restrict
#print axioms BD_path_event_iff
#print axioms BD_path_event_rectangle
#print axioms BD_seed_factor_mass
#print axioms BD_seed_path_mass

end BugeaudDurand.Seed
