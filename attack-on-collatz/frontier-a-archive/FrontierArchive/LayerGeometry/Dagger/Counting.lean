import FrontierArchive.LayerGeometry.Dagger.Partition
import FrontierArchive.LayerGeometry.Dagger.LayerGeometry

/-!
Actual finite counting for the dagger partition.  `layerMass` counts the
moving layers, and `layerError` bounds all remaining depths.  The count
comparison is proved from the arithmetic predecessor localization, rather
than taken as an adapter hypothesis.

SOURCE ONLY: no Lean compiler has been run in this workspace.
-/

open scoped BigOperators

namespace CollatzDagger

noncomputable def count (p : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter p).card

/-- Filter cardinality is independent of the predicate's decision procedure. -/
theorem count_eq_card_filter (p : ℕ → Prop) [DecidablePred p] (X : ℕ) :
    count p X = ((Finset.Icc 1 X).filter p).card := by
  classical
  unfold count
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter]

def Pred (c n : ℕ) : Prop := ∃ k : ℕ, JointCollatz.iter k n = c

noncomputable def predCount (c X : ℕ) : ℕ := count (Pred c) X

noncomputable def failureRoots (R : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 5 R).filter (fun r => J r = 0)

@[simp] theorem mem_failureRoots {r R : ℕ} :
    r ∈ failureRoots R ↔ isFailure r ∧ r ≤ R := by
  classical
  simp only [failureRoots, Finset.mem_filter, Finset.mem_Icc, isFailure]
  tauto

noncomputable def layerCount (r X : ℕ) : ℕ :=
  count (fun n => jiter (currentDepth r X) n = r) X

noncomputable def layerMass (R X : ℕ) : ℕ :=
  ∑ r ∈ failureRoots R, layerCount r X

noncomputable def layerError (R X : ℕ) : ℕ :=
  ∑ r ∈ failureRoots R, smallCut r X

/-- A bounded predicate contained in a finite union is bounded by the sum of
its component counts.  Overlaps only increase the right-hand side. -/
theorem count_le_sum_of_cover (s : Finset ℕ) (p : ℕ → Prop)
    (f : ℕ → ℕ → Prop) (X : ℕ)
    (hcover : ∀ n : ℕ, 1 ≤ n → n ≤ X → p n →
      ∃ r ∈ s, f r n) :
    count p X ≤ ∑ r ∈ s, count (f r) X := by
  classical
  have hsub : ((Finset.Icc 1 X).filter p) ⊆
      s.biUnion (fun r => (Finset.Icc 1 X).filter (f r)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hp⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnX⟩
    rcases hcover n hn1 hnX hp with ⟨r, hrs, hfr⟩
    exact Finset.mem_biUnion.mpr ⟨r, hrs, Finset.mem_filter.mpr ⟨hnI, hfr⟩⟩
  calc
    count p X ≤
        (s.biUnion (fun r => (Finset.Icc 1 X).filter (f r))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ r ∈ s, ((Finset.Icc 1 X).filter (f r)).card := by
      apply Finset.card_biUnion_le
    _ = ∑ r ∈ s, count (f r) X := rfl

theorem count_or_le (p q : ℕ → Prop) (X : ℕ) :
    count (fun n => p n ∨ q n) X ≤ count p X + count q X := by
  classical
  have hsub : ((Finset.Icc 1 X).filter (fun n => p n ∨ q n)) ⊆
      ((Finset.Icc 1 X).filter p) ∪ ((Finset.Icc 1 X).filter q) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hp | hq⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnI, hp⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hnI, hq⟩))
  calc
    count (fun n => p n ∨ q n) X =
        ((Finset.Icc 1 X).filter (fun n => p n ∨ q n)).card :=
      count_eq_card_filter _ X
    _ ≤
        (((Finset.Icc 1 X).filter p) ∪ ((Finset.Icc 1 X).filter q)).card :=
      Finset.card_le_card hsub
    _ ≤ count p X + count q X := by
      rw [count_eq_card_filter p X, count_eq_card_filter q X]
      apply Finset.card_union_le

theorem count_cutoff_le (a X : ℕ) :
    count (fun n => n ≤ a) X ≤ a := by
  classical
  have hsub : ((Finset.Icc 1 X).filter (fun n => n ≤ a)) ⊆
      Finset.Icc 1 a := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hna⟩
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnI).1, hna⟩
  calc
    count (fun n => n ≤ a) X =
        ((Finset.Icc 1 X).filter (fun n => n ≤ a)).card :=
      count_eq_card_filter _ X
    _ ≤ (Finset.Icc 1 a).card :=
      Finset.card_le_card hsub
    _ = a := by simp

/-- Every predecessor of a bad target is in one of finitely many moving
layers, apart from an explicitly bounded lower-depth contribution. -/
theorem predecessor_count_le {c : ℕ} (hc : Bad c)
    {X : ℕ} (hX : c * c ≤ X) :
    predCount c X ≤ layerMass (c * c) X + layerError (c * c) X := by
  classical
  let f : ℕ → ℕ → Prop := fun r n =>
    jiter (currentDepth r X) n = r ∨ n ≤ smallCut r X
  have hcover : ∀ n : ℕ, 1 ≤ n → n ≤ X → Pred c n →
      ∃ r ∈ failureRoots (c * c), f r n := by
    intro n hn1 hnX hpred
    rcases predecessor_localization hc (by omega) hpred with
      ⟨r, hr, hrc, d, hfr⟩
    have hrc' : r ≤ c * c := by simpa only [pow_two] using Nat.le_of_lt hrc
    have hrX : r ≤ X := hrc'.trans hX
    have hb := fibre_band hr hfr
    have hlower : lowerBand r d ≤ n := hb.1
    have hupper : n ≤ upperBand r d := by
      change n ≤ (4 * r) ^ (2 ^ d)
      have hfour := hb.2
      omega
    have hchoice := current_layer_or_small (by have := hr.1; omega)
      hrX hnX hlower hupper
    refine ⟨r, mem_failureRoots.mpr ⟨hr, hrc'⟩, ?_⟩
    rcases hchoice with heq | hsmall
    · exact Or.inl (by simpa only [heq] using hfr.2)
    · exact Or.inr hsmall
  have hfirst := count_le_sum_of_cover (failureRoots (c * c)) (Pred c) f X hcover
  calc
    predCount c X ≤ ∑ r ∈ failureRoots (c * c), count (f r) X := hfirst
    _ ≤ ∑ r ∈ failureRoots (c * c), (layerCount r X + smallCut r X) := by
      apply Finset.sum_le_sum
      intro r hr
      exact (count_or_le (fun n => jiter (currentDepth r X) n = r)
        (fun n => n ≤ smallCut r X) X).trans
        (Nat.add_le_add_left (count_cutoff_le (smallCut r X) X) (layerCount r X))
    _ = layerMass (c * c) X + layerError (c * c) X := by
      simp only [Finset.sum_add_distrib, layerMass, layerError]

/-- The quantified natural-number form of sublinearity. -/
def CountSublinear (f : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → q * f X ≤ X

theorem countSublinear_add {f g : ℕ → ℕ}
    (hf : CountSublinear f) (hg : CountSublinear g) :
    CountSublinear (fun X => f X + g X) := by
  intro q
  rcases hf (2 * q) with ⟨Xf, hf⟩
  rcases hg (2 * q) with ⟨Xg, hg⟩
  refine ⟨max Xf Xg, ?_⟩
  intro X hX
  have h₁ := hf X (le_trans (le_max_left _ _) hX)
  have h₂ := hg X (le_trans (le_max_right _ _) hX)
  nlinarith

theorem countSublinear_sum (s : Finset ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ r ∈ s, CountSublinear (f r)) :
    CountSublinear (fun X => ∑ r ∈ s, f r X) := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty =>
      intro hf q
      exact ⟨0, by intro X hX; simp⟩
  | @insert r s hrs ih =>
      intro hf
      have hr : CountSublinear (f r) := hf r (Finset.mem_insert_self _ _)
      have hs : CountSublinear (fun X => ∑ a ∈ s, f a X) :=
        ih (by intro a ha; exact hf a (Finset.mem_insert_of_mem ha))
      simpa only [Finset.sum_insert hrs] using countSublinear_add hr hs

/-- Finite sums of the actual geometric cutoffs are sublinear. Constants and
thresholds may depend on the finite root bound `R`. -/
theorem layerError_small (R q : ℕ) (hq : 0 < q) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → q * layerError R X ≤ X := by
  have hs : CountSublinear (fun X => ∑ r ∈ failureRoots R, smallCut r X) := by
    apply countSublinear_sum
    intro r hr
    exact smallCut_sublinear (mem_failureRoots.mp hr).1.1
  exact hs q

/-- Collatz eliminates the root family itself; all moving-layer masses vanish. -/
theorem layerMass_eq_zero (hC : JointCollatz.Collatz) (R X : ℕ) :
    layerMass R X = 0 := by
  classical
  unfold layerMass
  apply Finset.sum_eq_zero
  intro r hr
  have hb := failure_bad (mem_failureRoots.mp hr).1
  exact False.elim (hb.2 (hC r hb.1))

end CollatzDagger
