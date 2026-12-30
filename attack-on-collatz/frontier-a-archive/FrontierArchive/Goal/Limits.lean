import FrontierArchive.Goal.FrontierA

/-!
The real sequential liminf is written explicitly as the supremum of the
infima of its nonempty tails. This avoids depending on an uninspected
`Filter.liminf` API. For functions with values in [0,1], the construction
is exactly the usual real liminf and is equivalent to the cofinal epsilon
predicate used in FrontierA.lean.

The final interchange equivalences reformulate the frozen research goal.
They do not prove it for an actual Syracuse transport array.
-/

namespace FrontierA

/-- Values on the nonempty tail beginning at N. -/
def sequentialTailValues (f : ℕ → ℝ) (N : ℕ) : Set ℝ :=
  Set.range (fun X : {X : ℕ // N ≤ X} => f X.val)

/-- Infimum of the real values on one tail. -/
noncomputable def sequentialTailInf (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  sInf (sequentialTailValues f N)

/-- The standard sup-of-tail-infima definition of sequential liminf. -/
noncomputable def sequentialLiminf (f : ℕ → ℝ) : ℝ :=
  ⨆ N : ℕ, sequentialTailInf f N

private theorem tail_values_nonempty (f : ℕ → ℝ) (N : ℕ) :
    (sequentialTailValues f N).Nonempty := by
  refine ⟨f N, ?_⟩
  exact ⟨⟨N, le_rfl⟩, rfl⟩

private theorem tail_values_bdd_below (f : ℕ → ℝ)
    (hNonneg : ∀ X, 0 ≤ f X) (N : ℕ) :
    BddBelow (sequentialTailValues f N) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨X, rfl⟩
  exact hNonneg X.val

theorem sequentialTailInf_nonneg (f : ℕ → ℝ)
    (hNonneg : ∀ X, 0 ≤ f X) (N : ℕ) :
    0 ≤ sequentialTailInf f N := by
  apply le_csInf (tail_values_nonempty f N)
  rintro _ ⟨X, rfl⟩
  exact hNonneg X.val

theorem sequentialTailInf_le_value (f : ℕ → ℝ)
    (hNonneg : ∀ X, 0 ≤ f X) (N X : ℕ) (hNX : N ≤ X) :
    sequentialTailInf f N ≤ f X := by
  apply csInf_le (tail_values_bdd_below f hNonneg N)
  exact ⟨⟨X, hNX⟩, rfl⟩

private theorem tail_infima_bdd_above (f : ℕ → ℝ)
    (hNonneg : ∀ X, 0 ≤ f X) (hUpper : ∀ X, f X ≤ 1) :
    BddAbove (Set.range (sequentialTailInf f)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact (sequentialTailInf_le_value f hNonneg N N le_rfl).trans (hUpper N)

theorem sequentialTailInf_le_liminf (f : ℕ → ℝ)
    (hNonneg : ∀ X, 0 ≤ f X) (hUpper : ∀ X, f X ≤ 1) (N : ℕ) :
    sequentialTailInf f N ≤ sequentialLiminf f := by
  exact le_ciSup (tail_infima_bdd_above f hNonneg hUpper) N

theorem sequentialLiminf_nonneg (f : ℕ → ℝ)
    (hNonneg : ∀ X, 0 ≤ f X) (hUpper : ∀ X, f X ≤ 1) :
    0 ≤ sequentialLiminf f := by
  exact (sequentialTailInf_nonneg f hNonneg 0).trans
    (sequentialTailInf_le_liminf f hNonneg hUpper 0)

theorem sequentialLiminf_le_one (f : ℕ → ℝ)
    (hNonneg : ∀ X, 0 ≤ f X) (hUpper : ∀ X, f X ≤ 1) :
    sequentialLiminf f ≤ 1 := by
  apply ciSup_le
  intro N
  exact (sequentialTailInf_le_value f hNonneg N N le_rfl).trans (hUpper N)

/-- For a [0,1]-valued real sequence, cofinally small values are exactly
liminf zero. Both directions are proved; no interchange is assumed. -/
theorem cofinal_epsilon_iff_liminf_zero (f : ℕ → ℝ)
    (hNonneg : ∀ X, 0 ≤ f X) (hUpper : ∀ X, f X ≤ 1) :
    CofinalEpsilonZero f ↔ sequentialLiminf f = 0 := by
  classical
  constructor
  · intro hSmall
    apply le_antisymm
    · apply ciSup_le
      intro N
      by_contra hNot
      have hPositive : 0 < sequentialTailInf f N := lt_of_not_ge hNot
      obtain ⟨X, hNX, hX⟩ := hSmall (sequentialTailInf f N) hPositive N
      exact (not_lt_of_ge (sequentialTailInf_le_value f hNonneg N X hNX)) hX
    · exact sequentialLiminf_nonneg f hNonneg hUpper
  · intro hZero ε hε N
    by_contra hNoSmall
    have hLower : ε ≤ sequentialTailInf f N := by
      apply le_csInf (tail_values_nonempty f N)
      rintro _ ⟨X, rfl⟩
      by_contra hNot
      exact hNoSmall ⟨X.val, X.property, lt_of_not_ge hNot⟩
    have hContradiction : ε ≤ 0 := by
      have h := hLower.trans (sequentialTailInf_le_liminf f hNonneg hUpper N)
      simpa only [hZero] using h
    exact (not_le_of_gt hε) hContradiction

/-- The frozen operator-interchange goal, using the literal real
sup-of-tail-infima definition above. This definition supplies no proof. -/
def LiminfInterchangeGoal (a : ℕ → ℕ → ℝ) : Prop :=
  sequentialLiminf (envelope a) ≤ ⨆ k : ℕ, sequentialLiminf (a k)

private theorem bounded_mass_envelope (a : ℕ → ℕ → ℝ)
    (hNonneg : ∀ k X, 0 ≤ a k X) (hUpper : ∀ k X, a k X ≤ 1) :
    ∀ X, 0 ≤ envelope a X ∧ envelope a X ≤ 1 := by
  intro X
  have hBdd : BddAbove (Set.range (fun k => a k X)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hUpper k X
  constructor
  · exact (hNonneg 0 X).trans (le_ciSup hBdd 0)
  · exact ciSup_le (fun k => hUpper k X)

private theorem supremum_fixed_liminf_zero (a : ℕ → ℕ → ℝ)
    (hFixed : ∀ k, sequentialLiminf (a k) = 0) :
    (⨆ k : ℕ, sequentialLiminf (a k)) = 0 := by
  have hBdd : BddAbove (Set.range (fun k => sequentialLiminf (a k))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact le_of_eq (hFixed k)
  apply le_antisymm
  · exact ciSup_le (fun k => le_of_eq (hFixed k))
  · calc
      0 = sequentialLiminf (a 0) := (hFixed 0).symm
      _ ≤ ⨆ k : ℕ, sequentialLiminf (a k) := le_ciSup hBdd 0

/-- Under the retained fixed-depth input, the frozen inequality is exactly
liminf zero for the all-depth envelope. This is a goal equivalence. -/
theorem liminf_interchange_iff_envelope_liminf_zero (a : ℕ → ℕ → ℝ)
    (hNonneg : ∀ k X, 0 ≤ a k X) (hUpper : ∀ k X, a k X ≤ 1)
    (hFixed : ∀ k, sequentialLiminf (a k) = 0) :
    LiminfInterchangeGoal a ↔ sequentialLiminf (envelope a) = 0 := by
  have hBounds := bounded_mass_envelope a hNonneg hUpper
  have hRight := supremum_fixed_liminf_zero a hFixed
  constructor
  · intro hGoal
    apply le_antisymm
    · calc
        sequentialLiminf (envelope a)
            ≤ ⨆ k : ℕ, sequentialLiminf (a k) := hGoal
        _ = 0 := hRight
    · exact sequentialLiminf_nonneg (envelope a)
        (fun X => (hBounds X).1) (fun X => (hBounds X).2)
  · intro hZero
    change sequentialLiminf (envelope a) ≤ ⨆ k : ℕ, sequentialLiminf (a k)
    calc
      sequentialLiminf (envelope a) = 0 := hZero
      _ ≤ 0 := le_rfl
      _ = ⨆ k : ℕ, sequentialLiminf (a k) := hRight.symm

/-- Connects the literal liminf goal to the exact epsilon goal proved
conditionally from tail certificates in FrontierA.lean. -/
theorem liminf_interchange_iff_cofinal_epsilon (a : ℕ → ℕ → ℝ)
    (hNonneg : ∀ k X, 0 ≤ a k X) (hUpper : ∀ k X, a k X ≤ 1)
    (hFixed : ∀ k, sequentialLiminf (a k) = 0) :
    LiminfInterchangeGoal a ↔ CofinalEpsilonZero (envelope a) := by
  have hBounds := bounded_mass_envelope a hNonneg hUpper
  exact (liminf_interchange_iff_envelope_liminf_zero a hNonneg hUpper hFixed).trans
    (cofinal_epsilon_iff_liminf_zero (envelope a)
      (fun X => (hBounds X).1) (fun X => (hBounds X).2)).symm

/-- The fixed-depth liminf-zero input has its exact epsilon formulation. -/
theorem fixed_liminf_zero_iff_fixed_cofinal_epsilon (a : ℕ → ℕ → ℝ)
    (hNonneg : ∀ k X, 0 ≤ a k X) (hUpper : ∀ k X, a k X ≤ 1) :
    (∀ k, sequentialLiminf (a k) = 0) ↔
      (∀ k, CofinalEpsilonZero (a k)) := by
  constructor
  · intro h k
    exact (cofinal_epsilon_iff_liminf_zero (a k) (hNonneg k) (hUpper k)).2 (h k)
  · intro h k
    exact (cofinal_epsilon_iff_liminf_zero (a k) (hNonneg k) (hUpper k)).1 (h k)

end FrontierA
