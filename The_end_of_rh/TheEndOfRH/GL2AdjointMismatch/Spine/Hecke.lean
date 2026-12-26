import TheEndOfRH.GL2AdjointMismatch.Spine.Local
import TheEndOfRH.GL2AdjointMismatch.Spine.Comparison
import TheEndOfRH.GL2AdjointMismatch.Spine.PrimePowers

/-!
# First powers of the native cuspidal Hecke systems

The two limits are obtained independently with the same comparison lemma.
The Dirichlet route specializes the diagonal averages to logarithms of
Euler products along the real axis. It does not use a window tiling premise.
-/

set_option autoImplicit false
noncomputable section

namespace GL2Mismatch

open GrandRHGL12.Arithmetic Filter
open scoped Topology Classical

universe u

/-- Two represented Hecke systems and one common finite set of omissions. -/
structure Pair (K : Type u) [Field K] [NumberField K] where
  left : CuspTwo K
  right : CuspTwo K
  S : Finset (PrimePlace K)
  left_bad : (representative left).bad ⊆ S
  right_bad : (representative right).bad ⊆ S

variable {K : Type u} [Field K] [NumberField K]

def hecke (π : CuspTwo K) (v : PrimePlace K) : ℂ :=
  eigenvalue (representative π) v

def traceRow (π : CuspTwo K) (S : Finset (PrimePlace K)) (i : Row S) : ℝ :=
  tensorTrace (hecke π i.1.val) (power S i)

theorem traceRow_one (π : CuspTwo K) (S : Finset (PrimePlace K)) (v : Good S) :
    traceRow π S (v, 0) = ‖hecke π v.val‖ ^ 2 :=
  tensorTrace_one _

private theorem first_only {V : Type*} (P : V → Prop) [DecidablePred P]
    (w : V × ℕ → ℝ) :
    (∑' i : V × ℕ, if i.2 = 0 ∧ P i.1 then w i else 0) =
      ∑' v : V, if P v then w (v, 0) else 0 := by
  let e : V → V × ℕ := fun v => (v, 0)
  let f (i : V × ℕ) := if i.2 = 0 ∧ P i.1 then w i else 0
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have hs : Function.support f ⊆ Set.range e := by
    rintro ⟨v, n⟩ h
    change (if n = 0 ∧ P v then w (v, n) else 0) ≠ 0 at h
    have hn : n = 0 := by
      by_contra hn
      exact h (if_neg (fun hp => hn hp.1))
    exact ⟨v, by subst n; rfl⟩
  change (∑' i, f i) = _
  rw [← he.tsum_eq hs]
  apply tsum_congr
  intro v
  simp [f, e]

namespace Pair

variable (D : Pair K)

/-- This predicate compares absolute eigenvalues. Phase differences alone do
not count. -/
def mismatch (v : Good D.S) : Prop :=
  ‖hecke D.left v.val‖ ≠ ‖hecke D.right v.val‖

def degreeOneMismatch (v : Good D.S) : Prop :=
  (q v.val).Prime ∧ D.mismatch v

/-- Exact degree-one harmonic mass in (X, X²], normalized by log 2. -/
def windowMass (X : ℝ) : ℝ :=
  ∑' v : Good D.S, if D.degreeOneMismatch v then
    (if X < (q v.val : ℝ) ∧ (q v.val : ℝ) ≤ X ^ 2 then
      1 / ((q v.val : ℝ) * Real.log 2) else 0) else 0

/-- The full discrepancy set, with the normalization inside the sum. -/
def dirichletMass (s : ℝ) : ℝ :=
  ∑' v : Good D.S, if D.mismatch v then
    1 / ((q v.val : ℝ) ^ s * Real.log (1 / (s - 1))) else 0

/-- The analytical portion still to be supplied for these exact Hecke rows.
Each diagonal law has its own summability and limit, including total mass. -/
structure RankinSelbergInputs : Prop where
  windows : DiagonalLaws atTop (windowWeights D.S)
    (traceRow D.left D.S) (traceRow D.right D.S)
  dirichlet : DiagonalLaws (𝓝[>] (1 : ℝ)) (dirichletWeights D.S)
    (traceRow D.left D.S) (traceRow D.right D.S)

private theorem cover (i : Row D.S)
    (h : traceRow D.left D.S i ≠ traceRow D.right D.S i) :
    (i.2 = 0 ∧ D.degreeOneMismatch i.1) ∨ Discard D.S i := by
  by_cases hb : Discard D.S i
  · exact Or.inr hb
  have hi : i.2 = 0 ∧ (q i.1.val).Prime := Classical.byContradiction hb
  refine Or.inl ⟨hi.1, hi.2, ?_⟩
  intro he
  apply h
  have hi' : i = (i.1, 0) := Prod.ext rfl hi.1
  calc
    traceRow D.left D.S i = ‖hecke D.left i.1.val‖ ^ 2 :=
      (congrArg (traceRow D.left D.S) hi').trans (traceRow_one _ _ _)
    _ = ‖hecke D.right i.1.val‖ ^ 2 := congrArg (fun z : ℝ => z ^ 2) he
    _ = traceRow D.right D.S i :=
      ((congrArg (traceRow D.right D.S) hi').trans (traceRow_one _ _ _)).symm

theorem window_bound (h : DiagonalLaws atTop (windowWeights D.S)
    (traceRow D.left D.S) (traceRow D.right D.S)) :
    (2 : ℝ) / 9 ≤ liminf D.windowMass atTop := by
  have he : D.windowMass = fun X =>
      ∑' i : Row D.S, if i.2 = 0 ∧ D.degreeOneMismatch i.1 then
        windowWeights D.S X i else 0 := by
    funext X
    rw [first_only D.degreeOneMismatch (windowWeights D.S X)]
    simp only [windowMass, windowWeights, win, size, power, Nat.zero_add,
      pow_one, Nat.cast_one, one_mul]
  rw [he]
  exact GL2Mismatch.compare h (Eventually.of_forall (win_nonneg _ _))
    (fun _ => tensor_nonneg _ _) (fun _ => tensor_nonneg _ _)
    (fun i => i.2 = 0 ∧ D.degreeOneMismatch i.1) (Discard D.S)
    D.cover (window_discard D.S)

theorem dirichlet_bound (h : DiagonalLaws (𝓝[>] (1 : ℝ)) (dirichletWeights D.S)
    (traceRow D.left D.S) (traceRow D.right D.S)) :
    (2 : ℝ) / 9 ≤ liminf D.dirichletMass (𝓝[>] (1 : ℝ)) := by
  have he : D.dirichletMass = fun s =>
      ∑' i : Row D.S, if i.2 = 0 ∧ D.mismatch i.1 then
        dirichletWeights D.S s i else 0 := by
    funext s
    rw [first_only D.mismatch (dirichletWeights D.S s)]
    simp only [dirichletMass, dirichletWeights, abel, size, power, Nat.zero_add,
      pow_one, Nat.cast_one, one_mul]
  rw [he]
  refine GL2Mismatch.compare h (abel_nonneg _ _)
    (fun _ => tensor_nonneg _ _) (fun _ => tensor_nonneg _ _)
    (fun i => i.2 = 0 ∧ D.mismatch i.1) (Discard D.S) ?_ (dirichlet_discard D.S)
  intro i hi
  rcases D.cover i hi with hfirst | hb
  · exact Or.inl ⟨hfirst.1, hfirst.2.2⟩
  · exact Or.inr hb

end Pair
end GL2Mismatch
end
