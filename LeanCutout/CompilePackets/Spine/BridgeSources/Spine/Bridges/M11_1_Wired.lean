import Spine.Bridges.M11_1
import IsingCriticality.FinitePartition
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

namespace AttackOnStokes.Bridges.M11_1

open IsingCriticality Set
open scoped BigOperators

noncomputable section

abbrev Vertex (d R : ℕ) := BoxVertex d (2 * R + 1)

def center (d R : ℕ) : Vertex d R := fun _ => ⟨R, by omega⟩

def boundary {d R : ℕ} (x : Vertex d R) : Prop :=
  ∃ i : Fin d, (x i).val = 0 ∨ (x i).val = 2 * R

/-- Identify the boundary vertices before taking the components of the open bonds. -/
def wiredStep {d R : ℕ} (A : Finset (Vertex d R × Vertex d R)) (x y : Vertex d R) : Prop :=
  (x, y) ∈ A ∨ boundary x ∧ boundary y

def connected {d R : ℕ} (A : Finset (Vertex d R × Vertex d R)) : Prop :=
  ∃ x, boundary x ∧ Relation.EqvGen (wiredStep A) (center d R) x

def clusters {d R : ℕ} (A : Finset (Vertex d R × Vertex d R)) : ℕ :=
  Nat.card (Quotient (Relation.EqvGen.setoid (wiredStep A)))

private theorem empty_disconnected {d R : ℕ} (hR : 1 ≤ R) :
    ¬ connected (d := d) (R := R) ∅ := by
  rintro ⟨x, hx, h⟩
  have invariant {v w : Vertex d R} (e : Relation.EqvGen (wiredStep ∅) v w) :
      boundary v ↔ boundary w := by
    induction e with
    | rel v w h =>
      rcases h with ha | ⟨hv, hw⟩
      · exact (Finset.notMem_empty _ ha).elim
      · exact ⟨fun _ => hw, fun _ => hv⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  obtain ⟨i, hi⟩ := (invariant h).mpr hx
  simp only [center] at hi
  omega

private theorem full_connected {d R : ℕ} (hd : 2 ≤ d) :
    connected (R := R) (boxEdges d (2 * R + 1)) := by
  let i : Fin d := ⟨0, by omega⟩
  let axis (k : ℕ) : Vertex d R := fun j =>
    if j = i then ⟨min k R, by omega⟩ else ⟨R, by omega⟩
  let E := boxEdges d (2 * R + 1)
  have path (k : ℕ) (hk : k ≤ R) : Relation.EqvGen (wiredStep E) (axis 0) (axis k) := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      apply Relation.EqvGen.trans _ _ _ (ih (by omega))
      apply Relation.EqvGen.rel
      left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, i, ?_, ?_⟩
      · simp [axis, min_eq_left hk, min_eq_left (show k ≤ R by omega)]
      · intro j hj
        simp [axis, hj]
  have hc : axis R = center d R := by funext j; simp [axis, center]
  refine ⟨axis 0, ⟨i, Or.inl (by simp [axis])⟩, ?_⟩
  rw [← hc]
  exact Relation.EqvGen.symm _ _ (path R le_rfl)

section Sums

variable {V : Type*} [DecidableEq V]
variable (E : Finset (V × V)) (k : Finset (V × V) → ℕ) (event : Finset (V × V) → Prop)
variable (q p : ℝ)

/-- The random-cluster edge law before normalizing by its partition sum. -/
def weight (A : Finset (V × V)) : ℝ := p ^ A.card * (1-p) ^ (E \ A).card * q ^ k A

def partitionSum : ℝ := ∑ A ∈ E.powerset, weight E k q p A

def connectionSum : ℝ := by
  classical
  exact ∑ A ∈ E.powerset, if event A then weight E k q p A else 0

private theorem partition_pos (hq : 0 < q) (hp : p ∈ Icc (0:ℝ) 1) :
    0 < partitionSum E k q p := by
  classical
  have h0 := hp.1
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  apply Finset.sum_pos'
  · intro A _
    unfold weight
    positivity
  · rcases hp.2.lt_or_eq with h | rfl
    · refine ⟨∅, by simp, ?_⟩
      have hh := sub_pos.mpr h
      simp only [weight, Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty]
      positivity
    · refine ⟨E, by simp, ?_⟩
      simpa [weight] using (pow_pos hq (k E))

private theorem sum_endpoints (h0 : ¬ event ∅) (h1 : event E) :
    connectionSum E k event q 0 = 0 ∧ connectionSum E k event q 1 = partitionSum E k q 1 := by
  classical
  constructor
  · apply Finset.sum_eq_zero
    intro A _
    by_cases hem : A = ∅
    · simp [hem, h0]
    · have hcard : A.card ≠ 0 := by simpa using hem
      simp [weight, hcard]
  · apply Finset.sum_congr rfl
    intro A hA
    by_cases hfull : A = E
    · simp [hfull, h1]
    · have hs : A ⊆ E := Finset.mem_powerset.mp hA
      have hd : (E \ A).card ≠ 0 := by
        intro he
        exact hfull (Finset.Subset.antisymm hs
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp he)))
      simp [weight, hd]

end Sums

def wiredContext (d R : ℕ) (q : ℝ) : Context where
  dimension := d
  radius := R
  clusterWeight := q
  connection := connectionSum (boxEdges d (2*R+1)) (clusters (R := R)) connected q
  partition := partitionSum (boxEdges d (2*R+1)) (clusters (R := R)) q

theorem wired_conclusion {d R : ℕ} {q : ℝ} (hd : 2 ≤ d) (hR : 1 ≤ R) (hq : 1 ≤ q) :
    conclusion (wiredContext d R q) := by
  classical
  let ctx := wiredContext d R q
  have hq' : 0 < q := by linarith
  have hz (p : ℝ) (hp : p ∈ Icc 0 1) : 0 < ctx.partition p := partition_pos _ _ _ _ hq' hp
  have cZ : Continuous ctx.partition := by
    change Continuous (fun p => ∑ A ∈ (boxEdges d (2*R+1)).powerset, weight _ (clusters (R := R)) q p A)
    apply continuous_finsetSum
    intro A _
    unfold weight
    fun_prop
  have cC : Continuous ctx.connection := by
    dsimp [ctx, wiredContext, connectionSum]
    apply continuous_finsetSum
    intro A _
    split_ifs
    · unfold weight
      fun_prop
    · exact continuous_const
  have cont := cC.continuousOn.div cZ.continuousOn (fun p hp => (hz p hp).ne')
  refine ⟨⟨cont, hz⟩, ?_⟩
  intro _ _ _
  obtain ⟨e0,e1⟩ := sum_endpoints _ (clusters (R := R)) connected q (empty_disconnected hR)
    (full_connected hd)
  change ctx.connection 0 = 0 at e0
  change ctx.connection 1 = ctx.partition 1 at e1
  let f (p : ℝ) := ctx.connection p / ctx.partition p
  have f0 : f 0 = 0 := by simp [f,e0]
  have f1 : f 1 = 1 := by dsimp [f]; rw [e1, div_self (hz 1 (by simp)).ne']
  have hr : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  let a := 1 / ((R:ℝ) + 1)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by dsimp [a]; apply (div_lt_one (by positivity)).mpr; linarith
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) (f := f)
    cont (show a ∈ Icc (f 0) (f 1) by rw [f0,f1]; exact ⟨ha0.le,ha1.le⟩)
  have h0 : p ≠ 0 := by rintro rfl; rw [f0] at he; linarith
  have h1 : p ≠ 1 := by rintro rfl; rw [f1] at he; linarith
  refine ⟨p, ⟨lt_of_le_of_ne hp.1 h0.symm, lt_of_le_of_ne hp.2 h1⟩, ?_⟩
  change ctx.connection p / ctx.partition p = 1 / ((R:ℝ)+1) at he
  change ((R:ℝ)+1) * ctx.connection p = ctx.partition p
  field_simp [(hz p hp).ne', show (R:ℝ)+1 ≠ 0 by positivity] at he
  linarith

#print axioms wired_conclusion

end
end AttackOnStokes.Bridges.M11_1
