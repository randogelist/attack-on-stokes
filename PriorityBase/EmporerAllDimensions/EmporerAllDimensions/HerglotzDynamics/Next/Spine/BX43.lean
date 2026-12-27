import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX33
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX38
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! BX43. The equal-length existential operation is specified by intervals
of ranks, without a machine model. Machine closure and completeness are
separate hypotheses of the optimization results, never of the contraction. -/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next

open Filter Topology
open scoped Classical

/-- At length a, the possible values of q+1 are the binary expansion
of k+1 followed by exactly a further bits. This includes a = k = q = 0. -/
def verifierQuery (k q : ℕ) : Prop :=
  ∃ a : ℕ, 2^a ≤ k+1 ∧ k+1 < 2 * 2^a ∧
    (k+1) * 2^a ≤ q+1 ∧ q+1 < (k+2) * 2^a

def verifierOR (R : ℕ → Bool) (k : ℕ) : Bool :=
  if ∃ q, verifierQuery k q ∧ R q = true then true else false

def delayedOR (R : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k+1 => verifierOR R k

def verifierOutput (R : ℕ → Bool) : ℕ → Bool := replicateRanks (delayedOR R)

theorem verifier_query_bound {k q : ℕ} (h : verifierQuery k q) (j : ℕ) :
    q + 2 ≤ Nat.pair (k+1) j := by
  obtain ⟨a, ha, _, _, hq⟩ := h
  have hb : q+1 < (k+2) * (k+1) :=
    hq.trans_le (Nat.mul_le_mul_left (k+2) ha)
  have he : (k+2) * (k+1) = Nat.pair (k+1) 0 := by
    simp [Nat.pair] <;> ring
  rw [he] at hb
  have hm : StrictMono (fun i => Nat.pair (k+1) i) :=
    fun _ _ hlt => Nat.pair_lt_pair_right _ hlt
  exact le_trans (show q + 2 ≤ Nat.pair (k+1) 0 from hb) (hm.monotone (Nat.zero_le j))

private theorem or_mismatch {R S : ℕ → Bool} {k : ℕ}
    (h : verifierOR R k ≠ verifierOR S k) :
    ∃ q, verifierQuery k q ∧ R q ≠ S q := by
  by_contra hn
  have he : ∀ q, verifierQuery k q → R q = S q :=
    fun q hq => Classical.byContradiction fun hd => hn ⟨q, hq, hd⟩
  have hi : (∃ q, verifierQuery k q ∧ R q = true) ↔
      (∃ q, verifierQuery k q ∧ S q = true) := by
    constructor
    · rintro ⟨q, hq, ht⟩
      exact ⟨q, hq, (he q hq).symm.trans ht⟩
    · rintro ⟨q, hq, ht⟩
      exact ⟨q, hq, (he q hq).trans ht⟩
  exact h (by simp only [verifierOR, hi])

theorem verifier_mismatch {R S : ℕ → Bool} {n : ℕ}
    (h : verifierOutput R n ≠ verifierOutput S n) :
    ∃ q, R q ≠ S q ∧ q+2 ≤ n := by
  have hp := Nat.pair_unpair n
  unfold verifierOutput replicateRanks at h
  cases hk : (Nat.unpair n).1 with
  | zero =>
    rw [hk] at h
    exact (h rfl).elim
  | succ k =>
    rw [hk] at hp h
    obtain ⟨q, hq, hd⟩ := or_mismatch (R := R) (S := S) (k := k) h
    exact ⟨q, hd, (verifier_query_bound hq _).trans hp.le⟩

private theorem quarter_decreases {a b : ℕ} (h : a ≤ b) :
    (1/4 : ℝ)^b ≤ (1/4 : ℝ)^a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [pow_succ]
    have hn : (0 : ℝ) ≤ (1/4 : ℝ)^b := by positivity
    linarith

/-- (99) for every pair of records. -/
theorem reading_contraction (R S : ℕ → Bool) :
    |reading (verifierOutput R) - reading (verifierOutput S)| ≤
      (1/2 : ℝ) * |reading R - reading S| := by
  by_cases he : verifierOutput R = verifierOutput S
  · rw [he, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  have ho : ∃ n, verifierOutput R n ≠ verifierOutput S n :=
    not_forall.mp (fun h => he (funext h))
  obtain ⟨q, hd, hq⟩ := verifier_mismatch (Nat.find_spec ho)
  have hi : ∃ u, R u ≠ S u := ⟨q, hd⟩
  have hgap := (reading_gap R S (Nat.find hi)
    (fun _ hl => not_not.mp (Nat.find_min hi hl)) (Nat.find_spec hi)).1
  have hout := (reading_gap (verifierOutput R) (verifierOutput S) (Nat.find ho)
    (fun _ hl => not_not.mp (Nat.find_min ho hl)) (Nat.find_spec ho)).2
  have hle : Nat.find hi + 2 ≤ Nat.find ho :=
    le_trans (add_le_add (Nat.find_min' hi hd) (le_refl 2)) hq
  have hpow := quarter_decreases hle
  rw [pow_add] at hpow
  linarith only [hgap, hout, hpow]

theorem verifier_fixed_iff (R : ℕ → Bool) :
    reading (verifierOutput R) = reading R ↔ R = fun _ => false := by
  have hz : verifierOutput (fun _ => false) = fun _ => false := by
    funext n
    unfold verifierOutput replicateRanks
    cases (Nat.unpair n).1 <;> simp [delayedOR, verifierOR]
  constructor
  · intro h
    have hc := reading_contraction R (fun _ => false)
    rw [h, hz] at hc
    apply reading_injective
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (by linarith only [hc]) (abs_nonneg _)
  · intro h
    rw [h, hz]

/-- Class inputs for a fixed positive verifier. Completeness is expressed
as a reduction property of its ordinary, undelayed existential language.
The successor operation deletes the initial zero of a delayed language. -/
structure VerifierData (A : RankClasses) (R : ℕ → Bool) : Prop where
  test : R ∈ A.P
  project : ∀ S ∈ A.P, delayedOR S ∈ A.N
  successor : ∀ f ∈ A.P, (fun k => f (k+1)) ∈ A.P
  complete : verifierOR R ∈ A.P → A.N ⊆ A.P

theorem verifier_member_iff {A : RankClasses} {R : ℕ → Bool}
    (V : VerifierData A R) : verifierOutput R ∈ A.P ↔ A.P = A.N := by
  constructor
  · intro h
    apply Set.Subset.antisymm A.subset
    apply V.complete
    have hd : delayedOR R ∈ A.P := by
      simpa only [verifierOutput, replicateRanks, Nat.unpair_pair] using
        A.columns _ h 0
    exact V.successor _ hd
  · intro h
    rw [h]
    exact A.diagonal _ (V.project _ V.test)

theorem verifier_preserves_iff {A : RankClasses} {R : ℕ → Bool}
    (V : VerifierData A R) :
    (∀ S ∈ A.P, reading (verifierOutput S) ∈ reading '' A.P) ↔ A.P = A.N := by
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := h R V.test
    apply (verifier_member_iff V).mp
    rw [← reading_injective he]
    exact hf
  · intro he S hS
    refine ⟨verifierOutput S, ?_, rfl⟩
    rw [he]
    exact A.diagonal _ (V.project _ hS)

/- The pointwise lower bound used in BX38 is private there. Reestablish
it here for an arbitrary fixed record, before taking the outer supremum. -/
private theorem rankLevel_bounds (ε f g : ℕ → Bool) (n : ℕ) :
    0 ≤ rankLevel ε f g n ∧ rankLevel ε f g n ≤ 3 := by
  unfold rankLevel rankBit
  split <;> split <;> norm_num

private theorem weight_pos (n : ℕ) : 0 < rankWeight n := by
  unfold rankWeight
  positivity

private theorem weight_sum : Summable rankWeight :=
  summable_geometric_two.mul_right (1 / 2 : ℝ)

private theorem base_nonneg (ε : ℕ → Bool) (n : ℕ) : 0 ≤ rankWeight n * rankBit ε n := by
  apply mul_nonneg (weight_pos n).le
  unfold rankBit
  split <;> norm_num

private theorem base_sum (ε : ℕ → Bool) : Summable (fun n => rankWeight n * rankBit ε n) := by
  apply weight_sum.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (base_nonneg ε n)]
  unfold rankBit
  split
  · rw [mul_one]
  · rw [mul_zero]
    exact (weight_pos n).le

private theorem term_bound (ε f g : ℕ → Bool) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ‖rankTerm ε p f g n‖ ≤ rankWeight n * (3 : ℝ) ^ p := by
  obtain ⟨hl, hu⟩ := rankLevel_bounds ε f g n
  have hn := (weight_pos n).le
  rw [rankTerm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (Real.rpow_nonneg hl p))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl hu hp.le) hn

private theorem diagonal_term (ε f : ℕ → Bool) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    rankTerm ε p f f n = rankWeight n * rankBit ε n := by
  rw [rankTerm, rankLevel, if_pos rfl, add_zero]
  unfold rankBit
  split
  · rw [Real.one_rpow]
  · rw [Real.zero_rpow hp.ne']

private theorem finiteCost_lower (ε f g : ℕ → Bool) {p : ℝ} (hp : 0 < p) :
    (baseMass ε) ^ p⁻¹ ≤ finiteCost ε p f g := by
  have hs : Summable (rankTerm ε p f g) :=
    (weight_sum.mul_right ((3 : ℝ) ^ p)).of_norm_bounded (term_bound ε f g hp)
  unfold finiteCost
  refine Real.rpow_le_rpow (baseMass_nonneg ε) ?_ (inv_pos.mpr hp).le
  refine (base_sum ε).tsum_le_tsum ?_ hs
  intro n
  rw [← diagonal_term ε f hp n]
  unfold rankTerm
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos n).le
  refine Real.rpow_le_rpow (rankLevel_bounds ε f f n).1 ?_ hp.le
  unfold rankLevel
  rw [if_pos rfl, add_zero]
  apply le_add_of_nonneg_right
  split <;> norm_num

theorem verifier_finite_profile (A : RankClasses) (ε R : ℕ → Bool)
    {p : ℝ} (hp : 0 < p) :
    rankInf A (finiteCost ε p) (verifierOutput R) = finiteProfile A ε p := by
  rw [finiteProfile_eq A ε hp]
  let f := verifierOutput R
  have hb : (baseMass ε) ^ p⁻¹ ∈ lowerBounds (finiteCost ε p f '' A.P) := by
    rintro y ⟨g, _, rfl⟩
    exact finiteCost_lower ε f g hp
  refine le_antisymm ?_ (le_csInf (A.pNonempty.image (finiteCost ε p f)) hb)
  apply ge_of_tendsto (rankTable_cost_limit ε f hp)
  have hl : BddBelow (finiteCost ε p f '' A.P) := ⟨_, hb⟩
  exact Eventually.of_forall fun T => csInf_le hl ⟨_, A.tables f T, rfl⟩

theorem uniform_baseline (ε f g : ℕ → Bool) :
    badFlag ε ≤ uniformCost ε f g := by
  have hb : BddAbove (Set.range (rankLevel ε f g)) := by
    refine ⟨3, ?_⟩
    rintro y ⟨n, rfl⟩
    exact (rankLevel_bounds ε f g n).2
  have hl (n : ℕ) : rankLevel ε f g n ≤ uniformCost ε f g :=
    le_csSup hb ⟨n, rfl⟩
  by_cases h : ∃ j, ε j = true
  · rw [badFlag, if_pos h]
    obtain ⟨j, hj⟩ := h
    refine le_trans ?_ (hl (Nat.pair 0 j))
    have ht : ε (Nat.unpair (Nat.pair 0 j)).2 = true := by
      rw [Nat.unpair_pair]
      exact hj
    rw [rankLevel, rankBit, if_pos ht]
    split <;> norm_num
  · rw [badFlag, if_neg h]
    exact (rankLevel_bounds ε f g 0).1.trans (hl 0)

theorem uniform_diagonal (ε f : ℕ → Bool) :
    uniformCost ε f f = badFlag ε := by
  refine le_antisymm ?_ (uniform_baseline ε f f)
  refine csSup_le (Set.range_nonempty (rankLevel ε f f)) ?_
  rintro y ⟨n, rfl⟩
  rw [rankLevel, if_pos rfl, add_zero, rankBit]
  by_cases h : ε (Nat.unpair n).2 = true
  · rw [if_pos h, badFlag, if_pos (show ∃ j, ε j = true from ⟨_, h⟩)]
  · rw [if_neg h, badFlag]
    split <;> norm_num

/-- (100) at infinity. The hard case is BX38 replication applied to the
delayed language. Membership of that language would remove the delay. -/
theorem verifier_uniform_profile {A : RankClasses} {R : ℕ → Bool}
    (V : VerifierData A R) (ε : ℕ → Bool) :
    rankInf A (uniformCost ε) (verifierOutput R) = uniformProfile A ε := by
  rw [uniformProfile_eq]
  by_cases he : A.P = A.N
  · rw [if_pos he, add_zero]
    have hl : IsLeast (uniformCost ε (verifierOutput R) '' A.P) (badFlag ε) := by
      refine ⟨⟨_, (verifier_member_iff V).mpr he, uniform_diagonal _ _⟩, ?_⟩
      rintro y ⟨g, _, rfl⟩
      exact uniform_baseline _ _ _
    exact hl.csInf_eq
  · rw [if_neg he]
    have hn : delayedOR R ∉ A.P :=
      fun h => he (Set.Subset.antisymm A.subset (V.complete (V.successor _ h)))
    have hl : IsLeast (uniformCost ε (verifierOutput R) '' A.P) (badFlag ε + 2) := by
      obtain ⟨g, hg⟩ := A.pNonempty
      refine ⟨⟨g, hg, replicated_uniformCost A ε _ _ hn hg⟩, ?_⟩
      rintro y ⟨g', hg', rfl⟩
      exact (replicated_uniformCost A ε _ _ hn hg').ge
    exact hl.csInf_eq

end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
