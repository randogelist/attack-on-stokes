import FrontierArchive.Deployment.Main
import FrontierArchive.Deployment.QuantitativeDynamics
import FrontierArchive.Deployment.WitnessBounds

/-
Quantitative superdyadic interface.

The exact anchor convention in the supplied SuperdyadicAnchor.lean is
X (j+1) = 2 ^ X j, with X 0 >= 4, and blocks [X j, X (j+1)).
The predicate below spells out the membership condition of that finite
interval, keeping this extension inside Lean's core toolchain.

The time budget is computed from the finite matrix entries. A trajectory
may leave and re-enter its starting block: the same decreasing potential
controls the whole trajectory, so crossing a boundary never resets it.
-/

namespace CollatzFiniteWitness

def InSuperdyadicBlock (X : Nat → Nat) (j n : Nat) : Prop :=
  X j ≤ n ∧ n < X (j + 1)

/-- The scale family itself is generated from one finite initial value. -/
def towerScale (seed : Nat) : Nat → Nat
  | 0 => seed
  | j + 1 => 2 ^ towerScale seed j

/-- Uniform shortcut time bound for all positive starts below 2^L. -/
def timeBudget {d : Nat} (W : Witness d) (L : Nat) : Nat :=
  2 * envelope W (L + 2) + L

def blockTimeBudget {d : Nat} (W : Witness d) (X : Nat → Nat)
    (j : Nat) : Nat := timeBudget W (X j)

theorem witness_time_bound_below_pow {d : Nat}
    (W : Witness d) (hW : Check W) (L n : Nat)
    (hn : 0 < n) (hbound : n < 2 ^ L) :
    ∃ k : Nat, k ≤ timeBudget W L ∧ iterate T k n = 1 := by
  obtain ⟨b, hb⟩ := exists_binary n hn
  have hpow : binaryValue b < 2 ^ L := by
    rw [hb]
    exact hbound
  have hlen := bitLength_le_of_value_lt_pow b L hpow
  have hword : (closedWord b).length ≤ L + 2 := by
    rw [closedWord_length]
    omega
  have hrank : (toRanking W hW).rank (closedWord b) ≤
      envelope W (L + 2) := by
    change W.evalWord (closedWord b) (fun _ => 0) 0 ≤ envelope W (L + 2)
    exact word_rank_bound_of_length_le W (closedWord b) hword
  obtain ⟨k, hk, hit⟩ :=
    ranking_time_bound_below_pow (toRanking W hW) b L hpow
  refine ⟨k, ?_, ?_⟩
  · unfold timeBudget
    omega
  · simpa only [hb] using hit

theorem index_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      simp only [Nat.pow_succ]
      omega

/-- The tower anchor gives a positive lower boundary at every level. -/
theorem superdyadic_scale_lower (X : Nat → Nat) (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j) :
    ∀ j : Nat, j + 4 ≤ X j := by
  intro j
  induction j with
  | zero => exact hX0
  | succ j ih =>
      have hg := index_lt_two_pow (X j)
      have heq := hrec j
      omega

/-- One accepted witness supplies a computable time bound for every tower block. -/
theorem SUPERDYADIC_BLOCK_TIME_BOUND {d : Nat}
    (W : Witness d) (hW : check W = true)
    (X : Nat → Nat) (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j n : Nat) (hn : InSuperdyadicBlock X j n) :
    ∃ k : Nat, k ≤ blockTimeBudget W X j ∧ iterate T k n = 1 := by
  have hscale := superdyadic_scale_lower X hX0 hrec j
  have hnpos : 0 < n := by
    have hlo := hn.1
    omega
  have hpow : n < 2 ^ X j := by
    have htop := hn.2
    rw [hrec j] at htop
    exact htop
  exact witness_time_bound_below_pow W (check_sound W hW) (X j) n hnpos hpow

/-- Descent below the starting block is bounded even after arbitrary excursions. -/
theorem SUPERDYADIC_BLOCK_DESCENT {d : Nat}
    (W : Witness d) (hW : check W = true)
    (X : Nat → Nat) (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j n : Nat) (hn : InSuperdyadicBlock X j n) :
    ∃ k : Nat, k ≤ blockTimeBudget W X j ∧ iterate T k n < X j := by
  obtain ⟨k, hk, hit⟩ :=
    SUPERDYADIC_BLOCK_TIME_BOUND W hW X hX0 hrec j n hn
  have hscale := superdyadic_scale_lower X hX0 hrec j
  refine ⟨k, hk, ?_⟩
  rw [hit]
  omega

/-- A shortcut step costs at most two ordinary Collatz steps. -/
theorem full_simulates_shortcut_bounded (n : Nat) :
    ∃ k : Nat, k ≤ 2 ∧ iterate C k n = T n := by
  by_cases h : n % 2 = 0
  · refine ⟨1, by decide, ?_⟩
    simp [iterate, C, T, h]
  · have hm : (3 * n + 1) % 2 = 0 := by omega
    refine ⟨2, Nat.le_refl _, ?_⟩
    simp [iterate, C, T, h, hm]

theorem full_simulates_shortcut_iterate_bounded (k n : Nat) :
    ∃ j : Nat, j ≤ 2 * k ∧ iterate C j n = iterate T k n := by
  induction k generalizing n with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ k ih =>
      obtain ⟨a, ha, hea⟩ := full_simulates_shortcut_bounded n
      obtain ⟨b, hb, heb⟩ := ih (T n)
      refine ⟨a + b, ?_, ?_⟩
      · omega
      · calc
          iterate C (a + b) n = iterate C b (iterate C a n) :=
            full_iterate_add C a b n
          _ = iterate T k (T n) := by rw [hea, heb]
          _ = iterate T (Nat.succ k) n := rfl

/-- Uniform finite time bound in the ordinary unshortened Collatz dynamics. -/
theorem SUPERDYADIC_STANDARD_TIME_BOUND {d : Nat}
    (W : Witness d) (hW : check W = true)
    (X : Nat → Nat) (hX0 : 4 ≤ X 0)
    (hrec : ∀ j, X (j + 1) = 2 ^ X j)
    (j n : Nat) (hn : InSuperdyadicBlock X j n) :
    ∃ k : Nat, k ≤ 2 * blockTimeBudget W X j ∧ iterate C k n = 1 := by
  obtain ⟨k, hk, hit⟩ :=
    SUPERDYADIC_BLOCK_TIME_BOUND W hW X hX0 hrec j n hn
  obtain ⟨a, ha, hea⟩ := full_simulates_shortcut_iterate_bounded k n
  refine ⟨a, ?_, hea.trans hit⟩
  omega

/-- The fixed tower starts at four; the only certificate input is W. -/
theorem SUPERDYADIC_CHECKER_SOUND {d : Nat}
    (W : Witness d) (hW : check W = true) :
    ∀ j n : Nat, InSuperdyadicBlock (towerScale 4) j n →
      ∃ k : Nat, k ≤ 2 * blockTimeBudget W (towerScale 4) j ∧
        iterate C k n = 1 := by
  intro j n hn
  exact SUPERDYADIC_STANDARD_TIME_BOUND W hW (towerScale 4)
    (by decide) (fun _ => rfl) j n hn

end CollatzFiniteWitness

#print CollatzFiniteWitness.InSuperdyadicBlock
#print CollatzFiniteWitness.blockTimeBudget
#check CollatzFiniteWitness.SUPERDYADIC_BLOCK_TIME_BOUND
#check CollatzFiniteWitness.SUPERDYADIC_BLOCK_DESCENT
#check CollatzFiniteWitness.SUPERDYADIC_STANDARD_TIME_BOUND
#check CollatzFiniteWitness.SUPERDYADIC_CHECKER_SOUND
#print axioms CollatzFiniteWitness.SUPERDYADIC_BLOCK_TIME_BOUND
#print axioms CollatzFiniteWitness.SUPERDYADIC_BLOCK_DESCENT
#print axioms CollatzFiniteWitness.SUPERDYADIC_STANDARD_TIME_BOUND
#print axioms CollatzFiniteWitness.SUPERDYADIC_CHECKER_SOUND
