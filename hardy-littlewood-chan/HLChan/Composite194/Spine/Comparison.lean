import HLChan.Composite194.Spine.Pairs

/-!
The two analytic transfers in §50.4 are explicit hypotheses.
Neither transfer is used to establish the arithmetic identities or the
equivalence between the original Chan moment and its square grid.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

/-- The discrepancy is formed before squaring, including on obstructed tuples. -/
def discrepancy (k t B : ℕ) (s : Finset ℕ) : ℝ :=
  squareRaw t B s - sample k t B s

/-- Paper §§47–48, 36 and 38.1. Use case A before any lower-order induction. -/
def WideRecovery : Prop := Wide194 → PairSeed

/-- Paper §§37, 40–44, 46–50. At k=2 the lower-order argument is vacuous.
The conclusion compares the two signed arrays only on the square grid. -/
def SignedComparison : Prop :=
  ∀ k : ℕ, 2 ≤ k → WidePairs → (3 ≤ k → ChanAt (k - 1)) →
    GridAt k (discrepancy k)

/-- At one order, a signed discrepancy estimate suffices in both directions. -/
theorem order_iff_chan {k : ℕ} (hk : 2 ≤ k) (hd : GridAt k (discrepancy k)) :
    IntegerBound (numerator k) (denominator k) ↔ ChanAt k := by
  rw [order_iff_grid hk, ← grid_iff_chan hk]
  constructor
  · intro hs
    refine grid_combine hs hd ?_
    intro t B s _
    unfold discrepancy
    nlinarith only [sq_nonneg (2 * sample k t B s - squareRaw t B s)]
  · intro hr
    refine grid_combine hr hd ?_
    intro t B s _
    unfold discrepancy
    nlinarith only [sq_nonneg (2 * squareRaw t B s - sample k t B s)]

/-- Propagate through the *full* preceding order, including all its widths. -/
theorem chan_of_arith (recover : WideRecovery) (compareRows : SignedComparison)
    (ha : ARITH_194) : CX_CHAN_MS := by
  have hp := wide_of_seed (recover (wide_of_arith ha))
  have allOrders : ∀ i : ℕ, ChanAt (i + 2) := by
    intro i
    induction i with
    | zero =>
      have hd := compareRows 2 le_rfl hp (fun h₃ => False.elim (by omega))
      exact (order_iff_chan le_rfl hd).mp (ha 2 le_rfl)
    | succ i ih =>
      have hk : 2 ≤ i.succ + 2 := by omega
      have hprev : 3 ≤ i.succ + 2 → ChanAt (i.succ + 2 - 1) := by
        intro _
        rw [show i.succ + 2 - 1 = i + 2 by omega]
        exact ih
      exact (order_iff_chan hk (compareRows _ hk hp hprev)).mp (ha _ hk)
  intro k hk
  have h := allOrders (k - 2)
  rw [Nat.sub_add_cancel hk] at h
  exact h

/-- The reverse direction needs no recovery argument. -/
theorem arith_of_chan (compareRows : SignedComparison) (h : CX_CHAN_MS) : ARITH_194 := by
  have hp := widePairs_of_chan (h 2 le_rfl)
  intro k hk
  have hprev : 3 ≤ k → ChanAt (k - 1) := fun h₃ => h (k - 1) (by omega)
  exact (order_iff_chan hk (compareRows k hk hp hprev)).mpr (h k hk)

theorem arith_iff_chan (recover : WideRecovery) (compareRows : SignedComparison) :
    ARITH_194 ↔ CX_CHAN_MS :=
  ⟨chan_of_arith recover compareRows, arith_of_chan compareRows⟩

end MasterPackage.HardyLittlewood.Composite194
