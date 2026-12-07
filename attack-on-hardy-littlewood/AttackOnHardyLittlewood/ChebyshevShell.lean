import AttackOnHardyLittlewood.ChebyshevCurvature

/-!
# Orientation decomposition of the Chebyshev distance shell

For a positive gap, the symmetric distance shell is the disjoint union of the
forward relation `j = i + h` and the backward relation `i = j + h`. This file
proves the pointwise and finite-double-sum decomposition, finite Fubini
transposition, and the collapse to twice the forward shell for symmetric
weights. Only the final one-dimensional range reindexing remains.
-/

namespace AttackOnHardyLittlewood

/-- Selector for the oriented relation `j = i + h`. -/
def forwardGapSelector (h i j : Nat) : Nat :=
  if j = i + h then 1 else 0

/-- The natural distance from `i` to `i+h` is exactly `h`. -/
theorem natDistance_self_add (i h : Nat) :
    natDistance i (i + h) = h := by
  unfold natDistance
  omega

/-- The natural distance from `i+h` back to `i` is exactly `h`. -/
theorem natDistance_add_self (i h : Nat) :
    natDistance (i + h) i = h := by
  unfold natDistance
  omega

/-- A positive distance shell has exactly the two expected orientations. -/
theorem natDistance_eq_iff_oriented_gap
    (h i j : Nat) (hh : 0 < h) :
    natDistance i j = h ↔ j = i + h ∨ i = j + h := by
  unfold natDistance
  omega

/-- Pointwise decomposition of the symmetric shell selector. -/
theorem distanceShellSelector_eq_forward_add_backward
    (h i j : Nat) (hh : 0 < h) :
    distanceShellSelector h (natDistance i j) =
      forwardGapSelector h i j + forwardGapSelector h j i := by
  have hiff := natDistance_eq_iff_oriented_gap h i j hh
  by_cases hd : natDistance i j = h
  · rcases hiff.mp hd with hf | hb
    · have hnb : ¬ i = j + h := by omega
      simp [distanceShellSelector, forwardGapSelector, hd, hf, hnb]
    · have hnf : ¬ j = i + h := by omega
      simp [distanceShellSelector, forwardGapSelector, hd, hnf, hb]
  · have hnf : ¬ j = i + h := by
      intro hf
      exact hd (hiff.mpr (Or.inl hf))
    have hnb : ¬ i = j + h := by
      intro hb
      exact hd (hiff.mpr (Or.inr hb))
    simp [distanceShellSelector, forwardGapSelector, hd, hnf, hnb]

/-- Weighted pointwise decomposition of a distance-shell summand. -/
theorem finiteDistanceShellTerm_eq_forward_add_backward
    (h : Nat) (weight : Nat → Nat → Nat) (i j : Nat)
    (hh : 0 < h) :
    finiteDistanceShellTerm h weight i j =
      forwardGapSelector h i j * weight i j +
        forwardGapSelector h j i * weight i j := by
  unfold finiteDistanceShellTerm
  rw [distanceShellSelector_eq_forward_add_backward h i j hh]
  rw [Nat.add_mul]

/-- Finite mass on the oriented relation `j = i + h`. -/
def finiteForwardGapShell
    (N h : Nat) (weight : Nat → Nat → Nat) : Nat :=
  finiteDoubleSum N (fun i j =>
    forwardGapSelector h i j * weight i j)

/-- Finite mass on the opposite orientation `i = j + h`. -/
def finiteBackwardGapShell
    (N h : Nat) (weight : Nat → Nat → Nat) : Nat :=
  finiteDoubleSum N (fun i j =>
    forwardGapSelector h j i * weight i j)

/--
The exact distance shell is the sum of its forward and backward orientations.
-/
theorem finiteDistanceShell_eq_forward_add_backward
    (N h : Nat) (weight : Nat → Nat → Nat) (hh : 0 < h) :
    finiteDistanceShell N h weight =
      finiteForwardGapShell N h weight +
        finiteBackwardGapShell N h weight := by
  unfold finiteDistanceShell finiteForwardGapShell finiteBackwardGapShell
  calc
    finiteDoubleSum N (finiteDistanceShellTerm h weight) =
        finiteDoubleSum N (fun i j =>
          forwardGapSelector h i j * weight i j +
            forwardGapSelector h j i * weight i j) := by
          apply finiteDoubleSum_congr
          intro i j
          exact finiteDistanceShellTerm_eq_forward_add_backward
            h weight i j hh
    _ =
        finiteDoubleSum N (fun i j =>
            forwardGapSelector h i j * weight i j) +
          finiteDoubleSum N (fun i j =>
            forwardGapSelector h j i * weight i j) :=
      finiteDoubleSum_add N
        (fun i j => forwardGapSelector h i j * weight i j)
        (fun i j => forwardGapSelector h j i * weight i j)

/-- Double sum over an arbitrary finite list. -/
def finiteDoubleSumOn
    (xs : List Nat) (f : Nat → Nat → Nat) : Nat :=
  finiteNatSum
    (xs.map (fun i => finiteNatSum (xs.map (fun j => f i j))))

/-- Finite Fubini theorem: transposing a square double sum changes nothing. -/
theorem finiteDoubleSumOn_transpose
    (xs : List Nat) (f : Nat → Nat → Nat) :
    finiteDoubleSumOn xs f =
      finiteDoubleSumOn xs (fun i j => f j i) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      unfold finiteDoubleSumOn at ih ⊢
      simp only [List.map_cons, finiteNatSum]
      simp only [finiteNatSum_map_add]
      omega

/-- Range-specialized finite Fubini theorem for `finiteDoubleSum`. -/
theorem finiteDoubleSum_transpose
    (N : Nat) (f : Nat → Nat → Nat) :
    finiteDoubleSum N f =
      finiteDoubleSum N (fun i j => f j i) := by
  change finiteDoubleSumOn (List.range N) f =
    finiteDoubleSumOn (List.range N) (fun i j => f j i)
  exact finiteDoubleSumOn_transpose (List.range N) f

/-- Backward and forward shells agree for a symmetric weight matrix. -/
theorem finiteBackwardGapShell_eq_forward_of_symmetric
    (N h : Nat) (weight : Nat → Nat → Nat)
    (hSymmetric : ∀ i j, weight i j = weight j i) :
    finiteBackwardGapShell N h weight =
      finiteForwardGapShell N h weight := by
  unfold finiteBackwardGapShell finiteForwardGapShell
  calc
    finiteDoubleSum N (fun i j =>
        forwardGapSelector h j i * weight i j) =
      finiteDoubleSum N (fun i j =>
        forwardGapSelector h i j * weight j i) :=
      finiteDoubleSum_transpose N
        (fun i j => forwardGapSelector h j i * weight i j)
    _ =
      finiteDoubleSum N (fun i j =>
        forwardGapSelector h i j * weight i j) := by
      apply finiteDoubleSum_congr
      intro i j
      rw [hSymmetric j i]

/-- A positive shell is twice its forward orientation for symmetric weights. -/
theorem finiteDistanceShell_eq_two_forward_of_symmetric
    (N h : Nat) (weight : Nat → Nat → Nat) (hh : 0 < h)
    (hSymmetric : ∀ i j, weight i j = weight j i) :
    finiteDistanceShell N h weight =
      2 * finiteForwardGapShell N h weight := by
  rw [finiteDistanceShell_eq_forward_add_backward N h weight hh]
  rw [finiteBackwardGapShell_eq_forward_of_symmetric N h weight hSymmetric]
  omega

/-- Product weights are symmetric, so their shell is twice the forward shell. -/
theorem finiteDistanceShell_product_eq_two_forward
    (N h : Nat) (a : Nat → Nat) (hh : 0 < h) :
    finiteDistanceShell N h (fun i j => a i * a j) =
      2 * finiteForwardGapShell N h (fun i j => a i * a j) :=
  finiteDistanceShell_eq_two_forward_of_symmetric
    N h (fun i j => a i * a j) hh (fun i j => Nat.mul_comm _ _)

/--
For product weights, finite Chebyshev curvature is twice the forward gap shell.
-/
theorem finiteChebyshevEnergy_product_curvature
    (N h : Nat) (a : Nat → Nat) (hh : 0 < h) :
    finiteChebyshevEnergy N (h + 1) (fun i j => a i * a j) +
        finiteChebyshevEnergy N (h - 1) (fun i j => a i * a j) =
      2 * finiteChebyshevEnergy N h (fun i j => a i * a j) +
        2 * finiteForwardGapShell N h (fun i j => a i * a j) := by
  calc
    finiteChebyshevEnergy N (h + 1) (fun i j => a i * a j) +
          finiteChebyshevEnergy N (h - 1) (fun i j => a i * a j) =
        2 * finiteChebyshevEnergy N h (fun i j => a i * a j) +
          finiteDistanceShell N h (fun i j => a i * a j) :=
      finiteChebyshevEnergy_curvature
        N h (fun i j => a i * a j) hh
    _ =
        2 * finiteChebyshevEnergy N h (fun i j => a i * a j) +
          2 * finiteForwardGapShell N h (fun i j => a i * a j) := by
      rw [finiteDistanceShell_product_eq_two_forward N h a hh]

end AttackOnHardyLittlewood
