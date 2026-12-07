import Lean.Elab.Tactic.Omega

/-!
# Finite Chebyshev curvature identity

This module proves the exact finite algebra behind the Chebyshev-energy rib.
The triangular overlap kernel has a point-mass second difference, and therefore
any finite weighted double sum has curvature equal to its distance shell.

The remaining analytic work is to identify the continuous truncated Chebyshev
energy with this finite kernel sum and to reindex the positive distance shell
as twice the one-sided shifted correlation.
-/

namespace AttackOnHardyLittlewood

/-- Symmetric natural-number distance, written only with truncated subtraction. -/
def natDistance (i j : Nat) : Nat :=
  (i - j) + (j - i)

/-- The triangular interval-overlap kernel `(h - d)_+`. -/
def triangularKernel (h d : Nat) : Nat :=
  h - d

/-- Point selector for the distance shell `d = h`. -/
def distanceShellSelector (h d : Nat) : Nat :=
  if d = h then 1 else 0

/-- The triangular kernel has a point-mass second difference at distance `h`. -/
theorem triangularKernel_curvature
    (h d : Nat) (hh : 0 < h) :
    triangularKernel (h + 1) d + triangularKernel (h - 1) d =
      2 * triangularKernel h d + distanceShellSelector h d := by
  unfold triangularKernel distanceShellSelector
  by_cases hd : d = h
  · subst d
    simp
  · simp [hd]
    omega

/-- Weighted pointwise version of `triangularKernel_curvature`. -/
theorem triangularKernel_curvature_weighted
    (h d weight : Nat) (hh : 0 < h) :
    triangularKernel (h + 1) d * weight +
        triangularKernel (h - 1) d * weight =
      2 * (triangularKernel h d * weight) +
        distanceShellSelector h d * weight := by
  calc
    triangularKernel (h + 1) d * weight +
          triangularKernel (h - 1) d * weight =
        (triangularKernel (h + 1) d + triangularKernel (h - 1) d) * weight := by
          rw [Nat.add_mul]
    _ =
        (2 * triangularKernel h d + distanceShellSelector h d) * weight := by
          rw [triangularKernel_curvature h d hh]
    _ =
        2 * (triangularKernel h d * weight) +
          distanceShellSelector h d * weight := by
          simp [Nat.add_mul, Nat.mul_assoc]

/-- Small recursive natural sum, kept local to the dependency-free package. -/
def finiteNatSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + finiteNatSum xs

/-- Pointwise equality may be summed over any finite list. -/
theorem finiteNatSum_map_congr
    {α : Type} (xs : List α) (f g : α → Nat)
    (hfg : ∀ x, f x = g x) :
    finiteNatSum (xs.map f) = finiteNatSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [finiteNatSum, hfg x, ih]

/-- Finite natural summation distributes over pointwise addition. -/
theorem finiteNatSum_map_add
    {α : Type} (xs : List α) (f g : α → Nat) :
    finiteNatSum (xs.map (fun x => f x + g x)) =
      finiteNatSum (xs.map f) + finiteNatSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [finiteNatSum, ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- A constant natural factor may be pulled through a finite sum. -/
theorem finiteNatSum_map_mul_left
    {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    finiteNatSum (xs.map (fun x => c * f x)) =
      c * finiteNatSum (xs.map f) := by
  induction xs with
  | nil => simp [finiteNatSum]
  | cons x xs ih =>
      simp [finiteNatSum, ih, Nat.mul_add]

/-- Double sum over the square `{0, ..., N-1}²`. -/
def finiteDoubleSum (N : Nat) (f : Nat → Nat → Nat) : Nat :=
  finiteNatSum
    ((List.range N).map (fun i =>
      finiteNatSum ((List.range N).map (fun j => f i j))))

/-- Pointwise equality may be summed over a finite square. -/
theorem finiteDoubleSum_congr
    (N : Nat) (f g : Nat → Nat → Nat)
    (hfg : ∀ i j, f i j = g i j) :
    finiteDoubleSum N f = finiteDoubleSum N g := by
  unfold finiteDoubleSum
  apply finiteNatSum_map_congr
  intro i
  apply finiteNatSum_map_congr
  intro j
  exact hfg i j

/-- Finite double summation distributes over pointwise addition. -/
theorem finiteDoubleSum_add
    (N : Nat) (f g : Nat → Nat → Nat) :
    finiteDoubleSum N (fun i j => f i j + g i j) =
      finiteDoubleSum N f + finiteDoubleSum N g := by
  unfold finiteDoubleSum
  calc
    finiteNatSum
          ((List.range N).map (fun i =>
            finiteNatSum
              ((List.range N).map (fun j => f i j + g i j)))) =
        finiteNatSum
          ((List.range N).map (fun i =>
            finiteNatSum ((List.range N).map (fun j => f i j)) +
              finiteNatSum ((List.range N).map (fun j => g i j)))) := by
          apply finiteNatSum_map_congr
          intro i
          exact finiteNatSum_map_add
            (List.range N) (fun j => f i j) (fun j => g i j)
    _ =
        finiteNatSum
            ((List.range N).map (fun i =>
              finiteNatSum ((List.range N).map (fun j => f i j)))) +
          finiteNatSum
            ((List.range N).map (fun i =>
              finiteNatSum ((List.range N).map (fun j => g i j)))) :=
      finiteNatSum_map_add
        (List.range N)
        (fun i => finiteNatSum ((List.range N).map (fun j => f i j)))
        (fun i => finiteNatSum ((List.range N).map (fun j => g i j)))

/-- A constant natural factor may be pulled through a finite double sum. -/
theorem finiteDoubleSum_mul_left
    (N c : Nat) (f : Nat → Nat → Nat) :
    finiteDoubleSum N (fun i j => c * f i j) =
      c * finiteDoubleSum N f := by
  unfold finiteDoubleSum
  calc
    finiteNatSum
          ((List.range N).map (fun i =>
            finiteNatSum ((List.range N).map (fun j => c * f i j)))) =
        finiteNatSum
          ((List.range N).map (fun i =>
            c * finiteNatSum ((List.range N).map (fun j => f i j)))) := by
          apply finiteNatSum_map_congr
          intro i
          exact finiteNatSum_map_mul_left
            (List.range N) c (fun j => f i j)
    _ =
        c * finiteNatSum
          ((List.range N).map (fun i =>
            finiteNatSum ((List.range N).map (fun j => f i j)))) :=
      finiteNatSum_map_mul_left
        (List.range N) c
        (fun i => finiteNatSum ((List.range N).map (fun j => f i j)))

/-- One weighted summand of the finite triangular-kernel energy. -/
def finiteChebyshevEnergyTerm
    (h : Nat) (weight : Nat → Nat → Nat) (i j : Nat) : Nat :=
  triangularKernel h (natDistance i j) * weight i j

/-- One weighted summand on the exact distance shell `|i-j| = h`. -/
def finiteDistanceShellTerm
    (h : Nat) (weight : Nat → Nat → Nat) (i j : Nat) : Nat :=
  distanceShellSelector h (natDistance i j) * weight i j

/-- Pointwise curvature identity for a weighted pair. -/
theorem finiteChebyshevEnergyTerm_curvature
    (h : Nat) (weight : Nat → Nat → Nat) (i j : Nat)
    (hh : 0 < h) :
    finiteChebyshevEnergyTerm (h + 1) weight i j +
        finiteChebyshevEnergyTerm (h - 1) weight i j =
      2 * finiteChebyshevEnergyTerm h weight i j +
        finiteDistanceShellTerm h weight i j :=
  triangularKernel_curvature_weighted
    h (natDistance i j) (weight i j) hh

/-- Finite triangular-kernel energy on a square cutoff. -/
def finiteChebyshevEnergy
    (N h : Nat) (weight : Nat → Nat → Nat) : Nat :=
  finiteDoubleSum N (finiteChebyshevEnergyTerm h weight)

/-- Weighted mass on the exact distance shell inside the same cutoff. -/
def finiteDistanceShell
    (N h : Nat) (weight : Nat → Nat → Nat) : Nat :=
  finiteDoubleSum N (finiteDistanceShellTerm h weight)

/--
Exact finite Chebyshev-curvature theorem: the second difference of the
triangular-kernel energy is the exact distance shell.
-/
theorem finiteChebyshevEnergy_curvature
    (N h : Nat) (weight : Nat → Nat → Nat) (hh : 0 < h) :
    finiteChebyshevEnergy N (h + 1) weight +
        finiteChebyshevEnergy N (h - 1) weight =
      2 * finiteChebyshevEnergy N h weight +
        finiteDistanceShell N h weight := by
  unfold finiteChebyshevEnergy finiteDistanceShell
  calc
    finiteDoubleSum N (finiteChebyshevEnergyTerm (h + 1) weight) +
          finiteDoubleSum N (finiteChebyshevEnergyTerm (h - 1) weight) =
        finiteDoubleSum N (fun i j =>
          finiteChebyshevEnergyTerm (h + 1) weight i j +
            finiteChebyshevEnergyTerm (h - 1) weight i j) :=
      (finiteDoubleSum_add N
        (finiteChebyshevEnergyTerm (h + 1) weight)
        (finiteChebyshevEnergyTerm (h - 1) weight)).symm
    _ =
        finiteDoubleSum N (fun i j =>
          2 * finiteChebyshevEnergyTerm h weight i j +
            finiteDistanceShellTerm h weight i j) := by
          apply finiteDoubleSum_congr
          intro i j
          exact finiteChebyshevEnergyTerm_curvature h weight i j hh
    _ =
        finiteDoubleSum N (fun i j =>
            2 * finiteChebyshevEnergyTerm h weight i j) +
          finiteDoubleSum N (finiteDistanceShellTerm h weight) :=
      finiteDoubleSum_add N
        (fun i j => 2 * finiteChebyshevEnergyTerm h weight i j)
        (finiteDistanceShellTerm h weight)
    _ =
        2 * finiteDoubleSum N (finiteChebyshevEnergyTerm h weight) +
          finiteDoubleSum N (finiteDistanceShellTerm h weight) := by
      rw [finiteDoubleSum_mul_left]

end AttackOnHardyLittlewood
