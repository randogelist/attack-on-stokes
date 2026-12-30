import FrontierArchive.Imports

namespace CollatzFrontierAEquivalence

open Filter

abbrev Mass := ENNReal

/--
The frozen operator-interchange FRONTIER A, written exactly with
`a_k(X)` and the supremum over restart depth `k`.
-/
def FrontierA (a : ℕ → ℕ → Mass) : Prop :=
  Filter.liminf (fun X => ⨆ k, a X k) Filter.atTop ≤
    ⨆ k, Filter.liminf (fun X => a X k) Filter.atTop

/--
Exact restart identity: the total bad logarithmic mass at cutoff `X`
is the supremum of the absorbed failure masses over all restart depths.
-/
def RestartSupremumIdentity
    (a : ℕ → ℕ → Mass) (badMass : ℕ → Mass) : Prop :=
  ∀ X, (⨆ k, a X k) = badMass X

/--
The retained Tao fixed-depth input at the precise liminf strength needed
by FRONTIER A.
-/
def FixedDepthZero (a : ℕ → ℕ → Mass) : Prop :=
  ∀ k, Filter.liminf (fun X => a X k) Filter.atTop = 0

/--
The Mazur closure interface after the project's partial-summation bridge:
if Collatz fails, the bad logarithmic mass has strictly positive liminf.
-/
def MazurBadMassRigidity
    (Collatz : Prop) (badMass : ℕ → Mass) : Prop :=
  ¬ Collatz → 0 < Filter.liminf badMass Filter.atTop

/--
Structural identification of Collatz with zero bad mass at every cutoff.
For the project instantiation, `badMass X = μ_X(B)`.
-/
def CollatzIffZeroBadMass
    (Collatz : Prop) (badMass : ℕ → Mass) : Prop :=
  Collatz ↔ ∀ X, badMass X = 0

/-- Fixed-depth zero collapses the right side of FRONTIER A to zero. -/
theorem frontierA_rhs_eq_zero
    {a : ℕ → ℕ → Mass}
    (hTao : FixedDepthZero a) :
    (⨆ k, Filter.liminf (fun X => a X k) Filter.atTop) = 0 := by
  apply le_antisymm
  · refine iSup_le ?_
    intro k
    exact le_of_eq (hTao k)
  · exact bot_le

/--
Under the exact restart identity and the Tao fixed-depth input,
FRONTIER A is exactly vanishing liminf of the bad mass.
-/
theorem frontierA_iff_badMass_liminf_zero
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (hRestart : RestartSupremumIdentity a badMass)
    (hTao : FixedDepthZero a) :
    FrontierA a ↔ Filter.liminf badMass Filter.atTop = 0 := by
  have hfun : (fun X => ⨆ k, a X k) = badMass := by
    funext X
    exact hRestart X
  have hRhsZero :
      (⨆ k, Filter.liminf (fun X => a X k) Filter.atTop) = 0 :=
    frontierA_rhs_eq_zero hTao
  constructor
  · intro hA
    unfold FrontierA at hA
    rw [hfun, hRhsZero] at hA
    exact bot_unique hA
  · intro hZero
    unfold FrontierA
    rw [hfun, hZero, hRhsZero]

/-- Collatz forces FRONTIER A using only the restart identity and zero bad mass. -/
theorem collatz_implies_frontierA
    {Collatz : Prop}
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (hRestart : RestartSupremumIdentity a badMass)
    (hCollatzMass : CollatzIffZeroBadMass Collatz badMass)
    (hCollatz : Collatz) :
    FrontierA a := by
  have hMassZero : ∀ X, badMass X = 0 := hCollatzMass.mp hCollatz
  have hfun : (fun X => ⨆ k, a X k) = (fun _ : ℕ => (0 : Mass)) := by
    funext X
    calc
      (⨆ k, a X k) = badMass X := hRestart X
      _ = 0 := hMassZero X
  unfold FrontierA
  rw [hfun]
  simp

/--
FRONTIER A forces Collatz once the retained Tao and Mazur interfaces are supplied.
-/
theorem frontierA_implies_collatz
    {Collatz : Prop}
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (hRestart : RestartSupremumIdentity a badMass)
    (hTao : FixedDepthZero a)
    (hMazur : MazurBadMassRigidity Collatz badMass)
    (hA : FrontierA a) :
    Collatz := by
  by_contra hNotCollatz
  have hPositive : 0 < Filter.liminf badMass Filter.atTop :=
    hMazur hNotCollatz
  have hZero : Filter.liminf badMass Filter.atTop = 0 :=
    (frontierA_iff_badMass_liminf_zero hRestart hTao).mp hA
  rw [hZero] at hPositive
  exact (lt_irrefl 0) hPositive

/--
Current-project closure theorem:
with the restart identity, Tao fixed-depth zero, Mazur bad-mass rigidity,
and the structural zero-mass characterization, Collatz is equivalent to
FRONTIER A.
-/
theorem collatz_iff_frontierA
    {Collatz : Prop}
    {a : ℕ → ℕ → Mass}
    {badMass : ℕ → Mass}
    (hRestart : RestartSupremumIdentity a badMass)
    (hTao : FixedDepthZero a)
    (hMazur : MazurBadMassRigidity Collatz badMass)
    (hCollatzMass : CollatzIffZeroBadMass Collatz badMass) :
    Collatz ↔ FrontierA a := by
  constructor
  · exact collatz_implies_frontierA hRestart hCollatzMass
  · exact frontierA_implies_collatz hRestart hTao hMazur

end CollatzFrontierAEquivalence
