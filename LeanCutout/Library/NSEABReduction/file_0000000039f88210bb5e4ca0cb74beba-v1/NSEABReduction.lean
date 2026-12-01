import MethbokeAddon.R3Ehrenfest.Contracts
import MethbokeAddon.EhrenfestObstruction.Definitions
import MethbokeAddon.WeakFouriermanB.WeakFouriermanB

/-!
# Unforced NSE-A and NSE-B at a fixed positive viscosity

Candidate module for the `Material` Lake project at Methboke commit
`fb78468d9a9e3b6586b06b3461d485a4127a37e3`, Lean v4.33.0.

`equivalence_iff_obstruction_transfer` uses the repository's literal global
solution contracts and its physical periodic continuation theorem.
`equivalence_iff_tower_transfer_of_criterion` additionally takes the explicit
expanding-box criterion. Neither theorem supplies counterexample transfer.
-/

set_option autoImplicit false

namespace MethbokeAddon.NSEABReduction

open SingularClosure WeakFouriermanB
open scoped ENNReal

/-- Absence of a whole-space global smooth solution for one actual datum. -/
def WholeSpaceObstruction (ν : ℝ) : Prop :=
  ∃ a : R3Ehrenfest.SmoothDatum,
    ¬ ∃ (u : Velocity) (p : Pressure), R3Ehrenfest.GlobalSmoothNSE ν a u p

/-- Both failures concern the same periodic trajectory and its own finite endpoint. -/
def PeriodicObstruction (ν : ℝ) : Prop :=
  ∃ (b : Field) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞),
    SmoothSigmaZero b ∧ MaximalClassicalFront ν b u p τ ∧ τ < ⊤ ∧
    (∀ K : ℕ, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < τ ∧ (K : ℝ) < physicalH1Square (u t)) ∧
    ¬ MaximalFourierBudgetFinite u τ τ.toReal

theorem not_NSE_A_iff_obstruction (ν : ℝ) :
    (¬ R3Ehrenfest.NSE_A ν) ↔ WholeSpaceObstruction ν := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    intro a
    by_contra hbad
    exact hnone ⟨a, hbad⟩
  · rintro ⟨a, hbad⟩ hall
    exact hbad (hall a)

theorem finite_front_exceeds_every_H1_bound
    {ν : ℝ} {b : Field} {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (hν : 0 < ν) (front : MaximalClassicalFront ν b u p τ) (hτ : τ < ⊤) :
    ∀ K : ℕ, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < τ ∧ (K : ℝ) < physicalH1Square (u t) := by
  classical
  intro K
  by_contra hnone
  apply hτ.ne
  apply maximal_classical_lifetime_eq_top_of_uniform_H1 ν (K : ℝ) b u p τ hν front
  intro t ht hlt
  exact le_of_not_gt (fun hgt => hnone ⟨t, ht, hlt, hgt⟩)

theorem finite_front_fails_endpoint_budget
    {ν : ℝ} {b : Field} {u : Velocity} {p : Pressure} {τ : ℝ≥0∞}
    (hν : 0 < ν) (front : MaximalClassicalFront ν b u p τ) (hτ : τ < ⊤) :
    ¬ MaximalFourierBudgetFinite u τ τ.toReal := by
  intro hbudget
  have hstrict := maximal_classical_lifetime_strictly_exceeds_cutoff
    ν τ.toReal b u p τ hν front hbudget
  rw [ENNReal.ofReal_toReal hτ.ne] at hstrict
  exact (lt_irrefl τ) hstrict

theorem not_NSE_B_iff_obstruction (ν : ℝ) (hν : 0 < ν) :
    (¬ EhrenfestObstruction.NSE_B ν) ↔ PeriodicObstruction ν := by
  classical
  constructor
  · intro h
    by_contra hnone
    apply h
    intro b hb
    obtain ⟨τ, u, p, front⟩ := smooth_datum_maximal_classical_front_exists ν hν b hb
    by_cases htop : τ = ⊤
    · obtain ⟨_, U, P, hglobal, _⟩ :=
        maximal_classical_front_global_of_strict_cutoff ν b u p τ hν front (by
          rw [htop]
          exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
      exact ⟨U, P, hglobal⟩
    · have hfinite : τ < ⊤ := lt_top_iff_ne_top.mpr htop
      exact False.elim (hnone ⟨b, u, p, τ, hb, front, hfinite,
        finite_front_exceeds_every_H1_bound hν front hfinite,
        finite_front_fails_endpoint_budget hν front hfinite⟩)
  · rintro ⟨b, u, p, τ, hb, front, hfinite, _⟩ hall
    obtain ⟨U, P, hglobal⟩ := hall b hb
    obtain ⟨S, _, hafter, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hfinite
    have hS : 0 < S := ENNReal.ofReal_pos.mp (front.lifetime_pos.trans hafter)
    exact (not_le_of_gt hafter) (front.no_extension S U P hS
      (global_smooth_to_initial_front ν S b U P hglobal))

/-- The unconditional reduction. Proving its right-hand side is the open transfer problem. -/
theorem equivalence_iff_obstruction_transfer (ν : ℝ) (hν : 0 < ν) :
    (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν) ↔
      (WholeSpaceObstruction ν ↔ PeriodicObstruction ν) := by
  classical
  have hA := not_NSE_A_iff_obstruction ν
  have hB := not_NSE_B_iff_obstruction ν hν
  constructor
  · intro hab
    exact hA.symm.trans ((not_congr hab).trans hB)
  · intro htransfer
    have hneg := hA.trans (htransfer.trans hB.symm)
    constructor
    · intro ha
      by_contra hb
      exact (hneg.mpr hb) ha
    · intro hb
      by_contra ha
      exact (hneg.mp ha) hb

/-- A bounded physical H¹ window on a dyadic box, written on the unit torus.
`m` denotes the physical horizon `m+1`, `n` the side length `L=2^n`, and `K`
bounds the square of the unnormalised physical H¹ norm. The front extends
past the observation horizon, so its endpoint value belongs to the solution.
`HasSum` requires convergence of the copies of the whole-space datum.
-/
def BoundedBox (ν : ℝ) (a : R3Ehrenfest.SmoothDatum) (m n K : ℕ) : Prop :=
  let L : ℝ := (2 : ℝ) ^ n
  let S : ℝ := ((m : ℝ) + 1) / L ^ 2
  ∃ (b : Field) (v : Velocity) (p : Pressure) (duration : ℝ),
    SmoothSigmaZero b ∧
    (∀ y : Vec, HasSum (fun k : Fin 3 → ℤ =>
      L • a.value (L • (y + WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))))) (b y)) ∧
    S < duration ∧ InitialClassicalFront ν duration b v p ∧
    ∀ s ∈ Set.Icc 0 S, L * physicalEnergy (v s) + physicalDissipation (v s) / L ≤ (K : ℝ)

/-- One common bound is attained on arbitrarily large boxes. -/
def CofinalBound (boundedAt : ℕ → ℕ → Prop) : Prop :=
  ∃ K, ∀ N, ∃ n, N ≤ n ∧ boundedAt n K

/-- Every proposed common bound fails on an entire tail of boxes. -/
def Escapes (boundedAt : ℕ → ℕ → Prop) : Prop :=
  ∀ K, ∃ N, ∀ n, N ≤ n → ¬ boundedAt n K

theorem escapes_iff_not_cofinal (boundedAt : ℕ → ℕ → Prop) :
    Escapes boundedAt ↔ ¬ CofinalBound boundedAt := by
  classical
  constructor
  · intro hescape hbound
    obtain ⟨K, hK⟩ := hbound
    obtain ⟨N, hN⟩ := hescape K
    obtain ⟨n, hn, hadmit⟩ := hK N
    exact hN n hn hadmit
  · intro hbound K
    by_contra htail
    apply hbound
    refine ⟨K, ?_⟩
    intro N
    by_contra hnone
    exact htail ⟨N, fun n hn hadmit => hnone ⟨n, hn, hadmit⟩⟩

/-- Analytic input still to be formalised. This includes compatibility of the
canonical periodisations, both directions of finite-time transfer, and
assembly of consistent finite windows into the literal whole-space contract. -/
def ExpandingBoxCriterion (ν : ℝ) : Prop :=
  ∀ a : R3Ehrenfest.SmoothDatum,
    (∃ (u : Velocity) (p : Pressure), R3Ehrenfest.GlobalSmoothNSE ν a u p) ↔
      ∀ m : ℕ, CofinalBound (BoundedBox ν a m)

def TowerObstruction (ν : ℝ) : Prop :=
  ∃ (a : R3Ehrenfest.SmoothDatum) (m : ℕ), Escapes (BoundedBox ν a m)

theorem wholeSpaceObstruction_iff_tower {ν : ℝ} (criterion : ExpandingBoxCriterion ν) :
    WholeSpaceObstruction ν ↔ TowerObstruction ν := by
  classical
  constructor
  · rintro ⟨a, hbad⟩
    by_contra hnone
    apply hbad
    apply (criterion a).mpr
    intro m
    by_contra hbadWindow
    exact hnone ⟨a, m, (escapes_iff_not_cofinal _).mpr hbadWindow⟩
  · rintro ⟨a, m, hescape⟩
    exact ⟨a, fun hglobal => (escapes_iff_not_cofinal _).mp hescape ((criterion a).mp hglobal m)⟩

/-- Conditional tower version. `criterion` is an analytic obligation and
the final right-hand side still requires the two counterexample transfers. -/
theorem equivalence_iff_tower_transfer_of_criterion
    (ν : ℝ) (hν : 0 < ν) (criterion : ExpandingBoxCriterion ν) :
    (R3Ehrenfest.NSE_A ν ↔ EhrenfestObstruction.NSE_B ν) ↔
      (TowerObstruction ν ↔ PeriodicObstruction ν) := by
  have hroot := equivalence_iff_obstruction_transfer ν hν
  have htower := wholeSpaceObstruction_iff_tower criterion
  constructor
  · intro h
    exact htower.symm.trans (hroot.mp h)
  · intro h
    exact hroot.mpr (htower.trans h)

#check not_NSE_B_iff_obstruction
#print axioms not_NSE_B_iff_obstruction
#check equivalence_iff_obstruction_transfer
#print axioms equivalence_iff_obstruction_transfer
#check equivalence_iff_tower_transfer_of_criterion
#print axioms equivalence_iff_tower_transfer_of_criterion

end MethbokeAddon.NSEABReduction
