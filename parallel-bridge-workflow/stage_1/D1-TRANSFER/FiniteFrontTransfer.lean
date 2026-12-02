import ModifiedNSE.AllDimensions

namespace ModifiedNSE.AllDimensions

open scoped ENNReal

/-- A native Euclidean front that ends in finite time. Positivity is part of the front. -/
def FiniteWholeSpaceFront (d : Nat) (ν : ℝ) : Prop :=
  ∃ (a : Euclidean.Datum d) (u : Euclidean.Velocity d) (p : Euclidean.Pressure d)
    (τ : ℝ≥0∞), Euclidean.MaximalFront ν a u p τ ∧ τ ≠ ⊤

/-- A native periodic front that ends in finite time. Positivity is part of the front. -/
def FinitePeriodicFront (d : Nat) (ν : ℝ) : Prop :=
  ∃ (a : PeriodicDatum d) (u : Physical.Velocity d) (p : Periodic.Pressure d)
    (τ : ℝ≥0∞), Periodic.MaximalFront ν a.val u p τ ∧ τ ≠ ⊤

theorem not_nseA_iff_finiteWholeSpaceFront {d : Nat} {ν : ℝ}
    (existsFront : ∀ a : Euclidean.Datum d,
      ∃ (u : Euclidean.Velocity d) (p : Euclidean.Pressure d) (τ : ℝ≥0∞),
        Euclidean.MaximalFront ν a u p τ) :
    ¬ NSE_A d ν ↔ FiniteWholeSpaceFront d ν := by
  classical
  constructor
  · intro hn
    obtain ⟨a, ha⟩ := not_forall.mp (show ¬ ∀ a : Euclidean.Datum d,
      Euclidean.Regular ν a from hn)
    obtain ⟨u, p, τ, front⟩ := existsFront a
    exact ⟨a, u, p, τ, front, fun ht => ha ((Euclidean.regular_iff_top front).mpr ht)⟩
  · rintro ⟨a, u, p, τ, front, hfinite⟩ hA
    exact hfinite ((Euclidean.regular_iff_top front).mp (hA a))

theorem not_nseB_iff_finitePeriodicFront {d : Nat} {ν : ℝ}
    (existsFront : ∀ a : PeriodicDatum d,
      ∃ (u : Physical.Velocity d) (p : Periodic.Pressure d) (τ : ℝ≥0∞),
        Periodic.MaximalFront ν a.val u p τ) :
    ¬ NSE_B d ν ↔ FinitePeriodicFront d ν := by
  classical
  constructor
  · intro hn
    obtain ⟨a, ha⟩ := not_forall.mp (show ¬ ∀ a : PeriodicDatum d,
      Periodic.Regular ν a.val from hn)
    obtain ⟨u, p, τ, front⟩ := existsFront a
    exact ⟨a, u, p, τ, front,
      fun ht => ha ((Periodic.regular_iff_lifetime_top front).mpr ht)⟩
  · rintro ⟨a, u, p, τ, front, hfinite⟩ hB
    exact hfinite ((Periodic.regular_iff_lifetime_top front).mp (hB a))

/-- The physical transfer reduction needs per-datum maximal fronts. -/
theorem nse_equivalence_iff_finite_front_transfer {d : Nat} {ν : ℝ}
    (wholeFront : ∀ a : Euclidean.Datum d,
      ∃ (u : Euclidean.Velocity d) (p : Euclidean.Pressure d) (τ : ℝ≥0∞),
        Euclidean.MaximalFront ν a u p τ)
    (periodicFront : ∀ a : PeriodicDatum d,
      ∃ (u : Physical.Velocity d) (p : Periodic.Pressure d) (τ : ℝ≥0∞),
        Periodic.MaximalFront ν a.val u p τ) :
    (NSE_A d ν ↔ NSE_B d ν) ↔
      (FiniteWholeSpaceFront d ν ↔ FinitePeriodicFront d ν) := by
  classical
  have ha := not_nseA_iff_finiteWholeSpaceFront wholeFront
  have hb := not_nseB_iff_finitePeriodicFront periodicFront
  constructor
  · intro h
    exact ha.symm.trans ((not_congr h).trans hb)
  · intro h
    have hn := ha.trans (h.trans hb.symm)
    exact ⟨fun hA => Classical.byContradiction fun hnB => (hn.mpr hnB) hA,
      fun hB => Classical.byContradiction fun hnA => (hn.mp hnA) hB⟩

#print axioms nse_equivalence_iff_finite_front_transfer

end ModifiedNSE.AllDimensions
