import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

namespace AttackOnStokes.Picard

open Filter
open scoped Topology NNReal

/-- Picard iteration from any starting point converges to the unique fixed point.
Applying this theorem to a complete subtype keeps every iterate inside the domain. -/
theorem existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : X → X) (start : X) {k : ℝ≥0} (hk : k < 1) (lip : LipschitzWith k f) :
    ∃! x, f x = x := by
  let orbit : ℕ → X := Nat.rec start (fun _ x => f x)
  have step (n : ℕ) : orbit (n + 1) = f (orbit n) := rfl
  have geometric (n : ℕ) :
      dist (orbit n) (orbit (n + 1)) ≤ dist start (f start) * (k : ℝ) ^ n := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      calc
        dist (orbit (n + 1)) (orbit (n + 2))
            = dist (f (orbit n)) (f (orbit (n + 1))) := rfl
        _ ≤ k * dist (orbit n) (orbit (n + 1)) := lip.dist_le_mul _ _
        _ ≤ k * (dist start (f start) * (k : ℝ) ^ n) := mul_le_mul_of_nonneg_left ih k.coe_nonneg
        _ = dist start (f start) * (k : ℝ) ^ (n + 1) := by rw [pow_succ]; ac_rfl
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (k : ℝ) (dist start (f start)) hk geometric)
  have hfx : f x = x := by
    have mapped : Tendsto (fun n => f (orbit n)) atTop (𝓝 (f x)) :=
      (lip.continuous.tendsto x).comp hx
    have shifted : Tendsto (fun n => orbit (n + 1)) atTop (𝓝 x) :=
      hx.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique mapped (by simpa only [step] using shifted)
  refine ⟨x, hfx, ?_⟩
  intro y hy
  apply dist_eq_zero.mp
  by_contra hne
  have pos := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  have bound := lip.dist_le_mul y x
  rw [hy, hfx] at bound
  exact (not_lt_of_ge bound) (mul_lt_of_lt_one_left pos hk)

end AttackOnStokes.Picard
