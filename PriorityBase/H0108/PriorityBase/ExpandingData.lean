import PriorityBase.SchwartzApproximation
import PriorityBase.StokesPeriodization
import PriorityBase.LatticeStress
import PriorityBase.BoxActionScaling

/-! Admissible expanding boxes for every native Schwartz datum. The same
periodic data give exact interior agreement and a positive-time heat bound. -/

namespace PriorityBase.ExpandingData
open ModifiedNSE ModifiedNSE.Euclidean MeasureTheory Set Metric
open PeriodizedData StokesPeriodization

/-- For every observation radius R ≥ 1, one compact solenoidal approximation
gives smooth, mean-zero periodic data on every box wider than 12R.
The physical lift agrees exactly on the ball of radius 2R, and its heat
evolution converges exponentially fast on the ball of radius R. -/
theorem admissible_boxes_heat {d : ℕ} (hd : 3 ≤ d) (a : Datum d) :
    ∃ M ≥ (0 : ℝ), ∀ R : ℝ, 1 ≤ R → ∃ b : Datum d, ∀ L : ℝ, 12*R < L →
      Periodic.Admissible (scaledField (fun _ => -(1/2 : ℝ)) L b.value) ∧
      (∀ y, ‖y‖ ≤ 2*R → boxLift L b.value y = a.value y) ∧
      (∀ y, ‖boxLift L b.value y‖ ≤ M) ∧
      (∀ x, (∀ i, (L⁻¹ • x) i ∈ Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1)) →
        ‖boxLift L b.value x - LatticeStress.latticeSum L a.value x‖ ≤
          M / (3*R) + LatticeStress.tailConstant d * M / L^(d+1)) ∧
      ∀ s > (0 : ℝ), ∀ x, ‖x‖ ≤ R →
        ‖heat s (boxLift L b.value) x - heat s a.value x‖ ≤
          2*M * 2^((d:ℝ)/2) * Real.exp (-(R^2)/(8*s)) := by
  obtain ⟨C,hC,approx⟩ := SchwartzApproximation.exists_compact_approximation hd a
  obtain ⟨B,hB,bound⟩ := a.value.decay 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at bound
  obtain ⟨A,hA,decay⟩ := LatticeStress.datum_decay a
  let M := B+C+A
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, fun R hR => ?_⟩
  have pos : 0 < R := by linarith
  obtain ⟨b,zero,inner,err⟩ := approx (3*R) (by positivity)
  have sup (y) : ‖b.value y‖ ≤ B+C := by
    have e := err y
    have small : C / (3*R) ≤ C := (div_le_iff₀ (by positivity)).mpr
      (le_mul_of_one_le_right hC (by linarith))
    calc
      _ ≤ ‖b.value y - a.value y‖ + ‖a.value y‖ := by
        simpa using norm_add_le (b.value y-a.value y) (a.value y)
      _ ≤ _ := by linarith [bound y]
  have support : tsupport b.value ⊆ closedBall 0 (6*R) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra outside
    have hy : 6*R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using outside
    exact hx (zero x (by linarith))
  refine ⟨b, fun L wide => ?_⟩
  have hL : 0 < L := by linarith
  have equal (y) (hy : ‖y‖ ≤ 2*R) : boxLift L b.value y = a.value y := by
    rw [boxLift_eq_interior hL _ (by linarith)]
    exact inner y (by linarith)
  have hb (y) : ‖b.value y‖ ≤ M := (sup y).trans (by dsimp [M]; linarith)
  have init (x : Space d) (cell : ∀ i, (L⁻¹ • x) i ∈ Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1)) :
      ‖boxLift L b.value x - LatticeStress.latticeSum L a.value x‖ ≤
        M / (3*R) + LatticeStress.tailConstant d * M / L^(d+1) := by
    have size (i : Fin d) : |x i| ≤ L/2 := by
      have ⟨lo,hi⟩ := cell i
      change -(1/2:ℝ) < L⁻¹ * x i at lo
      change L⁻¹ * x i ≤ -(1/2:ℝ) + 1 at hi
      rw [inv_mul_eq_div, lt_div_iff₀ hL] at lo
      rw [inv_mul_eq_div, div_le_iff₀ hL] at hi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have tail := (LatticeStress.sum_error (f := a.value) hM hL
      (fun y => (decay y).trans (by dsimp [M]; linarith)) size).2
    rw [boxLift_eq_on_cell hL _ cell]
    calc
      _ ≤ ‖b.value x - a.value x‖ + ‖a.value x - LatticeStress.latticeSum L a.value x‖ :=
        by simpa only [dist_eq_norm] using dist_triangle (b.value x) (a.value x) (LatticeStress.latticeSum L a.value x)
      _ ≤ _ := add_le_add ((err x).trans (div_le_div_of_nonneg_right
        (by dsimp [M]; linarith) (by positivity))) (by rwa [norm_sub_rev])
  exact ⟨admissible_on_large_boxes b ((isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure support) support hL (by linarith), equal, fun _ => hb _, init,
    fun _ hs _ hx => heat_core_error hs pos
      (measurable_boxLift L b.value.continuous.measurable) a.value.continuous.measurable
      (fun _ => hb _) (fun y => (bound y).trans (by dsimp [M]; linarith)) equal hx⟩

open AllDimensions ExpandingWindow Filter
open scoped ENNReal Topology
noncomputable section

/-- Select the compact approximants supplied by the radial construction. The
n-th physical observation has radius n+1 and the box has side 16(n+1). -/
def boxes {d : ℕ} (hd : 3 ≤ d) (a : Datum d) : Boxes d := by
  let spec := (admissible_boxes_heat hd a).choose_spec.2
  let R (n : ℕ) : ℝ := n + 1
  have large (n) : 1 ≤ R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let b (n) := (spec (R n) (large n)).choose
  exact {
    datum := fun n => ⟨scaledField (fun _ => -(1/2 : ℝ)) (16*R n) (b n).value,
      ((spec (R n) (large n)).choose_spec (16*R n) (by linarith [large n])).1⟩
    side := fun n => 16*R n
    positive := fun n => by linarith [large n]
    radius := R
    interior := fun n => by linarith [large n]
    grows := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))) }

/-- For the concrete data selected above, the remaining nonlinear estimate
can be stated entirely on a fixed unit-coordinate ball of radius 1/16. The
unit-torus time window shrinks with n and the source datum varies with n. -/
theorem nseA_of_unit_box_actions {d : ℕ} (hd : 3 ≤ d) {ν : ℝ}
    (whole : ∀ a : Datum d, WholeSpaceInputs ν a)
    (test : ∀ (a : Datum d) H, 0 < H →
      ∀ (v : ℕ → Physical.Velocity d) (p : ℕ → Periodic.Pressure d),
        (∀ n T, 0 < T → Periodic.ClassicalOn ν ((boxes hd a).datum n).val (v n) (p n) T) →
        (∀ t ∈ Ico (0 : ℝ) H, Active (whole a).lifetime t → ∀ᵐ x,
          Tendsto (fun n => physicalVelocity ((boxes hd a).side n) (v n) t x) atTop
            (𝓝 ((whole a).velocity t x))) ∧
        liminf (fun n => ∫⁻ s in Ico (0 : ℝ) (H/((boxes hd a).side n)^2),
          BoxActionScaling.density (1/16) (fun y => v n s (Periodic.quotientPoint y))) atTop < ⊤) :
    NSE_B d ν → NSE_A d ν := by
  apply nseA_of_expanding_actions (by omega) whole
  intro a H hH
  refine ⟨boxes hd a, fun v p solves => ?_⟩
  obtain ⟨conv, cap⟩ := test a H hH v p solves
  refine ⟨conv, ?_⟩
  have ratio (n : ℕ) : (boxes hd a).radius n / (boxes hd a).side n = 1/16 := by
    change ((n:ℝ)+1)/(16*((n:ℝ)+1)) = 1/16
    field_simp
  simpa only [BoxActionScaling.action_interiorVelocity (by omega : 0 < d)
    ((boxes hd a).positive _), ratio] using! cap

end
end PriorityBase.ExpandingData
