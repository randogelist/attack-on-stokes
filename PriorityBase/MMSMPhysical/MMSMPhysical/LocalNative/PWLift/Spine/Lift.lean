import MMSMPhysical.LocalNative.PWLift.Spine.Derivative
import MMSMPhysical.LocalNative.PWLift.Spine.Squares

/-! R01–R04. Two orders of regularity from translation covariance.
All the intermediate maps act on the original real Hilbert carrier. -/
noncomputable section
open BTierLeanTreeMirror MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PWLift
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {M : Chart d Ω}

abbrev Bil (M : Chart d Ω) := M.X →L[ℝ] M.X →L[ℝ] M.X

def Cov (P : ProductFacts M) (F : Bil M) : Prop :=
  ∀ a x y, F (Translation.op P a x) (Translation.op P a y) = Translation.op P a (F x y)

private theorem half_phase (P : ProductFacts M) (a : Fin d → ℝ) (x : M.X) :
    M.half (Translation.op P a x) = Translation.op P a (M.half x) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [M.half_ae (Translation.op P a x), Translation.op_ae P a x,
    Translation.op_ae P a (M.half x), M.half_ae x] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_comm (Translation.χ M a k)]

private theorem lower_phase (P : ProductFacts M) (a : Fin d → ℝ) (x : M.X) :
    M.lower (Translation.op P a x) = Translation.op P a (M.lower x) := by
  change M.half (M.half (Translation.op P a x)) = Translation.op P a (M.half (M.half x))
  rw [half_phase, half_phase]

private theorem twice_phase (P : ProductFacts M) (a : Fin d → ℝ) (x : M.X) :
    twice M (Translation.op P a x) = Translation.op P a (twice M x) := by
  change M.lower (M.lower (Translation.op P a x)) = Translation.op P a (M.lower (M.lower x))
  rw [lower_phase, lower_phase]

def firstLift (P : ProductFacts M) (i : Fin d) (F : Bil M) : Bil M :=
  F.bilinearComp (R P i) M.lower + F.bilinearComp M.lower (R P i)

theorem first_apply (P : ProductFacts M) (i : Fin d) (F : Bil M) (x y : M.X) :
    firstLift P i F x y = F (R P i x) (M.lower y) + F (M.lower x) (R P i y) := rfl

theorem first_cov (P : ProductFacts M) (i : Fin d) {F : Bil M} (h : Cov P F) :
    Cov P (firstLift P i F) := by
  intro a x y
  rw [first_apply, first_apply, R_op, R_op, lower_phase, lower_phase, h a, h a, map_add]

theorem first_step (P : ProductFacts M) (i : Fin d) {F : Bil M} (h : Cov P F) (x y : M.X) :
    R P i (F (M.lower x) (M.lower y)) = M.lower (firstLift P i F x y) :=
  reduced_covariance P F h (Pi.single i (1 : ℝ)) x y

theorem second_step (P : ProductFacts M) (i : Fin d) {F : Bil M} (h : Cov P F) (x y : M.X) :
    R P i (R P i (F (twice M x) (twice M y))) =
      twice M (firstLift P i (firstLift P i F) x y) := by
  change R P i (R P i (F (M.lower (M.lower x)) (M.lower (M.lower y)))) =
    M.lower (M.lower (firstLift P i (firstLift P i F) x y))
  rw [first_step P i h, R_lower, first_step P i (first_cov P i h)]

section
set_option synthInstance.maxHeartbeats 150000

/- Resolve the additive structure of the space of bilinear maps once,
before specializing to the chart's L² submodule. -/
private def bilSum {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : Fin n → X →L[ℝ] X →L[ℝ] X) : X →L[ℝ] X →L[ℝ] X :=
  ∑ i, f i

private theorem bilSum_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (f : Fin n → X →L[ℝ] X →L[ℝ] X) (x y : X) :
    bilSum f x y = ∑ i, f i x y := by
  simp only [bilSum, _root_.sum_apply]

def up (P : ProductFacts M) (F : Bil M) : Bil M :=
  F.bilinearComp (twice M) (twice M) -
    bilSum (X := M.X) (fun i : Fin d => firstLift P i (firstLift P i F))

theorem up_apply (P : ProductFacts M) (F : Bil M) (x y : M.X) :
    up P F x y = F (twice M x) (twice M y) - ∑ i, firstLift P i (firstLift P i F) x y := by
  change F (twice M x) (twice M y) -
    bilSum (X := M.X) (fun i : Fin d => firstLift P i (firstLift P i F)) x y = _
  rw [bilSum_apply]

end

theorem up_cov (P : ProductFacts M) {F : Bil M} (h : Cov P F) : Cov P (up P F) := by
  intro a x y
  rw [up_apply, up_apply, twice_phase, twice_phase, h a, map_sub, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact first_cov P i (first_cov P i h) a x y

/-- Bounded two-order lift, on every pair in the carrier. -/
theorem lift_eq (P : ProductFacts M) {F : Bil M} (h : Cov P F) (x y : M.X) :
    F (twice M x) (twice M y) = twice M (up P F x y) := by
  have hs := sum_R_sq P (F (twice M x) (twice M y))
  have step (i : Fin d) := second_step P i h x y
  simp_rw [step] at hs
  rw [up_apply, map_sub, map_sum, hs, sub_sub_cancel]

def graphBase (P : ProductFacts M) : Bil M :=
  (graphFlux P).bilinearComp M.half M.half

theorem graph_cov (P : ProductFacts M) (h : Translation.AdditiveWave M) :
    Cov P (graphBase P) := by
  intro a x y
  change graphFlux P (M.half (Translation.op P a x)) (M.half (Translation.op P a y)) =
    Translation.op P a (graphFlux P (M.half x) (M.half y))
  rw [half_phase, half_phase, Translation.covariance P h]

def iterateUp (P : ProductFacts M) (F : Bil M) : ℕ → Bil M
  | 0 => F
  | n + 1 => up P (iterateUp P F n)

theorem iterate_cov (P : ProductFacts M) {F : Bil M} (h : Cov P F) (n : ℕ) :
    Cov P (iterateUp P F n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact up_cov P ih

theorem iterate_eq (P : ProductFacts M) {F : Bil M} (h : Cov P F) (n : ℕ) (x y : M.X) :
    F ((twice M ^ n) x) ((twice M ^ n) y) = (twice M ^ n) (iterateUp P F n x y) := by
  induction n generalizing x y with
  | zero => simp only [pow_zero, one_apply_eq_self, iterateUp]
  | succ n ih =>
    rw [pow_succ]
    change F ((twice M ^ n) (twice M x)) ((twice M ^ n) (twice M y)) =
      (twice M ^ n) (twice M (up P (iterateUp P F n) x y))
    rw [ih, lift_eq P (iterate_cov P h n)]

theorem graph_tower (P : ProductFacts M) (h : Translation.AdditiveWave M) (n : ℕ) :
    ∃ F : M.X →L[ℝ] M.X →L[ℝ] M.X, ∀ x y,
      graphFlux P (M.half ((twice M ^ n) x)) (M.half ((twice M ^ n) y)) =
        (twice M ^ n) (F x y) :=
  ⟨iterateUp P (graphBase P) n, iterate_eq P (graph_cov P h) n⟩

end MMSMPhysical.LocalNative.Deterministic.PWLift
end
