import MMSMPhysical.CXCore.Spine.Duhamel
import MMSMPhysical.CXCore.Spine.Causal

/-!
BX56–57. The same integral equation starts a datum and restarts a
preterminal slice. A local solution need not be given in advance.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open scoped ENNReal
set_option autoImplicit false

namespace MMSMPhysical.CXCore

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}

/-- The lift can be zero away from genuine smooth Sobolev fields.
The value on every physical input is tested by the readout below. -/
structure Heat (i : MMSM.Case) (ν : MMSM.RealViscosity) extends HeatKernel ν where
  lift : SpaceField i → B.X
  charge_bound : ∀ a, ENNReal.ofReal (‖lift a‖ ^ 4) ≤ charge i a ^ 2
  S : ℝ → B.X →L[ℝ] B.X
  strong : ∀ x, Continuous (fun t => S t x)
  contraction : ∀ t, 0 ≤ t → ∀ x, ‖S t x‖ ≤ ‖x‖

namespace Heat

variable (A : Heat i ν)

def free (δ : ℝ) (a : SpaceField i) : A.toHeatKernel.Path where
  toFun t := A.S (δ * t.val) (A.lift a)
  continuous_toFun := (A.strong (A.lift a)).comp
    (by fun_prop : Continuous (fun t : HeatKernel.UnitTime => δ * t.val))

theorem free_norm (a : SpaceField i) {δ : ℝ} (hδ : 0 < δ) :
    ‖A.free δ a‖ ≤ ‖A.lift a‖ :=
  (ContinuousMap.norm_le (A.free δ a) (norm_nonneg (A.lift a))).mpr fun t =>
    A.contraction _ (mul_nonneg hδ.le t.property.1) _

/-- An explicit positive time for any finite-norm input. -/
def time (a : SpaceField i) : ℝ :=
  1 / (512 * A.toHeatKernel.K * (1 + ‖A.lift a‖ ^ 4))

theorem time_pos (a : SpaceField i) : 0 < A.time a := by
  have hk := A.toHeatKernel.K_pos
  unfold time
  positivity

theorem small (a : SpaceField i) :
    4 * ‖A.toHeatKernel.Q (A.time a)‖ * ‖A.free (A.time a) a‖ < 1 := by
  let δ := A.time a
  let K := A.toHeatKernel.K
  have hk : 0 < K := A.toHeatKernel.K_pos
  have hd : 0 < δ := A.time_pos a
  have hq : ‖A.toHeatKernel.Q δ‖ ^ 4 ≤ K * δ := A.toHeatKernel.response δ hd
  have hp : (4 * ‖A.toHeatKernel.Q δ‖ * ‖A.free δ a‖) ^ 4 < 1 := by
    calc
      _ = 256 * ‖A.toHeatKernel.Q δ‖ ^ 4 * ‖A.free δ a‖ ^ 4 := by ring
      _ ≤ 256 * (K * δ) * ‖A.lift a‖ ^ 4 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num))
          (pow_le_pow_left₀ (norm_nonneg (A.free δ a)) (A.free_norm a hd) 4)
          (by positivity) (by positivity)
      _ = 256 * K * ‖A.lift a‖ ^ 4 / (512 * K * (1 + ‖A.lift a‖ ^ 4)) := by
        change 256 * (K * (1 / (512 * K * (1 + ‖A.lift a‖ ^ 4)))) * ‖A.lift a‖ ^ 4 = _
        ring
      _ < 1 := by
        apply (div_lt_iff₀ (by positivity : 0 < 512 * K * (1 + ‖A.lift a‖ ^ 4))).mpr
        linarith only [hk, mul_nonneg hk.le (show 0 ≤ ‖A.lift a‖ ^ 4 by positivity)]
  by_contra hn
  have hge := pow_le_pow_left₀ zero_le_one (le_of_not_gt hn) 4
  rw [one_pow] at hge
  exact (not_lt_of_ge hge) hp

end Heat

/-- A launch state is the initial datum or the value of an actual
normalized classical solution strictly inside its interval. -/
def Seed (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i)
    (s : ℝ) (b : SpaceField i) : Prop :=
  (s = 0 ∧ b = initial i a) ∨
    (0 ≤ s ∧ ∃ H, s < H ∧ ∃ u p, Solves i ν a u p H ∧ Gauge i p H ∧ b = u s)

/-- Interpret a small-ball fixed point at a genuine physical seed. -/
def PhysicalReadout (A : Heat i ν) : Prop :=
  ∀ a s b, Seed i ν a s b → ∀ δ : ℝ, 0 < δ → ∀ x : A.toHeatKernel.Path,
    ‖x‖ ≤ 2 * ‖A.free δ b‖ →
    x = A.free δ b + (show A.toHeatKernel.Path from A.toHeatKernel.Q δ x x) →
    ∃ (u : ℝ → SpaceField i) (p : ℝ → ScalarField i), Solves i ν a u p (s + δ) ∧
      ∀ t : HeatKernel.UnitTime, t.val < 1 → A.lift (u (s + δ * t.val)) = x t

theorem Heat.start (A : Heat i ν) (read : PhysicalReadout A) (a : Data i) :
    ∃ H : ℝ, 0 < H ∧ ∃ u p, Solves i ν a u p H := by
  let b := initial i a
  obtain ⟨x, hx, hq⟩ := small_mild_solution (X := A.toHeatKernel.space.X)
    (A.free (A.time b) b) (A.toHeatKernel.Q (A.time b)) (A.small b)
  refine ⟨A.time b, A.time_pos b, ?_⟩
  obtain ⟨u, p, sol, _⟩ :=
    read a 0 b (Or.inl ⟨rfl, rfl⟩) (A.time b) (A.time_pos b) x hx hq
  rw [zero_add] at sol
  exact ⟨u, p, sol⟩

theorem LocalTheory.covered_window (L : LocalTheory) (a : Data i) (s : ℝ)
    (hs : 0 ≤ s) (h : ENNReal.ofReal s < (flows L.windows i ν).lifetime a) :
    ∃ I : Window i ν a, s < I.val := by
  change ENNReal.ofReal s < ⨆ I : Window i ν a, ENNReal.ofReal I.val at h
  obtain ⟨I, hI⟩ := lt_iSup_iff.mp h
  exact ⟨I, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hI⟩

def Heat.mild (A : Heat i ν) (read : PhysicalReadout A) (L : LocalTheory) :
    Mild (flows L.windows i ν) where
  K := A.toHeatKernel.K
  positive := A.toHeatKernel.K_pos
  B := fun _ => A.toHeatKernel.space
  heat := A.free
  Q := A.toHeatKernel.Q
  response := A.toHeatKernel.response
  heat_bound := by
    intro a s δ _ _ hδ
    rw [Flow.critical_fourth]
    let b := (flows L.windows i ν).velocity a s
    exact (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg (A.free δ b)) (A.free_norm b hδ) 4)).trans (A.charge_bound b)
  extend := by
    intro a s δ hs hpre hδ x hx hq
    obtain ⟨I, hI⟩ := L.covered_window a s hs hpre
    have seed : Seed i ν a s (L.velocity i ν a s) :=
      Or.inr ⟨hs, I.val, hI, L.velocity i ν a, L.pressure i ν a,
        (L.on_window I).1, (L.on_window I).2, rfl⟩
    obtain ⟨u, p, sol, _⟩ := read a s _ seed δ hδ x hx hq
    exact ⟨u, p, sol⟩

/-- Only physical facts on individual competitors enter the uniqueness
argument. No maximal flow, lifetime or local existence witness is a field. -/
structure LocalAnalysis where
  heat : ∀ i ν, Heat i ν
  read : ∀ i ν, PhysicalReadout (heat i ν)
  normalize : ∀ i ν a (H : ℝ), 0 < H → ∀ u p, Solves i ν a u p H →
    ∃ q, Solves i ν a u q H ∧ Gauge i q H
  coordinates : ∀ i ν, Coordinates i ν
  bound : ∀ i ν a (H : ℝ), 0 < H → ∀ u p, Solves i ν a u p H → Gauge i p H →
    LocalBound i u H

def LocalAnalysis.theory (A : LocalAnalysis) : LocalTheory where
  exists_local := fun i ν => (A.heat i ν).start (A.read i ν)
  normalize := A.normalize
  unique := fun i ν _ _ _ _ _ _ _ su gp sv gq => (A.coordinates i ν).unique su gp sv gq
  bound := A.bound

def LocalAnalysis.solvers (A : LocalAnalysis) :
    ∀ i ν, Mild (flows A.theory.windows i ν) :=
  fun i ν => (A.heat i ν).mild (A.read i ν) A.theory

def LocalAnalysis.slabs (A : LocalAnalysis) :
    ∀ i ν, Atlas (flows A.theory.windows i ν) :=
  fun i ν => (A.coordinates i ν).atlas A.theory

end MMSMPhysical.CXCore
end
