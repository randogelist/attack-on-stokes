import MMSMQuantumExclusion.Spine.Selection
import MMSMPhysical.Spine.Carrier
import MMSMPhysical.Spine.Continuation
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.NormNum

/-! The evolution uses ModifiedNSE maximal fronts. The periodic branch
requires compact charge bounds. The whole-space branch derives these
bounds from its native Sobolev windows. The Euclidean pressure uses the L² gauge. -/

noncomputable section
open MeasureTheory BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE Set
open scoped ENNReal
set_option autoImplicit false

namespace MMSMPhysical

def charge : ∀ i : MMSM.Case, SpaceField i → ℝ≥0∞
  | (d, .torus), u => Physical.charge (d := d.val) u
  | (d, .wholeSpace), u => Euclidean.fieldCharge (d := d.val) u

def Maximal : ∀ i : MMSM.Case, MMSM.RealViscosity → Data i →
    (ℝ → SpaceField i) → (ℝ → ScalarField i) → ℝ≥0∞ → Prop
  | (d, .torus), ν, a, u, p, τ =>
      Periodic.MaximalFront ν.val (periodicInput (d := d.val) a) u p τ ∧
        Physical.CompactWindowBounds (fun t => Physical.charge (d := d.val) (u t)) τ
  | (d, .wholeSpace), ν, a, u, p, τ =>
      Euclidean.MaximalFront ν.val (wholeInput (d := d.val) a) u p τ ∧
        (∀ t, Euclidean.Active τ t → MemLp (show Euclidean.Space d.val → ℝ from p t) 2 volume)

def Solves : ∀ i : MMSM.Case, MMSM.RealViscosity → Data i →
    (ℝ → SpaceField i) → (ℝ → ScalarField i) → ℝ → Prop
  | (d, .torus), ν, a, v, p, H =>
      Periodic.ClassicalOn ν.val (periodicInput (d := d.val) a) v p H
  | (d, .wholeSpace), ν, a, v, p, H =>
      Euclidean.Evolution ν.val (wholeInput (d := d.val) a) v p (ENNReal.ofReal H)

def ExtendsPast (i : MMSM.Case) (ν : MMSM.RealViscosity) (n : ℕ) (a : Data i) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ((n + 1 : ℕ) : ℝ≥0∞) < ENNReal.ofReal H ∧
    ∃ (v : ℝ → SpaceField i) (p : ℝ → ScalarField i), Solves i ν a v p H

structure Flow (i : MMSM.Case) (ν : MMSM.RealViscosity) where
  lifetime : Data i → ℝ≥0∞
  velocity : Data i → ℝ → SpaceField i
  pressure : Data i → ℝ → ScalarField i
  front : ∀ a, Maximal i ν a (velocity a) (pressure a) (lifetime a)

namespace Flow

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} (F : Flow i ν)

def state (a : Data i) (t : Time) : SpaceField i × ScalarField i :=
  (F.velocity a t.val, F.pressure a t.val)

def evolution : Evolution (Data i) where
  lifetime := F.lifetime
  criticalNorm := fun a t => (charge i (F.velocity a t)) ^ (1 / 2 : ℝ)

theorem positive (a : Data i) : 0 < F.lifetime a := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact (F.front a).1.positive
  | wholeSpace => exact (F.front a).1.toEvolution.positive

theorem starts (a : Data i) : F.velocity a 0 = initial i a := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus =>
    obtain ⟨T, _, ht, hl⟩ := ENNReal.lt_iff_exists_real_btwn.mp (F.positive a)
    exact ((F.front a).1.classical T (ENNReal.ofReal_pos.mp ht) hl).initial
  | wholeSpace => exact (F.front a).1.toEvolution.initial

theorem extended_survives {a : Data i} {n : ℕ} (h : ExtendsPast i ν n a) :
    a ∈ F.evolution.survives n := by
  obtain ⟨H, hH, hn, v, p, hv⟩ := h
  change ((n + 1 : ℕ) : ℝ≥0∞) < F.lifetime a
  apply lt_of_lt_of_le hn
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact (F.front a).1.maximal H v p hH hv
  | wholeSpace => exact (F.front a).1.maximal (ENNReal.ofReal H) v p hv

theorem regular_eq : Regular i ν = F.evolution.regular := by
  ext a
  change a ∈ Regular i ν ↔ F.lifetime a = ⊤
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact Periodic.regular_iff_lifetime_top (F.front a).1
  | wholeSpace => exact Euclidean.regular_iff_top (F.front a).1

theorem compact_charge (a : Data i) :
    Physical.CompactWindowBounds (fun t => charge i (F.velocity a t)) (F.lifetime a) := by
  rcases i with ⟨d, o⟩
  cases o with
  | torus => exact (F.front a).2
  | wholeSpace => exact (F.front a).1.toEvolution.charge_compact

/-- Both project charges are squared norms. The r1 action uses the fourth
power of the norm, hence the square of the charge. This includes infinity. -/
theorem critical_sq (a : Data i) (t : ℝ) :
    F.evolution.criticalNorm a t ^ 2 = charge i (F.velocity a t) := by
  change ((charge i (F.velocity a t)) ^ (1 / 2 : ℝ)) ^ 2 = _
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      ENNReal.rpow_one]

theorem critical_fourth (a : Data i) (t : ℝ) :
    F.evolution.criticalNorm a t ^ 4 = charge i (F.velocity a t) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, F.critical_sq]

def continuation (g : Growth F.evolution ν) : Continuation F.evolution ν where
  toGrowth := g
  positive := F.positive
  bounded_fourth := by
    intro a t ht hτ
    obtain ⟨B, hB, h⟩ := F.compact_charge a t ht hτ
    refine ⟨B ^ 2, ENNReal.pow_ne_top hB.ne, ?_⟩
    intro s hs
    rw [F.critical_fourth]
    exact ENNReal.pow_le_pow_left (h s ⟨hs.1, hs.2.le⟩)

theorem action_identifies (g : Growth F.evolution ν) :
    QUANTUM_EXCLUSION.regularityDomain (F.evolution.action ν) = Regular i ν :=
  (F.evolution.identify (F.continuation g).calibrated).trans F.regular_eq.symm

end Flow
end MMSMPhysical
end
