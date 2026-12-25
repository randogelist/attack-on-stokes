import BUGEAUD_DURAND.CollisionPrelean
import Mathlib.Tactic.Positivity

/-! Exact weighted collision receiver from the arithmetic LocalCollisionEstimate.
Source-only prelean; no global arithmetic estimate or dimension conclusion is assumed. -/

namespace BugeaudDurand.WeightedFlow

open scoped BigOperators
open BugeaudDurand.Prefix BugeaudDurand.Flow

noncomputable section

def weight (h k : ℕ) (u : ℝ) : ℝ :=
  (3 : ℝ) ^ (u * ((k-h : ℕ) : ℝ))

def normalizedCollision {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (w : Word h) (k : ℕ) : ℝ :=
  (collisionAt W w k : ℝ) / (prefixMass hh W w : ℝ)^2

def liftedCollisionAt {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ m then
    ∑ v : Word k, (realPrefixMass hk (liftedMass hh W P) v)^2
  else 0

theorem BD_local_normalized_bound {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (w : Word h) (u K : ℝ)
    (hLocal : LocalCollisionEstimate hh W w u K) :
    (∑ k ∈ Finset.Icc h m, weight h k u * normalizedCollision hh W w k) ≤ K := by
  have hp : (0 : ℝ) < (prefixMass hh W w : ℝ) := by
    exact_mod_cast hLocal.1
  have hden : 0 < (prefixMass hh W w : ℝ)^2 := by positivity
  unfold weight normalizedCollision
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  exact (div_le_iff₀ hden).mpr hLocal.2

theorem BD_lifted_collision_at_eq {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) :
    liftedCollisionAt (hh.trans hk) W P k =
      ∑ w : Word h, (P w)^2 * normalizedCollision (hh.trans hk) W w k := by
  unfold liftedCollisionAt
  rw [dif_pos hk, BD_lift_collision_total hh hk W P]
  apply Finset.sum_congr rfl
  intro w hw
  unfold normalizedCollision collisionAt
  rw [dif_pos hh, dif_pos hk, mul_div_assoc]

/-- Summing local weighted collision bounds yields the exact global bound. -/
theorem BD_global_weighted_collision {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) (u K : ℝ)
    (hLocal : ∀ w : Word h, LocalCollisionEstimate hh W w u K) :
    (∑ k ∈ Finset.Icc h m, weight h k u * liftedCollisionAt hh W P k) ≤
      K * ∑ w : Word h, (P w)^2 := by
  classical
  calc
    _ = ∑ k ∈ Finset.Icc h m, weight h k u *
        (∑ w : Word h, P w ^ 2 * normalizedCollision hh W w k) := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
      rw [BD_lifted_collision_at_eq hl hu W P]
    _ ≤ ∑ w : Word h, P w ^ 2 * K :=
      BugeaudDurand.Native.BD_weighted_parent_bound Finset.univ (Finset.Icc h m)
        P (fun k => weight h k u) (fun w k => normalizedCollision hh W w k)
        K (fun w _ => BD_local_normalized_bound hh W w u K (hLocal w))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

theorem BD_realPrefix_terminal {m : ℕ} (P : Word m → ℝ) (w : Word m) :
    realPrefixMass (le_rfl : m ≤ m) P w = P w := by
  classical
  have he : extensions (le_rfl : m ≤ m) w = {w} := by
    ext a
    simp [BD_mem_extensions, BD_restrict_self]
  simp [realPrefixMass, he]

theorem BD_lifted_collision_terminal {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) :
    liftedCollisionAt hh W P m = ∑ a : Word m, (liftedMass hh W P a)^2 := by
  unfold liftedCollisionAt
  rw [dif_pos le_rfl]
  simp only [BD_realPrefix_terminal]

theorem BD_lifted_collision_nonneg {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) (k : ℕ) :
    0 ≤ liftedCollisionAt hh W P k := by
  unfold liftedCollisionAt
  split
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

/-- Terminal stage estimate. Since the weight is a positive geometric
power, division gives the quadratic stage contraction. -/
theorem BD_terminal_collision_weighted {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) (u K : ℝ)
    (hLocal : ∀ w : Word h, LocalCollisionEstimate hh W w u K) :
    weight h m u * (∑ a : Word m, (liftedMass hh W P a)^2) ≤
      K * ∑ w : Word h, P w^2 := by
  rw [← BD_lifted_collision_terminal hh W P]
  exact (Finset.single_le_sum (f := fun k =>
      weight h k u * liftedCollisionAt hh W P k)
      (fun k _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (BD_lifted_collision_nonneg hh W P k))
      (Finset.mem_Icc.mpr ⟨hh,le_rfl⟩)).trans
    (BD_global_weighted_collision hh W P u K hLocal)

#print axioms BD_local_normalized_bound
#print axioms BD_lifted_collision_at_eq
#print axioms BD_global_weighted_collision
#print axioms BD_terminal_collision_weighted

end
end BugeaudDurand.WeightedFlow
