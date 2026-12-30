import BUGEAUD_DURAND.PrefixPrelean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Quantitative King's Court prelean. Exact child probability proportional to
integer hit multiplicities. It works before the at-most-one-rational-hit
lemma and therefore does not introduce a hidden squarefreeness/uniqueness
hypothesis. This is finite flow, not yet measure extension or CI verified.
-/

namespace BugeaudDurand.Flow

open scoped BigOperators
open BugeaudDurand.Prefix

noncomputable section

def realPrefixMass {h m : ℕ} (hh : h ≤ m)
    (P : Word m → ℝ) (w : Word h) : ℝ :=
  ∑ a ∈ extensions hh w, P a

/-- Child mass is the parent mass times normalized finite hit multiplicity. -/
def liftedMass {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) (a : Word m) : ℝ :=
  P (restrictWord hh a) * (W a : ℝ) /
    (prefixMass hh W (restrictWord hh a) : ℝ)

theorem BD_lift_nonneg {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ)
    (hP : ∀ w, 0 ≤ P w) (a : Word m) :
    0 ≤ liftedMass hh W P a := by
  unfold liftedMass
  exact div_nonneg (mul_nonneg (hP _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Exact conservation in each parent. Only positivity of its finite hit
count is needed, i.e. a genuine arithmetic occupancy condition. -/
theorem BD_lift_fiber {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) (w : Word h)
    (hw : 0 < prefixMass hh W w) :
    realPrefixMass hh (liftedMass hh W P) w = P w := by
  classical
  have hwR : (0 : ℝ) < (prefixMass hh W w : ℝ) := by exact_mod_cast hw
  unfold realPrefixMass
  calc
    _ = ∑ a ∈ extensions hh w,
        P w * (W a : ℝ) / (prefixMass hh W w : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      unfold liftedMass
      rw [(BD_mem_extensions hh w a).mp ha]
    _ = P w * (prefixMass hh W w : ℝ) / (prefixMass hh W w : ℝ) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      simp [prefixMass]
    _ = P w := by field_simp

/-- Intermediate cylinders have exactly the mass of their parent times
the relative number of descendant hits. -/
theorem BD_lift_intermediate {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) (v : Word k) :
    realPrefixMass hk (liftedMass (hh.trans hk) W P) v =
      P (restrictWord hh v) * (prefixMass hk W v : ℝ) /
        (prefixMass (hh.trans hk) W (restrictWord hh v) : ℝ) := by
  classical
  unfold realPrefixMass
  calc
    _ = ∑ a ∈ extensions hk v,
        P (restrictWord hh v) * (W a : ℝ) /
          (prefixMass (hh.trans hk) W (restrictWord hh v) : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      unfold liftedMass
      rw [← BD_restrict_comp hh hk a, (BD_mem_extensions hk v a).mp ha]
    _ = _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      simp [prefixMass]

/-- Whole-level conservation follows by summing the exact fiber identities. -/
theorem BD_lift_total {h m : ℕ} (hh : h ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ)
    (hW : ∀ w, 0 < prefixMass hh W w) :
    (∑ a : Word m, liftedMass hh W P a) = ∑ w : Word h, P w := by
  classical
  have hmap : ∀ a ∈ (Finset.univ : Finset (Word m)),
      restrictWord hh a ∈ (Finset.univ : Finset (Word h)) := fun _ _ => Finset.mem_univ _
  calc
    _ = ∑ w : Word h, realPrefixMass hh (liftedMass hh W P) w := by
      symm
      simpa only [realPrefixMass, extensions] using
        (Finset.sum_fiberwise_of_maps_to (g := restrictWord hh) hmap
          (liftedMass hh W P))
    _ = _ := Finset.sum_congr rfl (fun w _ => BD_lift_fiber hh W P w (hW w))

/-- The arithmetic collision count divided by parent count squared is
exactly the contribution of that parent to the intermediate-level pair mass. -/
theorem BD_lift_collision_fiber {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) (w : Word h) :
    (∑ v ∈ extensions hh w,
      (realPrefixMass hk (liftedMass (hh.trans hk) W P) v)^2) =
      (P w)^2 * (collisionCount hh hk W w : ℝ) /
        (prefixMass (hh.trans hk) W w : ℝ)^2 := by
  classical
  calc
    _ = ∑ v ∈ extensions hh w,
        P w ^ 2 * (prefixMass hk W v : ℝ)^2 /
          (prefixMass (hh.trans hk) W w : ℝ)^2 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [BD_lift_intermediate hh hk W P v, (BD_mem_extensions hh w v).mp hv, div_pow, mul_pow]
    _ = _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      simp [collisionCount]

/-- Whole-level collision decomposition is the exact finite algebra of
the R3 King's Court energy receiver. -/
theorem BD_lift_collision_total {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (W : Word m → ℕ) (P : Word h → ℝ) :
    (∑ v : Word k, (realPrefixMass hk (liftedMass (hh.trans hk) W P) v)^2) =
      ∑ w : Word h, (P w)^2 * (collisionCount hh hk W w : ℝ) /
        (prefixMass (hh.trans hk) W w : ℝ)^2 := by
  classical
  have hmap : ∀ v ∈ (Finset.univ : Finset (Word k)),
      restrictWord hh v ∈ (Finset.univ : Finset (Word h)) := fun _ _ => Finset.mem_univ _
  calc
    _ = ∑ w : Word h, ∑ v ∈ extensions hh w,
          (realPrefixMass hk (liftedMass (hh.trans hk) W P) v)^2 := by
      symm
      simpa only [extensions] using
        (Finset.sum_fiberwise_of_maps_to (g := restrictWord hh) hmap
          (fun v => (realPrefixMass hk (liftedMass (hh.trans hk) W P) v)^2))
    _ = _ := Finset.sum_congr rfl (fun w _ => BD_lift_collision_fiber hh hk W P w)

#print axioms BD_lift_fiber
#print axioms BD_lift_intermediate
#print axioms BD_lift_total
#print axioms BD_lift_collision_fiber
#print axioms BD_lift_collision_total

end
end BugeaudDurand.Flow
