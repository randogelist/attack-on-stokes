import Spine.Moments
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring

/-! Sector moments in the coordinate given by a continuous lifted cut map. -/

namespace SteklovOdd

open MeasureTheory

variable {k : ℕ}

/-- In the cumulative coordinate, all sectors have length `q`. -/
noncomputable def cutMoments (cut : ℝ → ℝ) (q : ℝ) (f : Fin (k + 1) → ℝ → ℝ)
    (z : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j =>
    ∫ x in cut (z + (i.val : ℝ) * q)..cut (z + (i.val : ℝ) * q + q), f j x

variable {cut : ℝ → ℝ} {q T : ℝ} {f : Fin (k + 1) → ℝ → ℝ}

theorem continuous_cutMoments (hc : Continuous cut)
    (hf : ∀ j a b, IntervalIntegrable (f j) volume a b) :
    Continuous (cutMoments cut q f) := by
  refine continuous_moment_matrix (cutMoments cut q f) f
    (fun i z => cut (z + (i.val : ℝ) * q))
    (fun i z => cut (z + (i.val : ℝ) * q + q)) hf ?_ ?_ (fun _ _ _ => rfl)
  · intro i
    have h : Continuous (fun z : ℝ => z + (i.val : ℝ) * q) :=
      continuous_id.add continuous_const
    exact hc.comp h
  · intro i
    have h : Continuous (fun z : ℝ => z + (i.val : ℝ) * q) :=
      continuous_id.add continuous_const
    have h' : Continuous (fun z : ℝ => z + (i.val : ℝ) * q + q) :=
      h.add continuous_const
    exact hc.comp h'

/-- Translation by one sector cycles the rows. Only the final row crosses
the chosen period, where both limits translate by the same angle. -/
theorem cutMoments_translate (hcut : ∀ t, cut (t + ((k : ℝ) + 1) * q) = cut t + T)
    (hp : ∀ j, Function.Periodic (f j) T) (z : ℝ) (i j : Fin (k + 1)) :
    cutMoments cut q f (z + q) i j = cutMoments cut q f z (finRotate (k + 1) i) j := by
  change (∫ x in cut (z + q + (i.val : ℝ) * q)..cut (z + q + (i.val : ℝ) * q + q), f j x) =
    ∫ x in cut (z + ((finRotate (k + 1) i).val : ℝ) * q)..
      cut (z + ((finRotate (k + 1) i).val : ℝ) * q + q), f j x
  by_cases hi : i = Fin.last k
  · subst i
    rw [finRotate_last, Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    have h₁ : z + q + (k : ℝ) * q = z + ((k : ℝ) + 1) * q := by ring
    have h₂ : z + q + (k : ℝ) * q + q = z + q + ((k : ℝ) + 1) * q := by ring
    rw [h₂, h₁, hcut z, hcut (z + q), ← intervalIntegral.integral_comp_add_right]
    simp only [show ∀ x, f j (x + T) = f j x from hp j]
  · rw [coe_finRotate_of_ne_last hi, Nat.cast_add, Nat.cast_one]
    rw [show z + q + (i.val : ℝ) * q = z + ((i.val : ℝ) + 1) * q by ring]

theorem cutMoments_row_cycle (hcut : ∀ t, cut (t + ((k : ℝ) + 1) * q) = cut t + T)
    (hp : ∀ j, Function.Periodic (f j) T) (i j : Fin (k + 1)) :
    cutMoments cut q f q i j = cutMoments cut q f 0 (finRotate (k + 1) i) j := by
  simpa only [zero_add] using cutMoments_translate hcut hp 0 i j

/-- An odd index forces a common nonzero vector annihilating the actual
matrix of integrals, without assuming any matrix identities. -/
theorem exists_zero_cutMoments (hk : Odd k) (hq : 0 ≤ q) (hc : Continuous cut)
    (hcut : ∀ t, cut (t + ((k : ℝ) + 1) * q) = cut t + T)
    (hf : ∀ j a b, IntervalIntegrable (f j) volume a b)
    (hp : ∀ j, Function.Periodic (f j) T) :
    ∃ z ∈ Set.Icc (0 : ℝ) q, ∃ c : Fin (k + 1) → ℝ, c ≠ 0 ∧
      ∀ i, ∑ j, cutMoments cut q f z i j * c j = 0 :=
  exists_zero_moments_of_row_cycle (Nat.succ_pos k) hk.add_one hq (cutMoments cut q f)
    (continuous_cutMoments hc hf).continuousOn (cutMoments_row_cycle hcut hp)

end SteklovOdd
