import HLChan.Signed599.Spine.Blocks
import HLChan.Signed599.Spine.Arithmetic
import HLChan.Signed599.Spine.Raw
import HLChan.Signed599.Spine.Mesh

/-! Explicit boundary between the arithmetic reduction and the estimates still
to be formalized. No field mentions the signed hypothesis, WX01, or the
Hardy–Littlewood conclusions. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter
open scoped Classical

namespace MasterPackage.HardyLittlewood.Signed599

def theta (i : ℕ) : ℝ := (numerator i : ℝ) / (denominator i : ℝ)
def step (θ : ℝ) : ℝ := θ / 160
def ceilingAt (s : ℕ) (θ : ℝ) : ℝ := max 0 (1 - (s : ℝ) * step θ)

/-- Level zero only starts the induction. Every subsequent level controls
the ordinary Chan square on each fixed rational width. -/
def Level (s : ℕ) : Prop :=
  0 < s → ∀ k : ℕ, 2 ≤ k → ∀ m j : ℕ, 0 < j → j ≤ m →
    FixedBox k m j (ceilingAt s ((j : ℝ) / m))

def AllRows (s : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop,
      (rawEnergy i N : ℝ) ≤ C * (lengthX i N : ℝ) ^ (ceilingAt s (theta i) + (rho i + ε))

def ProjectedHits (s i : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ EventuallyHits i fun N =>
    (projected i N : ℝ) ≤ C * (lengthX i N : ℝ) ^ (ceilingAt s (theta i) + 3 * nu i)

/-- The mask comparison (549) with κ=1/160 and an explicit star loss. -/
def Mask549 : Prop :=
  ∀ i : ℕ, 0 < i → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop,
      |(V565 i N : ℝ) - (projected i N : ℝ)| ≤
        C * ((lengthX i N : ℝ) ^ (ε - step (theta i)) * (rawEnergy i N : ℝ) +
          (lengthX i N : ℝ) ^ (rho i + ε))

/-- The estimates behind (598) before and after restoring (531). -/
structure Pruning : Prop where
  cancellation : Cost removed
  anchors : ∀ flag : Bool, Cost (boundary flag)

/-- These are proof obligations. The recovery field includes the analytic
descent from a dense set of projected orders and the passage to ordinary
moments. It is the major missing part of the transfer. -/
structure Inputs : Prop where
  pruning : Pruning
  masks : Mask549
  rows : ∀ s : ℕ, Level s → AllRows s
  recovery : ∀ s : ℕ, 0 < s → DenseIndices (ProjectedHits s) → Level s

theorem step_pos {θ : ℝ} (hθ : 0 < θ) : 0 < step θ := by
  unfold step
  positivity

theorem theta_pos (i : ℕ) : 0 < theta i := by
  unfold theta numerator denominator
  positivity

theorem ceiling_nonneg (s : ℕ) (θ : ℝ) : 0 ≤ ceilingAt s θ := le_max_left _ _

theorem ceiling_step (s : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ceilingAt s θ - step θ ≤ ceilingAt (s + 1) θ := by
  have hp := step_pos hθ
  unfold ceilingAt
  rw [Nat.cast_add, Nat.cast_one, sub_le_iff_le_add]
  apply max_le
  · exact add_nonneg (le_max_left _ _) hp.le
  · have h := le_max_right (0 : ℝ) (1 - ((s : ℝ) + 1) * step θ)
    linarith only [h]

theorem ceiling_zero {θ : ℝ} (hθ : 0 < θ) :
    ∃ s : ℕ, 0 < s ∧ ceilingAt s θ = 0 := by
  have hp := step_pos hθ
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / step θ)
  have hs' : 0 < (s : ℝ) := (one_div_pos.mpr hp).trans hs
  refine ⟨s, by exact_mod_cast hs', ?_⟩
  exact max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ hp).mp hs).le)

end MasterPackage.HardyLittlewood.Signed599
end
