import CollatzDeltaOne.PrimeTransfer.Front
import CollatzDeltaOne.Positive.Windows.Central

/-! Carry the central rectangle estimate through to every component.
The histogram starts at the same D as the tail comparison. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Center
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Windows
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def cutoff : ℕ := 2^336
def start : ℕ := 100 * cutoff
def bound : ℝ := floorAt (TowardOne.Median.rank start)

private theorem from_fourth {D : ℕ} (hD : 500 ≤ D)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, D ≤ t → (t:ℝ)^6 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^6 * (99/100:ℝ)^n ≤ B)
    (hc : Rate.constant*A + Rate.constant*B ≤ 25*(D:ℝ)^4) :
    Component.Reserve (100*D) ∧
    ∃ δ : ℝ, floorAt (TowardOne.Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ Rate.constant := by unfold Rate.constant; positivity
  have hK : 0 ≤ Rate.tailCostAt 3 D A B := by unfold Rate.tailCostAt; positivity
  have hT := le_trans (by decide : 2 ≤ (50000:ℕ)) ht
  have hrate := Rate.linear_rate_from 3 hD he hg
  suffices hk : Rate.tailCostAt 3 D A B / ((100*D:ℕ):ℝ) ≤ 1/4 from
    ⟨Component.reserve_of_rate hT hK hk hrate, TowardOne.Median.close_at_rank hT hK hk hrate⟩
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [Rate.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

private theorem both : Component.Reserve start ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨hb,hg⟩ := geom_bound 6 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact from_fourth (D := cutoff) (by decide) (A := Central.total)
    (by unfold Central.total; positivity) hb Central.histogram hg Central.fourth_budget

theorem reserve : Component.Reserve start := both.1

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  ⟨floorAt_pos _, both.2⟩

theorem decimal :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^103)) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Checked.decimal_of_digits 103 (TowardOne.Median.rank start) (by decide) density.2

theorem gain : Front.bound < bound :=
  Improved.floor_gain (r := TowardOne.Median.rank start)
    (s := TowardOne.Median.rank Front.start) (by decide)

#print axioms reserve
#print axioms density
#print axioms decimal
#print axioms gain
end CollatzDeltaOne.PrimeTransfer.Center
end
