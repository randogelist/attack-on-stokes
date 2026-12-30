import CollatzDeltaOne.PrimeTransfer.Improved
import CollatzDeltaOne.Positive.Windows.Staged

/-! Reuse the staged tenth moment and take the least integer satisfying
its sixth-power budget. The positivity bound and all component gaps
then use the very same reserve and median rank. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Front
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Windows
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def cutoff : ℕ :=
  261872971470671544053652023643465524995599202330091814612072397126029548906358764138121856054436902341991733785965306399798100138766352267

def start : ℕ := 100 * cutoff
def bound : ℝ := floorAt (TowardOne.Median.rank start)
def cost : ℝ := Rate.constant * Staged.total + Rate.constant * geom 8 (99/100)

theorem tight :
    cost ≤ 25 * (cutoff:ℝ)^6 ∧ 25 * ((cutoff:ℝ)-1)^6 < cost := by
  norm_num [cutoff, cost, Staged.total, Rate.constant, geom,
    ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

theorem least {D : ℕ} (h : cost ≤ 25 * (D:ℝ)^6) : cutoff ≤ D := by
  by_contra! hlt
  have hh : (D:ℝ) + 1 ≤ (cutoff:ℝ) := by exact_mod_cast (show D+1 ≤ cutoff from hlt)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg D : (0:ℝ) ≤ D) (le_sub_iff_add_le.mpr hh) 6
  exact (not_le_of_gt tight.2) (h.trans (mul_le_mul_of_nonneg_left hp (by norm_num)))

private theorem from_sixth {D : ℕ} (hD : 500 ≤ D) (hl : 3^128 ≤ D)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 3^128 ≤ t → (t:ℝ)^8 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^8 * (99/100:ℝ)^n ≤ B)
    (hc : Rate.constant*A + Rate.constant*B ≤ 25*(D:ℝ)^6) :
    Component.Reserve (100*D) ∧
    ∃ δ : ℝ, floorAt (TowardOne.Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ Rate.constant := by unfold Rate.constant; positivity
  have hK : 0 ≤ Rate.tailCostAt 5 D A B := by unfold Rate.tailCostAt; positivity
  have hT := le_trans (by decide : 2 ≤ (50000:ℕ)) ht
  have hrate := Rate.linear_rate_at 5 hD hl he hg
  suffices hk : Rate.tailCostAt 5 D A B / ((100*D:ℕ):ℝ) ≤ 1/4 from
    ⟨Component.reserve_of_rate hT hK hk hrate, TowardOne.Median.close_at_rank hT hK hk hrate⟩
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [Rate.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

private theorem both : Component.Reserve start ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := Staged.histogram
  obtain ⟨hb, hg⟩ := geom_bound 8 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact from_sixth (D := cutoff) (by decide) (by decide) ha hb he hg tight.1

theorem reserve : Component.Reserve start := both.1

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  ⟨floorAt_pos _, both.2⟩

theorem decimal :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^139)) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Checked.decimal_of_digits 139 (TowardOne.Median.rank start) (by decide) density.2

theorem gain : Staged.bound < bound :=
  Improved.floor_gain (r := TowardOne.Median.rank start)
    (s := TowardOne.Median.rank Staged.start) (by decide)

#print axioms tight
#print axioms least
#print axioms reserve
#print axioms density
#print axioms decimal
#print axioms gain
end CollatzDeltaOne.PrimeTransfer.Front
end
