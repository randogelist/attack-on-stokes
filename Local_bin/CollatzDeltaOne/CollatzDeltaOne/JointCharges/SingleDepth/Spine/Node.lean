import CollatzDeltaOne.JointCharges.SingleDepth.Spine.Persistence
import CollatzDeltaOne.JointCharges.Prefix
import CollatzDeltaOne.Positive.Cubic.Spine.Fiber
import CollatzDeltaOne.GoodPaths.Core

/-!
Keep the actual endpoint y, charging 1/y instead of a uniform
lower bound depending on how long it takes y to reach 4.
The finite test is an integer sum over binary words.
-/
noncomputable section
namespace CollatzDeltaOne.JointCharges.SingleDepth
open Finset Filter Topology CollatzAP CollatzUniformPrefixBound CollatzDeltaOne.Positive
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def tickets (m d y : ℕ) : ℕ :=
  ∑ w ∈ good m, ∑ u : Word d,
    if 2^(d+m)*y ≡ 2^d * offset w + 3^wt w * offset u [MOD 3^(wt u + wt w)]
    then 3^(wt u + wt w) else 0

private theorem cut_tickets (m d y : ℕ) :
    cut m d y = (tickets m d y : ℝ) / 2^(d+m) := by
  unfold cut readout extend probe tickets
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun u _ => ?_
  split_ifs <;> simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_div]

def Paid (y : ℕ) : Prop :=
  3 * 2^depth ≤ 10 * tickets (depth-depth/100) (depth/100) y

private theorem translate (t y : ℕ) :
    3 * 2^t ≤ 10 * tickets (t-t/100) (t/100) y ↔ 3/10 ≤ value t y := by
  rw [value, cut_tickets, Nat.add_sub_of_le (Nat.div_le_self t 100)]
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 10) (by positivity), mul_comm _ (10:ℝ)]
  norm_cast

theorem paid_iff (y : ℕ) : Paid y ↔ 3/10 ≤ value depth y := translate depth y

/-- A fixed endpoint in the inverse tree determines a subset of a later
layer. Different legal words at that endpoint represent different starts. -/
private theorem node_price (t y k : ℕ) (ho : orbit k y = 4) :
    value t y / (y:ℝ) ≤ Inverse.mass (k+t) := by
  have hy : 0 < y := Inverse.layer_positive ((Inverse.mem_layer_iff k y).mpr ho)
  have he : mass (univ : Finset (Word t)) y = Inverse.atNode t y := by
    refine Eq.trans ?_ (Cubic.word_sum t y hy)
    unfold mass
    refine sum_congr rfl ?_
    intro w _
    have hl : Legal y w ↔ Cubic.legal w y := Iff.rfl
    simp only [hl]
  have sub : GoodPaths.fiber t y ⊆ Inverse.layer (k+t) := by
    intro n hn
    rw [Inverse.mem_layer_iff, orbit_add, GoodPaths.fiber_eq hn, ho]
  have hprice : Inverse.atNode t y / (y:ℝ) ≤
      ∑ n ∈ GoodPaths.fiber t y, (n:ℝ)⁻¹ := by
    unfold Inverse.atNode GoodPaths.fiber
    rw [sum_div]
    refine sum_le_sum ?_
    intro n hn
    obtain ⟨hn',hny⟩ := GoodPaths.mem_fiber.mp hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn'
    have hq : (0:ℝ) < y := by exact_mod_cast hy
    have hh := Inverse.affine_le t n
    rw [hny] at hh
    rw [Inverse.factor, div_le_iff₀ hq, mul_comm ((n:ℝ)⁻¹), ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) hp, mul_comm (y:ℝ)]
    exact_mod_cast hh
  refine (div_le_div_of_nonneg_right ((value_upper t y).trans_eq he)
      (Nat.cast_nonneg y)).trans (hprice.trans ?_)
  exact sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n))

theorem node_bound {δ : ℝ} (hd : HasDensity δ) {y k : ℕ}
    (ho : orbit k y = 4) (hp : Paid y) :
    (1/4:ℝ) / y ≤ δ * drift := by
  have hs : Tendsto share atTop (𝓝 δ) := by
    unfold HasDensity at hd
    simpa only [share, hit, Prefix.count_eq_prefix] using hd
  obtain ⟨A,ha,_,_,hl⟩ := density_limit
  have he : δ * drift = A :=
    ((div_eq_iff drift_pos.ne').mp (tendsto_nhds_unique hl hs)).symm
  rw [he]
  apply ge_of_tendsto ha
  filter_upwards [eventually_ge_atTop (k+depth)] with n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  exact (div_le_div_of_nonneg_right (persist ((paid_iff y).mp hp)
    (show depth ≤ t by omega)) (Nat.cast_nonneg y)).trans (node_price t y k ho)

/-- This condition is bounded in both the start and the orbit length. -/
def Witness (h : ℕ) : Prop :=
  ∃ y : ℕ, y ≤ 2^h ∧ ∃ k : ℕ, k ≤ h ∧ orbit k y = 4 ∧ Paid y

theorem from_node {δ : ℝ} (hd : HasDensity δ) {h y k : ℕ}
    (hy : y ≤ 2^h) (ho : orbit k y = 4) (hp : Paid y) :
    (3:ℝ) / 2^(h+1) ≤ δ := by
  have hyp : 0 < y := Inverse.layer_positive ((Inverse.mem_layer_iff k y).mpr ho)
  have hu : (y:ℝ) ≤ 2^h := by exact_mod_cast hy
  have hh : (1/4:ℝ) / 2^h ≤ δ * drift :=
    (div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hyp) hu).trans
      (node_bound hd ho hp)
  have hf : drift ≤ 1/6 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  apply le_of_mul_le_mul_right _ drift_pos
  refine (mul_le_mul_of_nonneg_left hf (show (0:ℝ) ≤ 3 / 2^(h+1) by positivity)).trans ?_
  rw [pow_succ]
  refine le_trans (le_of_eq ?_) hh
  field_simp <;> ring

theorem from_witness {δ : ℝ} (hd : HasDensity δ) {h : ℕ} (hw : Witness h) :
    (3:ℝ) / 2^(h+1) ≤ δ := by
  obtain ⟨y,hy,k,_,ho,hp⟩ := hw
  exact from_node hd hy ho hp

end CollatzDeltaOne.JointCharges.SingleDepth
end
