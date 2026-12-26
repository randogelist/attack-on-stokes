import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

/-! Interior triples can be approximated simultaneously on a common mesh.
The floor convention approaches each point from below. -/

namespace SteklovOdd

open Filter

noncomputable def meshIndex (x : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) * x⌋₊

noncomputable def meshPoint (n i : ℕ) : ℝ := (i : ℝ) / (n : ℝ)

theorem tendsto_mesh {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => meshPoint n (meshIndex x n)) atTop (nhds x) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - a))
    filter_upwards [eventually_gt_atTop N] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le N).trans_lt hn)
    have h : 1 < (n : ℝ) * (x - a) :=
      (div_lt_iff₀ (sub_pos.mpr ha)).mp (hN.trans (Nat.cast_lt.mpr hn))
    unfold meshPoint meshIndex
    apply (lt_div_iff₀ hn').mpr
    linarith only [h, Nat.lt_floor_add_one ((n : ℝ) * x)]
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    unfold meshPoint meshIndex
    refine lt_of_le_of_lt ((div_le_iff₀ hn').mpr ?_) ha
    rw [mul_comm x]
    exact Nat.floor_le (mul_nonneg hn'.le hx.1.le)

theorem eventually_mesh_order {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hz : z < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < meshIndex x n ∧ meshIndex x n < meshIndex y n ∧
      meshIndex y n < meshIndex z n ∧ meshIndex z n < n := by
  have tx := tendsto_mesh (x := x) ⟨hx, hxy.trans (hyz.trans hz)⟩
  have ty := tendsto_mesh (x := y) ⟨hx.trans hxy, hyz.trans hz⟩
  have tz := tendsto_mesh (x := z) ⟨(hx.trans hxy).trans hyz, hz⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), (tendsto_order.mp tx).1 0 hx,
    tx.eventually_lt ty hxy, ty.eventually_lt tz hyz, (tendsto_order.mp tz).2 1 hz]
    with n hn h₀ h₁ h₂ h₃
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold meshPoint at h₀ h₁ h₂ h₃
  refine ⟨Nat.cast_pos.mp (show (0 : ℝ) < meshIndex x n from ?_),
    Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hn').mp h₁),
    Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hn').mp h₂),
    Nat.cast_lt.mp (show (meshIndex z n : ℝ) < n from ?_)⟩
  · simpa only [zero_mul] using (lt_div_iff₀ hn').mp h₀
  · simpa only [one_mul] using (div_lt_iff₀ hn').mp h₃

end SteklovOdd
