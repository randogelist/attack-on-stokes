import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Window

/-!
# WX-05. The grid in coordinates centered at a pole

At fixed y use t = y + ηu. Consecutive samples in u are h/η apart.
A half-open cell determines exactly one integer even on a mesh boundary.
The finite cutoff is retained in the step function.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter MeasureTheory
open scoped Topology

theorem degree_ge_one (X : ℕ) : (1 : ℝ) ≤ degree X := by
  exact_mod_cast (show 1 ≤ degree X from le_max_left _ _)

theorem degree_pos (X : ℕ) : 0 < (degree X : ℝ) :=
  zero_lt_one.trans_le (degree_ge_one X)

theorem mesh_pos (X : ℕ) : 0 < mesh X :=
  one_div_pos.mpr (pow_pos (degree_pos X) _)

theorem eta_pos (X : ℕ) : 0 < eta X :=
  one_div_pos.mpr (mul_pos (by norm_num) (degree_pos X))

theorem degree_atTop : Tendsto degree atTop atTop := by
  have h : Tendsto (fun X : ℕ => ⌊Real.sqrt (Real.log (X : ℝ))⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  exact tendsto_atTop_mono (g := degree) (fun _ => le_max_right 1 _) h

theorem degree_grows : Tendsto (fun X => (degree X : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp degree_atTop

theorem eta_tendsto : Tendsto eta atTop (𝓝 0) := by
  have h : Tendsto (fun X => (4 : ℝ) * (degree X : ℝ)) atTop atTop :=
    degree_grows.const_mul_atTop (by norm_num)
  change Tendsto (fun X => (1 : ℝ) / (4 * (degree X : ℝ))) atTop (𝓝 0)
  simp_rw [one_div]
  exact h.inv_tendsto_atTop

theorem mesh_ratio (X : ℕ) : mesh X / eta X = 4 * (degree X : ℝ)⁻¹ := by
  have hd := (degree_pos X).ne'
  unfold mesh eta
  field_simp <;> ring

theorem ratio_tendsto : Tendsto (fun X => mesh X / eta X) atTop (𝓝 0) := by
  simp_rw [mesh_ratio]
  simpa only [Pi.inv_apply, mul_zero] using degree_grows.inv_tendsto_atTop.const_mul 4

theorem ratio_le (X : ℕ) : mesh X / eta X ≤ 4 := by
  rw [mesh_ratio, ← div_eq_mul_inv, div_le_iff₀ (degree_pos X)]
  linarith [degree_ge_one X]

def node (X : ℕ) (k : ℤ) : ℝ := (k : ℝ) * mesh X

theorem mem_indices {X : ℕ} {k : ℤ} :
    k ∈ indices X ↔ |node X k| ≤ (degree X : ℝ) := by
  have hd := pow_pos (degree_pos X) 2
  rw [indices, Finset.mem_Icc, node, mesh, ← div_eq_mul_one_div, abs_div,
    abs_of_pos hd, div_le_iff₀ hd]
  rw [show (degree X : ℝ) * (degree X : ℝ)^2 = (degree X : ℝ)^3 by ring, abs_le]
  rw [← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ)]
  simp only [Int.cast_neg, Int.cast_pow, Int.cast_natCast]

namespace PoleGrid

def scaled (X : ℕ) (y : ℝ) (k : ℤ) : ℝ := (node X k - y) / eta X

def cell (X : ℕ) (y : ℝ) (k : ℤ) : Set ℝ :=
  Set.Ico (scaled X y k) (scaled X y k + mesh X / eta X)

def index (X : ℕ) (y u : ℝ) : ℤ := ⌊(y + eta X * u) / mesh X⌋

theorem mem_cell {X : ℕ} {y u : ℝ} {k : ℤ} :
    u ∈ cell X y k ↔ index X y u = k := by
  rw [cell, Set.mem_Ico, scaled, ← add_div, index, Int.floor_eq_iff,
    div_le_iff₀ (eta_pos X), lt_div_iff₀ (eta_pos X),
    le_div_iff₀ (mesh_pos X), div_lt_iff₀ (mesh_pos X)]
  unfold node
  constructor
  · rintro ⟨hl, hr⟩
    constructor <;> linarith
  · rintro ⟨hl, hr⟩
    constructor <;> linarith

theorem bracket (X : ℕ) (y u : ℝ) :
    scaled X y (index X y u) ≤ u ∧ u < scaled X y (index X y u) + mesh X / eta X :=
  mem_cell.mpr rfl

theorem scaled_tendsto (y u : ℝ) :
    Tendsto (fun X => scaled X y (index X y u)) atTop (𝓝 u) := by
  have hl : Tendsto (fun X => u - mesh X / eta X) atTop (𝓝 u) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := u)).sub ratio_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun X => sub_le_iff_le_add.mpr (bracket X y u).2.le)
    (fun X => (bracket X y u).1)

theorem node_tendsto (y u : ℝ) :
    Tendsto (fun X => node X (index X y u)) atTop (𝓝 y) := by
  have h := (tendsto_const_nhds (x := y)).add (eta_tendsto.mul (scaled_tendsto y u))
  rw [zero_mul, add_zero] at h
  refine h.congr' (Eventually.of_forall fun X => ?_)
  rw [scaled, mul_div_cancel₀ _ (eta_pos X).ne']
  ring

theorem eventually_inside (y u : ℝ) : ∀ᶠ X in atTop, index X y u ∈ indices X := by
  filter_upwards [(node_tendsto y u).abs.eventually (gt_mem_nhds (lt_add_one |y|)),
    degree_grows.eventually (eventually_ge_atTop (|y| + 1))] with X ht hd
  exact mem_indices.mpr (ht.le.trans hd)

/-- A finite step function, extended by zero beyond the sampled cells. -/
def steps (X : ℕ) (y : ℝ) (w : ℤ → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ indices X, (cell X y k).indicator (fun _ => w k) u

theorem steps_eq (X : ℕ) (y : ℝ) (w : ℤ → ℝ) (u : ℝ) :
    steps X y w u = if index X y u ∈ indices X then w (index X y u) else 0 := by
  unfold steps
  by_cases hi : index X y u ∈ indices X
  · rw [if_pos hi, Finset.sum_eq_single_of_mem _ hi,
      Set.indicator_of_mem (mem_cell.mpr rfl)]
    intro k _ hne
    exact Set.indicator_of_notMem (fun h => hne (mem_cell.mp h).symm) _
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (fun h => hi ?_) _
    exact (mem_cell.mp h).symm ▸ hk

theorem piece_integrable (X : ℕ) (y : ℝ) (w : ℤ → ℝ) (k : ℤ) :
    Integrable ((cell X y k).indicator (fun _ => w k)) := by
  unfold cell
  exact (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)

theorem steps_integrable (X : ℕ) (y : ℝ) (w : ℤ → ℝ) :
    Integrable (steps X y w) :=
  integrable_finsetSum (indices X) (f := fun k => (cell X y k).indicator (fun _ => w k))
    (fun k _ => piece_integrable X y w k)

theorem integral_steps (X : ℕ) (y : ℝ) (w : ℤ → ℝ) :
    (∫ u : ℝ, steps X y w u) = (mesh X / eta X) * ∑ k ∈ indices X, w k := by
  have hp := (div_pos (mesh_pos X) (eta_pos X)).le
  unfold steps
  rw [integral_finsetSum (indices X) (f := fun k => (cell X y k).indicator (fun _ => w k))
    (fun k _ => piece_integrable X y w k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cell, integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le (le_add_of_nonneg_right hp), add_sub_cancel_left, smul_eq_mul]

end PoleGrid

end Secondgen.Admission.OddURH.WX05

end
