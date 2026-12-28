import GGHResidualPhysical.Spine.Gronwall
import GGHResidualPhysical.Spine.Lattice

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Scale
variable {X : Scale S H W Z} {a : S} {n : ℕ} {t s : ℝ}
  {i j : Option (ℝ → Z)} {v w : Trace H}

/-- BX02, BX03 and BX12. The equations below are spatial estimates and the
two instances of the trace identity (7). No uniqueness, survival, comparison
bound or charge assertion occurs here. -/
structure Forms (X : Scale S H W Z) where
  K : ℝ
  L : ℝ
  Lpos : 0 ≤ L
  pair : Z →L[ℝ] W →L[ℝ] ℝ
  dual : ∀ f u, pair f u ≤ ‖f‖ * ‖u‖
  elliptic : ∀ u, X.ν/2 * ‖u‖^2 ≤ pair (X.graph.L u) u
  bilinear : ∀ (u z : W) (p q : H), X.D u = X.incl p → X.D z = X.incl q →
    ‖X.B u z‖ ≤ K * ‖p‖ * ‖q‖
  critical : ∀ (u : W) (p : H), X.D u = X.incl p →
    ‖X.B u u‖^2 ≤ L^2 * X.χ p ^ 2 * Real.sqrt (‖p‖^2) * ‖u‖
  single : ∀ (t : ℝ) (v : Trace H), X.Strong t v →
    Balance v.Y (fun x => 2 * pair (deriv (X.chart.state v) x) (X.chart.high v x)) t
  diff : ∀ (s t : ℝ) (v w : Trace H), X.Strong t v → X.Strong s w → s ≤ t →
    Balance (v.gap w) (fun x => 2 * pair (deriv (X.chart.state w) x - deriv (X.chart.state v) x)
      (X.chart.high w x - X.chart.high v x)) s

namespace Forms
variable (F : Forms X)

def C := max ((6 / X.ν) * max 1 (4 * F.K^2)) ((27/2) * F.L^4)

theorem Cpos : 0 < F.C := lt_of_lt_of_le
  (mul_pos (div_pos (by norm_num) X.positive) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  (le_max_left _ _)

theorem constants : 6 ≤ F.C * X.ν ∧ 24 * F.K^2 ≤ F.C * X.ν := by
  have hc : 6 * max 1 (4 * F.K^2) ≤ F.C * X.ν := by
    calc
      _ = 6 / X.ν * max 1 (4 * F.K^2) * X.ν := by field_simp [X.positive.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) X.positive.le
  constructor <;> linarith only [hc, le_max_left (1:ℝ) (4 * F.K^2), le_max_right (1:ℝ) (4 * F.K^2)]

theorem convection {u z : W} {p q : H} (hu : X.D u = X.incl p) (hz : X.D z = X.incl q) :
    ‖X.B z z - X.B u u‖ ≤ 2 * F.K * ‖p‖ * ‖q-p‖ + F.K * ‖q-p‖^2 := by
  have hd : X.D (z-u) = X.incl (q-p) := by rw [map_sub, hz, hu, map_sub]
  have e : X.B z z - X.B u u =
      X.B u (z-u) + X.B (z-u) u + X.B (z-u) (z-u) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans
    (add_le_add (F.bilinear _ _ _ _ hu hd) (F.bilinear _ _ _ _ hd hu)))
    (F.bilinear _ _ _ _ hd hd)).trans_eq ?_
  ring

theorem point_diff {u z : W} {p q : H} {du dz f g : Z}
    (hu : X.D u = X.incl p) (hz : X.D z = X.incl q)
    (eu : du + X.graph.L u + X.B u u = f) (ez : dz + X.graph.L z + X.B z z = g)
    (hs : ‖q-p‖^2 ≤ 1) :
    2 * F.pair (dz-du) (z-u) ≤ F.C * ‖g-f‖^2 + F.C * (1 + ‖p‖^2) * ‖q-p‖^2 := by
  have e : dz-du + X.graph.L (z-u) = (g-f) - (X.B z z - X.B u u) := by
    rw [← ez, ← eu, map_sub]
    abel
  have hp := F.dual (dz-du + X.graph.L (z-u)) (z-u)
  rw [map_add, ContinuousLinearMap.add_apply, e] at hp
  have hnorm := (norm_sub_le (g-f) (X.B z z - X.B u u)).trans
    (add_le_add le_rfl (F.convection hu hz))
  have hi : (2 * F.pair (dz-du) (z-u))/2 + X.ν/2 * ‖z-u‖^2 ≤
      (‖g-f‖ + 2 * F.K * ‖p‖ * ‖q-p‖ + F.K * ‖q-p‖^2) * ‖z-u‖ := by
    linarith only [F.elliptic (z-u), hp, mul_le_mul_of_nonneg_right hnorm (norm_nonneg (z-u))]
  have hd := difference_absorb X.positive F.constants.1 F.constants.2 hi
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖q-p‖)) F.Cpos.le
  nlinarith only [hd, hmul, mul_nonneg X.positive.le (sq_nonneg ‖z-u‖)]

theorem point_single {u : W} {p : H} {du : Z} (hu : X.D u = X.incl p)
    (eu : du + X.graph.L u + X.B u u = 0) :
    2 * F.pair du u ≤ F.C * (X.ν^3)⁻¹ * X.χ p ^ 4 * ‖p‖^2 := by
  have e : du + X.graph.L u = -X.B u u := eq_neg_of_add_eq_zero_left eu
  have hp := F.dual (du + X.graph.L u) u
  rw [map_add, ContinuousLinearMap.add_apply, e, norm_neg] at hp
  have hi : (2 * F.pair du u)/2 + X.ν/2 * ‖u‖^2 ≤ ‖X.B u u‖ * ‖u‖ := by
    linarith only [hp, F.elliptic u]
  have hb : ‖X.B u u‖^2 ≤ F.L^2 * |X.χ p|^2 * Real.sqrt (‖p‖^2) * ‖u‖ := by
    rw [sq_abs]; exact F.critical u p hu
  have h := Lattice.critical_absorb X.positive F.Lpos (abs_nonneg _) (sq_nonneg _)
    (norm_nonneg _) hb hi
  have h4 : |X.χ p| ^ 4 = X.χ p ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul |X.χ p| 2 2, pow_mul (X.χ p) 2 2, sq_abs]
  rw [h4] at h
  have hv := X.positive
  have he : (27/2) * F.L^4 ≤ F.C := le_max_right _ _
  apply (mul_le_mul_iff_right₀ (pow_pos hv 3)).mp
  calc
    _ ≤ X.ν^3 * (2 * F.pair du u + X.ν/2 * ‖u‖^2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ ≤ _ := h
    _ ≤ F.C * X.χ p ^ 4 * ‖p‖^2 := by gcongr
    _ = _ := by field_simp [hv.ne']

end Forms
end Scale
end GGHResidualPhysical
end
