import Spine.Bridges.CriticalKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
namespace AttackOnStokes.Bridges.LatticeCriticalKernel
open MeasureTheory Set Metric FourierTrace CriticalKernel
open scoped ENNReal
noncomputable section
abbrev G (n : ℕ) := Fin n → ℤ
def point {n : ℕ} (a : G n) : Euclidean n := WithLp.toLp 2 (fun i => (a i:ℝ))
@[simp] theorem point_zero {n : ℕ} : point (0:G n)=0 := by ext i; simp [point]
@[simp] theorem point_sub {n : ℕ} (x y : G n) : point (x-y)=point x-point y := by ext i; simp [point]

private theorem gap {n : ℕ} {a : G n} (ha : a≠0) : 1 ≤ ‖point a‖ := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by by_contra! h; exact ha (funext h)
  have h : (1:ℤ) ≤ |a i| := by have := abs_pos.mpr hi; omega
  have H := PiLp.norm_apply_le (point a) i
  exact (show 1 ≤ ‖point a i‖ from by change (1:ℝ) ≤ ‖(a i:ℝ)‖; rw [Real.norm_eq_abs,← Int.cast_abs]; exact_mod_cast h).trans H

private def cell {n : ℕ} (a : G n) := ball (point a) (1/4:ℝ)
private theorem disjoint_cells {n : ℕ} : Pairwise (fun i j : G n => Disjoint (cell i) (cell j)) := by
  intro i j h; apply ball_disjoint_ball
  rw [dist_eq_norm,← point_sub]
  linarith [gap (sub_ne_zero.mpr h)]

private def mass (n : ℕ) := volume.real (ball (0:Euclidean n) (1/4:ℝ))
private theorem positive_mass (n : ℕ) : 0 < mass n := by
  exact ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num : 0 < (1/4:ℝ))).ne' measure_ball_lt_top.ne
private theorem cell_mass {n : ℕ} (a : G n) : volume.real (cell a)=mass n := by
  rw [cell,mass,Measure.real,Measure.real,Measure.addHaar_ball_center]

private theorem dominates {n : ℕ} {a y : Euclidean n} (h : 1 ≤ ‖a‖) (hy : dist y a < 1/4) :
    (length a)⁻¹ ≤ 2*(length y)⁻¹ := by
  rw [dist_eq_norm] at hy
  have h1 := norm_sub_norm_le y a
  have h2 := norm_sub_norm_le a y
  rw [norm_sub_rev a y] at h2
  have hy' : 0 < ‖y‖ := by linarith
  have h3 : ‖y‖ ≤ 2*‖a‖ := by linarith
  unfold length
  have ha' : 0 < ‖a‖ := by linarith
  field_simp [Real.pi_pos.ne',ha'.ne',hy'.ne']; nlinarith [Real.pi_pos]

private theorem kernel_on_cell {n : ℕ} (p : ℕ) (hp : 0<p) (z k : G n) {y : Euclidean n} (hy : y ∈ cell k) :
    physical p (point z) (point k) ≤ 2^(2*p)*physical p (point z) y := by
  by_cases hk : k=0
  · subst k; simp [physical,length,zero_pow hp.ne']; positivity
  by_cases hzk : z=k
  · subst z; simp [physical,length,zero_pow hp.ne']; positivity
  have h1 := dominates (gap hk) (show dist y (point k)<1/4 from hy)
  have hn : 1 ≤ ‖point z-point k‖ := by rw [← point_sub]; exact gap (sub_ne_zero.mpr hzk)
  have hdist : dist (point z-y) (point z-point k) < 1/4 := by
    change dist y (point k) < 1/4 at hy
    rw [dist_comm] at hy
    simpa [dist_eq_norm] using hy
  have h2 := dominates hn hdist
  have H := mul_le_mul (pow_le_pow_left₀ (by unfold length; positivity) h1 p) (pow_le_pow_left₀ (by unfold length; positivity) h2 p)
    (by unfold length; positivity) (by unfold length; positivity)
  change _ ≤ (2:ℝ)^(2*p)*((length y)⁻¹^p*(length (point z-y))⁻¹^p)
  apply H.trans_eq; simp only [show 2*p=p+p by omega,pow_add,mul_pow]; ring

/-- Dominate the full nonzero lattice sum by integrating on disjoint
radius-1/4 balls. Both singular lattice summands vanish exactly. -/
theorem sum_bound (d : ℕ) (z : G (d+3)) (hz : z ≠ 0) :
    let F := physical (d+2) (point z)
    Summable (fun k : G (d+3) => F (point k)) ∧
      mass (d+3) * (∑' k : G (d+3), F (point k)) ≤ 2^(2*(d+2))*(∫ x, F x) := by
  let F := physical (d+2) (point z)
  have hp : point z ≠ 0 := norm_ne_zero_iff.mp (by linarith [gap hz] : ‖point z‖≠0)
  have hi : Integrable F volume := ((euclidean_kernel d).2 _ hp).1
  have pos (x : Euclidean (d+3)) : 0 ≤ F x := by dsimp [F,physical,length]; positivity
  let A := (2:ℝ)^(2*(d+2))
  have A0 : 0 ≤ A := by dsimp [A]; positivity
  let H (x : Euclidean (d+3)) := A*F x
  have hH : Integrable H volume := hi.const_mul A
  have J := hasSum_integral_iUnion (fun k : G (d+3) => (measurableSet_ball : MeasurableSet (cell k))) disjoint_cells (μ:=volume) (f:=H) hH.integrableOn
  have local' (k : G (d+3)) : mass (d+3)*F (point k) ≤ ∫ x in cell k, H x := by
    have B := setIntegral_mono_on (s:=cell k) (integrableOn_const (measure_ball_lt_top.ne)) hH.integrableOn measurableSet_ball
      (fun x hx => kernel_on_cell (d+2) (by omega) z k hx)
    simpa only [setIntegral_const,smul_eq_mul,cell_mass] using B
  have S := Summable.of_nonneg_of_le (fun k => mul_nonneg (positive_mass _).le (pos (point k))) local' J.summable
  have S' := (summable_mul_left_iff (positive_mass _).ne').mp S
  refine ⟨S',?_⟩
  change mass (d+3)*(∑' k : G (d+3), F (point k)) ≤ A*(∫ x, F x)
  rw [← tsum_mul_left,← integral_const_mul]
  exact ((S.tsum_le_tsum local' J.summable).trans_eq J.tsum_eq).trans (setIntegral_le_integral hH (.of_forall fun x => mul_nonneg A0 (pos x)))

def constantSq (d : ℕ) := sSup (Set.range fun z : {z : G (d+3) // z ≠ 0} =>
    (length (point z.1))^(d+1) * ∑' k : G (d+3), physical (d+2) (point z.1) (point k))

theorem lattice_kernel (d : ℕ) :
    BddAbove (Set.range fun z : {z : G (d+3) // z≠0} => (length (point z.1))^(d+1)*∑' k : G (d+3), physical (d+2) (point z.1) (point k)) ∧
    ∀ z : G (d+3), z ≠ 0 → Summable (fun k : G (d+3) => physical (d+2) (point z) (point k)) ∧
      (length (point z))^(d+1)*(∑' k : G (d+3), physical (d+2) (point z) (point k)) ≤ constantSq d := by
  let A := (2:ℝ)^(2*(d+2))
  have bp := positive_mass (d+3)
  have bounds : BddAbove (Set.range fun z : {z : G (d+3) // z≠0} => (length (point z.1))^(d+1)*∑' k : G (d+3), physical (d+2) (point z.1) (point k)) := by
    refine ⟨A*CriticalKernel.constantSq d/mass (d+3),?_⟩
    rintro _ ⟨z,rfl⟩; apply (le_div_iff₀ bp).mpr
    have ha := (sum_bound d z.1 z.2).2
    have hz : point z.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [gap z.2] : ‖point z.1‖≠0)
    have hc := ((euclidean_kernel d).2 _ hz).2
    have left := mul_le_mul_of_nonneg_left ha (by unfold length; positivity : 0 ≤ (length (point z.1))^(d+1))
    have right := mul_le_mul_of_nonneg_left hc (by dsimp [A]; positivity : 0 ≤ A)
    dsimp only [A] at right ⊢
    linarith only [left,right]
  refine ⟨bounds,fun z hz => ⟨(sum_bound d z hz).1,le_csSup bounds ⟨⟨z,hz⟩,rfl⟩⟩⟩
#print axioms lattice_kernel
end
end AttackOnStokes.Bridges.LatticeCriticalKernel