import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Undamp
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Weights

/-!
# WX-06. Two fixed readings of the centered increments

The low-frequency part uses a finite replacement. An identification
with a literal compact test must include this bounded discrepancy.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter
open scoped Topology ComplexConjugate

theorem Small.of_bound {u : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ X, |u X| ≤ M) :
    Small u := by
  intro ε hε
  refine ⟨M, hM, fun X => (h X).trans ?_⟩
  exact le_mul_of_one_le_right hM
    (Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg X)) hε.le)

theorem Small.of_limit {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a)) :
    Small u := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h.eventually (Metric.ball_mem_nhds a (show (0:ℝ) < 1 by norm_num)))
  let B := ∑ m ∈ Finset.range N, |u m|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply Small.of_bound (M := B + (1 + |a|)) (by positivity)
  intro X
  rcases lt_or_ge X N with hx | hx
  · exact (Finset.single_le_sum (f := fun m => |u m|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hx)).trans
        (le_add_of_nonneg_right (by positivity))
  · have hh : |u X - a| < 1 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hN X hx
    have hu := abs_add_le (u X - a) a
    rw [sub_add_cancel] at hu
    exact hu.trans ((add_le_add hh.le le_rfl).trans (le_add_of_nonneg_left hB))

theorem Small.add {u v : ℕ → ℝ} (hu : Small u) (hv : Small v) :
    Small (fun X => u X + v X) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hu ε hε
  obtain ⟨D, hD, g⟩ := hv ε hε
  refine ⟨C+D, add_nonneg hC hD, fun X => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h X) (g X))

theorem Small.scale {u : ℕ → ℝ} (hu : Small u) (c : ℝ) :
    Small (fun X => c * u X) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := hu ε hε
  refine ⟨|c| * C, by positivity, fun X => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h X) (abs_nonneg _)

/-- No division at a low-frequency zero. -/
def inverseProbe (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  if 6 ≤ Real.log (n : ℝ) then Real.sqrt (n : ℝ) / w (Real.log (n : ℝ)) else 1

def probeTerm (w : ℝ → ℝ) (E : ℕ → ℝ) (n : ℕ) : ℝ :=
  (E n - E (n-1)) / inverseProbe w n

theorem halfBound_of_probe {w : ℝ → ℝ} {E : ℕ → ℝ}
    (hw : ∀ {y : ℝ}, 6 ≤ y → 0 < w y) (h0 : E 0 = 0)
    (hv : Variation (inverseProbe w)) (h : Small (damped (probeTerm w E))) :
    HalfBound E := by
  refine halfBound_of_inverse h0 (small_prefix_of_damped h) ?_ hv
  intro n
  have hn : 0 < inverseProbe w (n+1) := by
    unfold inverseProbe
    split_ifs with hy
    · exact div_pos (Real.sqrt_pos.2 (by positivity)) (hw hy)
    · exact one_pos
  simp only [probeTerm, Nat.add_sub_cancel]
  field_simp [hn.ne'] <;> ring

def evenReading (E : ℕ → ℂ) : ℕ → ℝ :=
  damped (probeTerm probeEven (fun n => (E n).re))

def oddReading (E : ℕ → ℂ) : ℕ → ℝ :=
  damped (probeTerm probeOdd (fun n => (E n).im))

def plusReading (E : ℕ → ℂ) (X : ℕ) : ℝ := evenReading E X + oddReading E X / 2
def minusReading (E : ℕ → ℂ) (X : ℕ) : ℝ := evenReading E X - oddReading E X / 2

/-- Arithmetic conjugation includes the main term. -/
theorem conjugate_reading {E H : ℕ → ℂ} (h : ∀ n, H n = conj (E n)) :
    plusReading H = minusReading E := by
  have he : evenReading H = evenReading E := by
    simp only [evenReading, h, Complex.conj_re]
  have ho : ∀ X, oddReading H X = -oddReading E X := by
    intro X
    unfold oddReading damped
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    simp only [probeTerm, h, Complex.conj_im]
    ring
  funext X
  rw [plusReading, minusReading, he, ho]
  ring

theorem small_components {E : ℕ → ℂ}
    (hp : Small (plusReading E)) (hm : Small (minusReading E)) :
    Small (evenReading E) ∧ Small (oddReading E) := by
  have he : evenReading E =
      fun X => (1/2 : ℝ) * (plusReading E X + minusReading E X) := by
    funext X
    unfold plusReading minusReading
    ring
  have ho : oddReading E =
      fun X => plusReading E X + (-1 : ℝ) * minusReading E X := by
    funext X
    unfold plusReading minusReading
    ring
  constructor
  · rw [he]
    exact (hp.add hm).scale (1/2)
  · rw [ho]
    exact hp.add (hm.scale (-1))

def ProbeVariation : Prop :=
  Variation (inverseProbe probeEven) ∧ Variation (inverseProbe probeOdd)

def SquareRootError (E : ℕ → ℂ) : Prop :=
  HalfBound (fun n => (E n).re) ∧ HalfBound (fun n => (E n).im)

theorem squareRootError_of_readings {E : ℕ → ℂ} (hv : ProbeVariation)
    (h0 : E 0 = 0) (hp : Small (plusReading E)) (hm : Small (minusReading E)) :
    SquareRootError E := by
  obtain ⟨he, ho⟩ := small_components hp hm
  exact ⟨halfBound_of_probe probeEven_pos (by simp [h0]) hv.1 he,
    halfBound_of_probe probeOdd_pos (by simp [h0]) hv.2 ho⟩

theorem squareRootError_of_conjugate {E H : ℕ → ℂ} (hv : ProbeVariation)
    (h0 : E 0 = 0) (hc : ∀ n, H n = conj (E n))
    (hE : Small (plusReading E)) (hH : Small (plusReading H)) :
    SquareRootError E := by
  rw [conjugate_reading hc] at hH
  exact squareRootError_of_readings hv h0 hE hH

end Secondgen.Admission.OddURH.WX06

end
