import LanglandsAssembly.AHVRPNTSharpCutoffClosure
import LanglandsAssembly.GrandRHCayleyGeometry
import LanglandsAssembly.GrandRHNativeCircle
import Mathlib.Analysis.Complex.Liouville

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Topology

namespace LanglandsAssembly
namespace AHVRPNTCayleyTaylorGrowth

open AHVRPNTSharpCutoff
open GrandRHArithmeticSkeleton
open GrandRHCayleyGeometry
open GrandRHNativeCircle

/-- The forward fixed Cayley map sends the open unit disk strictly to the
right of the critical line. -/
theorem primeCayley_right_of_half
    {w : ℂ} (hw : ‖w‖ < 1) :
    (1 : ℝ) / 2 < (primeCayley w).re := by
  have hw1 : 1 - w ≠ 0 := by
    intro h
    have he : w = 1 := by
      exact (sub_eq_zero.mp h).symm
    subst w
    norm_num at hw
  let s : ℂ := primeCayley w
  have hs2 : s + 2 = 5 / (1 - w) := by
    dsimp [s]
    unfold primeCayley
    field_simp [hw1] <;> ring
  have hs2ne : s + 2 ≠ 0 := by
    rw [hs2]
    exact div_ne_zero (by norm_num) hw1
  have hinv : inversePrimeCayley s = w := by
    dsimp [s]
    unfold inversePrimeCayley primeCayley
    field_simp [hw1] <;> ring
  have hden : 0 < Complex.normSq (s + 2) :=
    Complex.normSq_pos.mpr hs2ne
  have hwSq : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hratio :
      Complex.normSq (s - 3) / Complex.normSq (s + 2) < 1 := by
    rw [← Complex.normSq_div]
    change Complex.normSq (inversePrimeCayley s) < 1
    rw [hinv]
    exact hwSq
  have hlt :
      Complex.normSq (s - 3) < Complex.normSq (s + 2) :=
    (div_lt_one₀ hden).mp hratio
  have hgap := inversePrimeCayley_normSq_gap s
  dsimp [s] at hgap ⊢
  linarith

/-- Analyticity of the fixed Cayley map on the open unit disk. -/
theorem primeCayley_analyticAt
    {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ primeCayley w := by
  have hw1 : 1 - w ≠ 0 := by
    intro h
    have he : w = 1 := (sub_eq_zero.mp h).symm
    subst w
    norm_num at hw
  unfold primeCayley
  exact analyticAt_const.add
    ((analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.sub analyticAt_id) hw1)

/-- Normalized Taylor coefficient at the origin. -/
def normalizedTaylor (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (Nat.factorial k : ℂ)

/--
Cauchy estimates on every smaller circle imply the exact project
subexponential criterion for normalized Taylor coefficients.
-/
theorem normalizedTaylor_subexponential_of_analytic_unitBall
    (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) :
    Subexponential (normalizedTaylor f) := by
  intro b hb
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hbinv : b⁻¹ < (1 : ℝ) := (inv_lt_one₀ hb0).2 hb
  let R : ℝ := (1 + b⁻¹) / 2
  have hR0 : 0 < R := by
    dsimp [R]
    nlinarith [inv_pos.mpr hb0]
  have hR1 : R < 1 := by
    dsimp [R]
    linarith
  have hbR : b⁻¹ < R := by
    dsimp [R]
    linarith
  have h1bR : 1 < b * R := by
    have h := mul_lt_mul_of_pos_left hbR hb0
    simpa [hb0.ne'] using h
  have hRinvb : 1 / R < b :=
    (div_lt_iff₀ hR0).2 (by simpa [mul_comm] using h1bR)
  have hdiff : DiffContOnCl ℂ f (ball (0 : ℂ) R) :=
    hf.differentiableOn.diffContOnCl_ball
      (closedBall_subset_ball hR1)
  have hcont :
      ContinuousOn (fun z : ℂ => ‖f z‖) (sphere (0 : ℂ) R) :=
    (hdiff.continuousOn_ball.mono sphere_subset_closedBall).norm
  obtain ⟨M, hM⟩ :=
    bddAbove_def.mp (isCompact_sphere.bddAbove_image hcont)
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hsphere :
      ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C := by
    intro z hz
    have himg :
        ‖f z‖ ∈ (fun u : ℂ => ‖f u‖) '' sphere (0 : ℂ) R :=
      ⟨z, hz, rfl⟩
    exact (hM himg).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro k
  have hder :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      k hR0 hdiff hsphere
  have hfac : 0 < (Nat.factorial k : ℝ) := by positivity
  have hcoef :
      ‖normalizedTaylor f k‖ ≤ C / R ^ k := by
    unfold normalizedTaylor
    rw [norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hfac).2
    calc
      ‖iteratedDeriv k f 0‖
          ≤ (Nat.factorial k : ℝ) * C / R ^ k := hder
      _ = (C / R ^ k) * (Nat.factorial k : ℝ) := by ring
  have hpow : (1 / R) ^ k ≤ b ^ k :=
    pow_le_pow_left₀ (by positivity) hRinvb.le k
  calc
    ‖normalizedTaylor f k‖ ≤ C / R ^ k := hcoef
    _ = C * (1 / R) ^ k := by
      simp only [div_eq_mul_inv, one_div, inv_pow]
    _ ≤ C * b ^ k := mul_le_mul_of_nonneg_left hpow hC

/-- AHVRPNT holomorphic response written in the fixed prime-Cayley disk. -/
def cayleyResponse
    {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q}
    (H : HolomorphicResponseLimit χ)
    (w : ℂ) : ℂ :=
  H.extension (primeCayley w)

/-- The AHVRPNT holomorphic response is analytic throughout the unit disk. -/
theorem cayleyResponse_analytic
    {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q}
    (H : HolomorphicResponseLimit χ) :
    AnalyticOnNhd ℂ (cayleyResponse H) (ball (0 : ℂ) 1) := by
  intro w hw
  have hs : primeCayley w ∈ rightDomain :=
    primeCayley_right_of_half (by simpa [mem_ball, dist_zero_right] using hw)
  exact (H.analytic (primeCayley w) hs).comp
    (primeCayley_analyticAt (by simpa [mem_ball, dist_zero_right] using hw))

/-- The AHVRPNT Cayley Taylor sequence is subexponential. -/
theorem AHVRPNT_CAYLEY_TAYLOR_SUBEXP
    {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q}
    (H : HolomorphicResponseLimit χ) :
    Subexponential (normalizedTaylor (cayleyResponse H)) :=
  normalizedTaylor_subexponential_of_analytic_unitBall
    (cayleyResponse H) (cayleyResponse_analytic H)

/--
Abstract exact readout into the automorphic registered Taylor sequence.
This is the only cross-family identification required after the AHVRPNT
holomorphic response has been constructed.
-/
structure AutomorphicCayleyTaylorReadout
    (A : AutomorphicData) where
  response : A.Datum → ℂ → ℂ
  analytic :
    ∀ D : A.Datum,
      AnalyticOnNhd ℂ (response D) (ball (0 : ℂ) 1)
  coefficient_eq :
    ∀ (D : A.Datum) (k : ℕ),
      normalizedTaylor (response D) k =
        taylorCoefficient A D k

/-- Any exact holomorphic Cayley readout gives subexponential registered
Taylor coefficients. -/
theorem registeredTaylor_subexp_of_cayleyReadout
    (A : AutomorphicData)
    (R : AutomorphicCayleyTaylorReadout A)
    (D : A.Datum) :
    Subexponential (taylorCoefficient A D) := by
  have h :=
    normalizedTaylor_subexponential_of_analytic_unitBall
      (R.response D) (R.analytic D)
  intro b hb
  obtain ⟨C, hC, hbound⟩ := h b hb
  exact ⟨C, hC, fun k => by
    rw [← R.coefficient_eq D k]
    exact hbound k⟩

/--
Thus a holomorphic Cayley readout plus the existing exponential prime tail
lands in exactly the same AutomorphicWeightedL2 node as the HVR routes.
-/
theorem AUTOMORPHIC_WEIGHTED_L2_OF_CAYLEY_READOUT
    (A : AutomorphicData)
    (R : AutomorphicCayleyTaylorReadout A)
    (tail : ExponentialTail A) :
    AutomorphicWeightedL2 A := by
  intro D
  have ht := registeredTaylor_subexp_of_cayleyReadout A R D
  have hf :
      Subexponential (finitePrimeLaguerre A D) :=
    (subexponential_iff_of_boundedDifference
      (boundedDifference_of_exponentialTail A tail D)).mp ht
  exact (weightedL2_iff_subexponential (finitePrimeLaguerre A D)).2 hf

#print axioms primeCayley_right_of_half
#print axioms normalizedTaylor_subexponential_of_analytic_unitBall
#print axioms AHVRPNT_CAYLEY_TAYLOR_SUBEXP
#print axioms AUTOMORPHIC_WEIGHTED_L2_OF_CAYLEY_READOUT

end AHVRPNTCayleyTaylorGrowth
end LanglandsAssembly
