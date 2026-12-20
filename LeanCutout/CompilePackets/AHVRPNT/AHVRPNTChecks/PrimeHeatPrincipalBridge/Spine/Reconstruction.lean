import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.Boundary
import AHVRPNTChecks.PrimeHeatPrincipalBridge.Spine.Euler

/-! The exact conductor-one A21, A27 and A28 types.
The only use of a zero-free region is as a binder or a proved consequence
of a bound. Local summation takes no global hypothesis. -/

noncomputable section
open Filter Set OverflowResidueRH
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction.HeatLink
open PrimeRadialHeatIsometry.PrincipalBridge

abbrev unitChar : DirichletCharacter ℂ 1 := 1

def RightXi : Prop := ∀ s : ℂ, 1/2 < s.re → entireRiemannXi s ≠ 0

def A27At (a t : ℝ) : Prop :=
  HasSum (primeMomentTerm unitChar a t) (characterResponse unitChar (chart a t))

def PrincipalPair : Prop :=
  ContinuedPrimeReconstruction unitChar ∧
    ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun X : ℕ => weightedStatistic
        (fun t => (primeMomentResponse unitChar (width X) t).re) f)
        atTop (𝓝 (zeroStatistic unitChar f))

theorem completion_eq : Character.completion unitChar = entireRiemannXi := by
  classical
  funext z
  simp [unitChar, Character.completion]

theorem completion_two : Character.completion unitChar 2 ≠ 0 := by
  rw [completion_eq]
  exact xi_euler_nonzero (by norm_num)

theorem euler_value : EulerNormalizedPrimeLimit unitChar (characterResponse unitChar) :=
  fun _ hs => euler_response_limit unitChar DirichletCharacter.isPrimitive_one_level_one hs

theorem response_on {D : Set ℂ} (hne : ∀ s ∈ D, entireRiemannXi s ≠ 0) :
    DifferentiableOn ℂ (characterResponse unitChar) D := by
  intro s hs
  have ha := (Character.completion_differentiable unitChar).analyticAt s
  have hn : Character.completion unitChar s ≠ 0 := by
    rw [completion_eq]
    exact hne s hs
  exact (ha.deriv.div ha hn).differentiableAt.differentiableWithinAt

theorem a27_of_disk {t a r : ℝ}
    (hne : ∀ s ∈ Metric.ball (taylorCenter t) r, entireRiemannXi s ≠ 0)
    (ha : |1/2 + a - 2| < r) : A27At a t :=
  (GP4D.hasSum_gp_iff unitChar a t _).mp
    (GP4D.hasSum_gp_on_disk unitChar euler_value t (response_on hne) ha)

/-- The slack in the strict scalar test allows the two end widths too. -/
theorem a27_of_bound {E T u a t : ℝ} (h : ZeroBound E) (hu : 0 < u)
    (hc : E * (1 + (T + 3/2)^2) < 2*u) (ht : |t| ≤ T)
    (ha : u ≤ a) (ha' : a ≤ 3-u) : A27At a t := by
  have hlo : max 0 (E * (1 + (T + 3/2)^2) / 2) < u :=
    max_lt hu (by linarith only [hc])
  obtain ⟨v, hmv, hvu⟩ := exists_between hlo
  have hv := (max_lt_iff.mp hmv).1
  have he : E * (1 + (T + 3/2)^2) < 2*v := by linarith only [(max_lt_iff.mp hmv).2]
  apply a27_of_disk (r := 3/2-v)
  · intro s hs
    have hw := (mem_ball_iff_norm.mp hs).le
    have hz := disk_of_bound h hv he ht hw
    have heq : (2 : ℂ) + (t : ℂ) * Complex.I = taylorCenter t := by
      apply Complex.ext <;> norm_num [taylorCenter, Complex.mul_re, Complex.mul_im]
    rw [heq, show taylorCenter t + (s - taylorCenter t) = s by abel] at hz
    exact hz
  · rw [abs_lt]
    constructor <;> linarith only [hvu, ha, ha']

theorem a27_of_right (h : RightXi) (t : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < 3) :
    A27At a t := by
  have hd : DifferentiableOn ℂ (characterResponse unitChar) responseHalfPlane :=
    response_on (fun s hs => h s hs)
  exact (GP4D.hasSum_gp_iff unitChar a t _).mp
    (GP4D.hasSum_gp_of_continuation unitChar hd euler_value t ha ha')

theorem a21_of_right (h : RightXi) : ContinuedPrimeReconstruction unitChar := by
  have hd : DifferentiableOn ℂ (characterResponse unitChar) responseHalfPlane :=
    response_on (fun s hs => h s hs)
  have hp := principal_poisson_of_rh (rh_of_right h)
  refine ⟨characterResponse unitChar, hd, euler_value,
    fun _ hg he => eulerNormalizedPrimeLimit_unique unitChar hd hg euler_value he, ?_⟩
  exact fun f => boundary_of_poisson unitChar hp completion_two f

theorem pair_of_right (h : RightXi) : PrincipalPair :=
  ⟨a21_of_right h, GP4D.moment_boundary_of_continued unitChar (a21_of_right h)⟩

end AHVR.PrimeReconstruction.HeatLink

end
