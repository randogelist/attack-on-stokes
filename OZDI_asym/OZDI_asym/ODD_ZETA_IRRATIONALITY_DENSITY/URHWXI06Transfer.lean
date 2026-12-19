import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Image
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# WX-I06. Recover a right-zero map and reuse estimates from local data

Revision 4 of the register only requires right-hand transfer. One
sufficient identification is local at the Cayley center. We use the
genuine holomorphic continuation throughout the disk and read the
literal product only in the open right strip.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeCircle
open LanglandsAssembly.GrandRHNativeAnalyticClosure LanglandsAssembly.GrandRHCayleyGeometry
open LanglandsAssembly.GrandRHTaylorObstruction LanglandsAssembly.GrandRHPoleRegularization
open scoped Topology

variable {S T : AutomorphicData} {Z : ℂ → Prop}

/-- Input from the selected object. H can already include analytic multipliers.
The pole factor must be nonzero at the marked points being transferred. -/
def DiskMatch (Z : ℂ → Prop) (S : AutomorphicData) (d : S.Datum) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 1) ∧
    cayleyRegularized S d =ᶠ[𝓝 (0 : ℂ)] H ∧
    ∀ s : ℂ, Z s → 1/2 < s.re →
      s.re < 1 ∧ S.poleFactor d s ≠ 0 ∧ H (inversePrimeCayley s) = 0

/-- Agreement near zero, together with the actual strip and pole data,
transports the right-hand mark at the same point. -/
theorem zero_of_diskMatch {d : S.Datum} (P : PrimeCayleyContinuationInputs S)
    (matchD : DiskMatch Z S d) {s : ℂ} (hs : Z s) (hr : 1/2 < s.re) :
    NontrivialZero S d s := by
  obtain ⟨H, ha, germ, read⟩ := matchD
  obtain ⟨hu, hq, hz⟩ := read s hs hr
  let w := inversePrimeCayley s
  have hw : ‖w‖ < 1 := inversePrimeCayley_norm_lt_one s hr
  have he : primeCayley w = s := primeCayley_inverse s hr
  have ha0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have haW : w ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hw
  have eq := (P.continuation.analytic d).eqOn_of_preconnected_of_eventuallyEq
    ha (convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected ha0
    ((P.continuation.centerGerm d).trans germ)
  have hzero : P.continuation.regularized d w = 0 := (eq haW).trans hz
  have hright : 1/2 < (primeCayley w).re := by rw [he]; exact hr
  have hleft : (primeCayley w).re < 1 := by rw [he]; exact hu
  rw [P.continuation.stripAgreement d w hw hright hleft] at hzero
  change S.poleFactor d (primeCayley w) * S.standardL d (primeCayley w) = 0 at hzero
  rw [he] at hzero
  exact ⟨by linarith, hu, (mul_eq_zero.mp hzero).resolve_left hq⟩

/-- Use a single growth interface for two different arithmetic models. -/
theorem sparseEnergy_iff_subexponential (c : ℕ → ℂ) :
    SparseEnergy c ↔ Subexponential c :=
  (sparseEnergy_iff c).trans
    ((weightedL2_iff_logEnergy c).symm.trans (weightedL2_iff_subexponential c))

/-- The arithmetic truncation has the same growth test as the Taylor series. -/
theorem sparseEnergy_iff_taylor (tail : ExponentialTail S) (d : S.Datum) :
    SparseEnergy (finitePrimeLaguerre S d) ↔ Subexponential (taylorCoefficient S d) :=
  (sparseEnergy_iff_subexponential _).trans
    (subexponential_iff_of_boundedDifference
      (boundedDifference_of_exponentialTail S tail d)).symm

/-- Two indices with the same regularized germ can share one arithmetic
estimate. No joint successful set of radii or prefix lengths is required. -/
theorem sparseEnergy_iff_of_germ (st : ExponentialTail S) (tt : ExponentialTail T)
    {d : S.Datum} {e : T.Datum}
    (germ : cayleyRegularized S d =ᶠ[𝓝 (0 : ℂ)] cayleyRegularized T e) :
    SparseEnergy (finitePrimeLaguerre S d) ↔ SparseEnergy (finitePrimeLaguerre T e) := by
  have eq : taylorCoefficient S d = taylorCoefficient T e := by
    funext k
    rw [← logarithmicTaylor_eq_registered S d k, ← logarithmicTaylor_eq_registered T e k]
    exact logarithmicTaylor_congr_germ germ k
  rw [sparseEnergy_iff_taylor st d, sparseEnergy_iff_taylor tt e, eq]

/-- It suffices to estimate representatives of the residual image. -/
theorem imageEstimate_of_representatives {I : Set S.Datum} {J : Set T.Datum}
    (st : ExponentialTail S) (tt : ExponentialTail T)
    (cover : ∀ d ∈ residualImage S I, ∃ e ∈ J,
      cayleyRegularized S d =ᶠ[𝓝 (0 : ℂ)] cayleyRegularized T e)
    (bounds : ∀ e ∈ J, SparseEnergy (finitePrimeLaguerre T e)) :
    ImageEstimate S I := by
  intro d hd
  obtain ⟨e, he, germ⟩ := cover d hd
  exact (sparseEnergy_iff_of_germ st tt germ).mpr (bounds e he)

end Secondgen.Admission.OddURH.WX06

end
