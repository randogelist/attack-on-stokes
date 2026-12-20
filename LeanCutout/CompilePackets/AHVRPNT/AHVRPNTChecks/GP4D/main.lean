import AHVRPNTChecks.GP4D.Spine.Boundary

/-! Principal specialization of the Cartesian prime moment identity and
the dependency reduction for the AHVRPNT principal target. -/

noncomputable section
open Filter
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction.GP4D

/-- The project moment at conductor one is reconstructed from M₀ alone. -/
theorem GP_4D_PRINCIPAL_MOMENT (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    primePowerMoment (1 : DirichletCharacter ℂ 1) k s =
      (-1 : ℂ) ^ k *
        (laplacian^[k] (lift4 s (primePowerMoment (1 : DirichletCharacter ℂ 1) 0))) 0 /
        ((k + 1).factorial : ℂ) :=
  primePowerMoment_eq_laplacian _ k hs

/-- At conductor one the input profile can also be written directly in terms of ζ. -/
theorem GP_4D_ZETA_MOMENT (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    primePowerMoment (1 : DirichletCharacter ℂ 1) k s =
      (-1 : ℂ) ^ k *
        (laplacian^[k] (lift4 s (fun z => -deriv riemannZeta z / riemannZeta z))) 0 /
        ((k + 1).factorial : ℂ) := by
  let χ : DirichletCharacter ℂ 1 := 1
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : primePowerMoment χ 0 =ᶠ[𝓝 s] (fun z => -deriv riemannZeta z / riemannZeta z) := by
    filter_upwards [ho.mem_nhds hs] with z hz
    exact moment_zero_principal hz
  have hj := laplaceJet_congr (analyticAt_moment_zero χ hs) he k
  rw [mul_div_assoc]
  change primePowerMoment χ k s =
    (-1 : ℂ) ^ k * laplaceJet (fun z => -deriv riemannZeta z / riemannZeta z) s k
  rw [← hj, laplaceJet_moment χ k hs, ← mul_assoc, ← mul_pow]
  simp

/-- The A27 moment coefficients can be replaced term by term.
This states equivalence of HasSum predicates with the literal A27 right side. -/
theorem GP_4D_A27_IFF (a t : ℝ) :
    HasSum (gpTerm (1 : DirichletCharacter ℂ 1) a t)
      (characterResponse (1 : DirichletCharacter ℂ 1) (chart a t)) ↔
    HasSum (primeMomentTerm (1 : DirichletCharacter ℂ 1) a t)
      (characterResponse (1 : DirichletCharacter ℂ 1) (chart a t)) :=
  hasSum_gp_iff _ a t _

/-- The right-hand side is the proposition in PriorityBase.AHVRPNT.principal_reconstruction.
A21 is a premise in the forward direction. No principal witness is selected. -/
theorem GP_4D_A21_IFF_A21_AND_A28 :
    ContinuedPrimeReconstruction (1 : DirichletCharacter ℂ 1) ↔
      (ContinuedPrimeReconstruction (1 : DirichletCharacter ℂ 1) ∧
        ∀ f : C_c(ℝ, ℝ),
          Tendsto (fun X : ℕ => weightedStatistic
            (fun t => (primeMomentResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) f)
            atTop (𝓝 (zeroStatistic (1 : DirichletCharacter ℂ 1) f))) :=
  ⟨fun h => ⟨h, moment_boundary_of_continued _ h⟩, fun h => h.1⟩

end AHVR.PrimeReconstruction.GP4D
