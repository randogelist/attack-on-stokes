import RHRedWeakPNT.M40.Bridge
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTOrders
import TheEndOfRH.LiteratureRH.Descent.DirichletPrimitiveOrders

/-!
The level-q character label is retained even when two characters have a
common zero. Each root carries its analytic order exactly once.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace GPArithmetic.M40.BridgeDraft

open GPArithmetic.M149
open TheEndOfRH TheEndOfRH.LiteratureRH.Descent
open Secondgen.Admission.OddURH Secondgen.Admission.OddURH.GrandReadout

private def levelLabel {q : ℕ} [h : NeZero q] (χ : DirichletCharacter ℂ q) :
    ProviderRH08Dirichlet.Label := ⟨q, h, χ⟩

/-- The factor on the primitive conductor inducing a level-q character. -/
def inducer {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : PrimitiveDirichletFactor :=
  DirichletAllLevels.prim (levelLabel χ)

private theorem centered_root_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) :
    (UniversalRR.centeredData (inducer χ)).H (PoissonLelong.center ρ) = 0 ↔
      InCriticalStrip ρ ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [← (UniversalRR.centeredData (inducer χ)).marks ρ]
  change (InCriticalStrip ρ ∧ WX01.twistedCompletion (inducer χ) 0 ρ = 0) ↔ _
  refine and_congr_right (fun hs => ?_)
  rw [WX01.twistedCompletion_zero_iff (inducer χ) 0 hs]
  simp only [WX01.twistPoint, Complex.ofReal_zero, zero_mul, add_zero]
  exact (DirichletAllLevels.strip_iff (levelLabel χ) ρ hs).symm

private theorem uncenter_center_point (ρ : ℂ) :
    uncenter (PoissonLelong.center ρ) = ρ := by
  apply Complex.ext
  · exact sub_add_cancel ρ.re (1/2)
  · rfl

private def stripEquiv (q : ℕ) [NeZero q] :
    StripZero q ≃ Σ χ : DirichletCharacter ℂ q, (UniversalRR.centeredData (inducer χ)).Root where
  toFun z := ⟨z.val.1, ⟨PoissonLelong.center z.val.2,
    (centered_root_iff z.val.1 z.val.2).mpr
      ⟨⟨z.property.1, z.property.2.1⟩, z.property.2.2⟩⟩⟩
  invFun v := ⟨(v.1, uncenter v.2.val), by
    have hz := (centered_root_iff v.1 (uncenter v.2.val)).mp (by
      rw [center_uncenter]
      exact v.2.property)
    exact ⟨hz.1.1, hz.1.2, hz.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    change (z.val.1, uncenter (PoissonLelong.center z.val.2)) = z.val
    rw [uncenter_center_point]
  right_inv := by
    rintro ⟨χ, i⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Subtype.ext
    exact center_uncenter i.val

/-- Translation has derivative one and the denominator is a nonzero constant. -/
private theorem centered_order (D : PrimitiveDirichletFactor) (ρ : ℂ) :
    analyticOrderNatAt (UniversalRR.centeredData D).H (PoissonLelong.center ρ) =
      analyticOrderNatAt (UniversalRR.xi D) ρ := by
  let z := PoissonLelong.center ρ
  let T : ℂ → ℂ := fun w => 1/2 + w
  let U : ℂ → ℂ := fun _ => (UniversalRR.xi D 3)⁻¹
  have ht : AnalyticAt ℂ T z := analyticAt_const.add analyticAt_id
  have hdt : HasDerivAt T 1 z := (hasDerivAt_id z).const_add (1/2 : ℂ)
  have ht' : deriv T z ≠ 0 := by rw [hdt.deriv]; exact one_ne_zero
  have hT : T z = ρ := by
    apply Complex.ext <;> simp [T, z, PoissonLelong.center] <;> ring
  have hf : AnalyticAt ℂ (UniversalRR.xi D) (T z) := by
    rw [← UniversalRR.value_eq_xi]
    exact (Primitive.object D 0).entire.analyticAt _
  have hu : AnalyticAt ℂ U z := analyticAt_const
  have hu' : U z ≠ 0 := by
    apply inv_ne_zero
    rw [← UniversalRR.value_eq_xi]
    exact (Primitive.object D 0).at_three
  have he : (UniversalRR.centeredData D).H = (UniversalRR.xi D ∘ T) * U := by
    funext w
    rw [UniversalRR.centeredData_eq]
    exact div_eq_mul_inv _ _
  change analyticOrderNatAt (UniversalRR.centeredData D).H z = _
  unfold analyticOrderNatAt
  rw [he, analyticOrderAt_mul (hf.comp ht) hu, hu.analyticOrderAt_eq_zero.mpr hu',
    add_zero, analyticOrderAt_comp_of_deriv_ne_zero ht ht', hT]

private theorem level_order (D : ProviderRH08Dirichlet.Label)
    (ρ : ℂ) (hs : InCriticalStrip ρ) (hr : ρ.re = 1/2) :
    analyticOrderNatAt (ProviderRH08Dirichlet.value D) ρ =
      AHVRPNTOrders.ord (DirichletAllLevels.prim D) ρ.im := by
  have ha : AnalyticAt ℂ (ProviderRH08Dirichlet.value D) ρ :=
    ProviderRH07.analytic DirichletAllLevels.allLevels D ρ hs
  have he : (meromorphicOrderAt (ProviderRH08Dirichlet.value D) ρ).untop₀ =
      (analyticOrderNatAt (ProviderRH08Dirichlet.value D) ρ : ℤ) := by
    rw [ha.meromorphicOrderAt_eq, analyticOrderNatAt]
    cases h : analyticOrderAt (ProviderRH08Dirichlet.value D) ρ <;> simp
  have hm := AHVRPNTOrders.primitive (DirichletAllLevels.prim D) hr
  rw [← DirichletPrimitiveOrders.order D ρ hs, he] at hm
  exact_mod_cast hm

private theorem primitive_order (D : PrimitiveDirichletFactor) (ρ : ℂ) (hr : ρ.re = 1/2) :
    AHVRPNTOrders.ord D ρ.im = analyticOrderNatAt (UniversalRR.xi D) ρ := by
  letI : NeZero D.modulus := D.nonzero
  have hpt : AHVR.PrimeReconstruction.criticalPoint ρ.im = ρ := by
    apply Complex.ext
    · simpa [AHVR.PrimeReconstruction.criticalPoint, Complex.mul_re] using hr.symm
    · exact AHVR.PrimeReconstruction.criticalPoint_im ρ.im
  change analyticOrderNatAt (AHVR.Character.completion D.character)
    (AHVR.PrimeReconstruction.criticalPoint ρ.im) = _
  rw [hpt, ← Primitive.normalization] <;> rfl

private theorem mass_eq (hg : DirichletLZerosOnLine) {q : ℕ} [NeZero q] (z : StripZero q) :
    (UniversalRR.centeredData (inducer z.val.1)).mass ((stripEquiv q) z).2 =
      GPArithmetic.M149.multiplicity z := by
  have hr := hg q z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2
  change analyticOrderNatAt (UniversalRR.centeredData (inducer z.val.1)).H
    (PoissonLelong.center z.val.2) = _
  rw [centered_order, ← primitive_order (inducer z.val.1) z.val.2 hr]
  exact (level_order (levelLabel z.val.1) z.val.2
    ⟨z.property.1, z.property.2.1⟩ hr).symm

private theorem kernel_eq (s : ℕ) (ρ : ℂ) :
    ((s : ℝ) - 1/2 - (PoissonLelong.center ρ).re) /
      (((s : ℝ) - 1/2 - (PoissonLelong.center ρ).re)^2 + (PoissonLelong.center ρ).im^2) =
    (((s : ℂ) - ρ)⁻¹).re := by
  have h : (s : ℝ) - 1/2 - (PoissonLelong.center ρ).re = (s : ℝ) - ρ.re := by
    change (s : ℝ) - 1/2 - (ρ.re - 1/2) = _
    ring
  rw [h, Complex.inv_re]
  simp [PoissonLelong.center, Complex.normSq_apply, pow_two]

/-- At every integral sample s ≥ 2, the primitive full responses add to the
level-q sum indexed by actual Dirichlet zeros, with their analytic orders. -/
theorem strip_response (hg : DirichletLZerosOnLine) (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (s : ℕ) (hs : 2 ≤ s) :
    HasSum (pole (q := q) s) (∑ χ : DirichletCharacter ℂ q,
      (UniversalRR.centeredData (inducer χ)).rrFull ((s : ℝ) - 1/2)) := by
  classical
  let a := (s : ℝ) - 1/2
  have ha : 1/2 < a := by
    have h : (2 : ℝ) ≤ s := by exact_mod_cast hs
    unfold a
    linarith
  let F : (Σ χ : DirichletCharacter ℂ q, (UniversalRR.centeredData (inducer χ)).Root) → ℝ :=
    fun v => (UniversalRR.centeredData (inducer v.1)).rrPole a v.2
  let G := fun χ : DirichletCharacter ℂ q => (UniversalRR.centeredData (inducer χ)).rrFull a
  have hχ (χ : DirichletCharacter ℂ q) : HasSum (fun i => F ⟨χ, i⟩) (G χ) :=
    UniversalRR.full_expansion (inducer χ) a ha
  have hpos : ∀ v, 0 ≤ F v :=
    fun v => ((UniversalRR.centeredData (inducer v.1)).rr_pos a ha v.2).le
  have hf : Summable F := (summable_sigma_of_nonneg hpos).mpr
    ⟨fun χ => (hχ χ).summable, (hasSum_fintype _).summable⟩
  have hsum : HasSum F (∑ χ, G χ) :=
    HasSum.sigma_of_hasSum (hasSum_fintype G) hχ hf
  refine ((stripEquiv q).hasSum_iff.mpr hsum).congr_fun (fun z => ?_)
  symm
  change ((UniversalRR.centeredData (inducer z.val.1)).mass ((stripEquiv q) z).2 : ℝ) *
    (((s : ℝ) - 1/2 - (PoissonLelong.center z.val.2).re) /
    (((s : ℝ) - 1/2 - (PoissonLelong.center z.val.2).re)^2 +
      (PoissonLelong.center z.val.2).im^2)) = _
  rw [mass_eq hg z, kernel_eq] <;> rfl

theorem strip_countable (q : ℕ) [NeZero q] : Countable (StripZero q) := by
  letI : ∀ χ : DirichletCharacter ℂ q, Countable (UniversalRR.centeredData (inducer χ)).Root :=
    fun χ => (UniversalRR.centeredData (inducer χ)).countable
  exact (stripEquiv q).injective.countable

#print axioms GPArithmetic.M40.BridgeDraft.strip_response

end GPArithmetic.M40.BridgeDraft
end
