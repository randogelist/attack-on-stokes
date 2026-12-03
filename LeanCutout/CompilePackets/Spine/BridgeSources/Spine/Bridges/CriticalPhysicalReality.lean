import Spine.Bridges.CriticalPhysical
import PriorityIdentities.FouriermanReality

namespace AttackOnStokes.Bridges.CriticalPhysicalReality
open MeasureTheory Set Filter FourierTrace FourierProjection StokesSpectrum CriticalPhysical
open Mejor.Fourierman
open scoped ENNReal InnerProductSpace ComplexConjugate FourierTransform

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {G E : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
  (μ : Measure G) [μ.IsNegInvariant] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (freq : G → EuclideanSpace ℝ (Fin n))

/-- The Fourier synthesis is fixed by conjugation whenever its coefficients
have conjugate reflection symmetry. This applies also to the torus cover. -/
theorem synthesis_real [MeasurableNeg G] (hneg : ∀ ξ, freq (-ξ) = -freq ξ) (C : E ≃ₗᵢ[ℝ] E)
    (hc : ∀ (c : ℂ) (z : E), C (c • z) = conj c • C z)
    (f : G → E) (hf : ∀ᵐ ξ ∂μ, C (f (-ξ)) = f ξ) (x : FourierTrace.Euclidean n) :
    C (fouriermanSynthesis μ freq f x) = fouriermanSynthesis μ freq f x := by
  let g := fun ξ => Real.fourierChar (inner ℝ (freq ξ) x) • f ξ
  refine (C.toLinearIsometry.integral_comp_comm (μ := μ) g).symm.trans ?_
  change (∫ ξ, C (g ξ) ∂μ) = _
  rw [← integral_neg_eq_self (fun ξ => C (g ξ)) μ]
  apply integral_congr_ae
  filter_upwards [hf] with ξ he
  simp only [g,hneg,inner_neg_left,AddChar.map_neg_eq_inv,Circle.smul_def,hc,
    Circle.coe_inv_eq_conj,Complex.conj_conj,he]

private theorem conjugate_smul (c : ℂ) (v : Velocity n) :
    fouriermanConj n (c • v) = conj c • fouriermanConj n v := by
  ext i
  change conj (c * v i) = conj c * conj (v i)
  exact map_mul _ _ _

theorem hermitian_coefficients {Ω : Type*} [MeasurableSpace Ω] (M : Model n Ω)
    (s : ℝ) (u : H M) :
    ∀ᵐ ξ ∂M.μ, fouriermanConj n (coefficients M s u (M.reflect ξ)) = coefficients M s u ξ := by
  filter_upwards [FluxNorm.raw_reality M s u] with ξ eq
  rw [eq]
  ext i
  exact Complex.conj_conj _

theorem wave_flip (x : Fin n → ℝ) :
    FluxEnergy.wave (-x) = -(fouriermanConj n (FluxEnergy.wave x)) := by
  ext i
  change ((2*Real.pi*(-x i) : ℝ):ℂ) = -conj ((2*Real.pi*x i : ℝ):ℂ)
  rw [Complex.conj_ofReal,mul_neg,Complex.ofReal_neg]

/-- Both the vector and its pressure are real at every physical point.
The pressure can in particular be normalized by subtracting its value at the origin. -/
def RealField (f : G → Velocity n) (p : G → ℂ) : Prop :=
  ∀ x, fouriermanConj n (fouriermanSynthesis μ freq f x) = fouriermanSynthesis μ freq f x ∧
    conj (fouriermanSynthesis μ freq p x) = fouriermanSynthesis μ freq p x

variable [BorelSpace G] [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant]

omit [SFinite μ] [μ.IsAddRightInvariant] in
theorem real_pair (hn : ∀ ξ, freq (-ξ) = -freq ξ)
    (k : G → Velocity n) (hk : ∀ ξ, k (-ξ) = -(fouriermanConj n (k ξ)))
    (f : G → Velocity n) (hf : MemLp f 2 μ) (hr : ∀ᵐ ξ ∂μ, fouriermanConj n (f (-ξ)) = f ξ) :
    RealField μ freq f (fun ξ => CriticalPressure.pressure (k ξ) (CriticalPressure.divergence μ k f f ξ)) := by
  let P := fouriermanPressureAmplitude μ k f f
  have hp : ∀ ξ, conj (P (-ξ)) = P ξ := fourierman_pressure_hermitian μ k hk f f hr hr
  have he : P = fun ξ => CriticalPressure.pressure (k ξ) (CriticalPressure.divergence μ k f f ξ) :=
    funext (CriticalPhysical.pressure_amplitude_raw μ k hf)
  intro x
  refine ⟨synthesis_real μ freq hn _ conjugate_smul f hr x,?_⟩
  rw [← he]
  exact synthesis_real μ freq hn Complex.conjLIE (fun c z => map_mul (starRingEnd ℂ) c z) P (.of_forall hp) x

namespace Euclidean
open SpatialFlux.Euclidean
variable (n : ℕ)

theorem readout (q : H (m n)) :
    RealField volume id (raw n q) (CriticalPressure.Euclidean.pHat n q) := by
  apply real_pair volume id (fun _ => rfl) (k n) _ (raw n q) ((input n).mem q)
  · exact hermitian_coefficients (m n) (SpatialFlux.alpha n) q
  · intro ξ
    exact wave_flip ξ.ofLp

end Euclidean

namespace Periodic
open SpatialFlux.Periodic
variable (n : ℕ)

theorem readout (q : H (m n false)) :
    RealField Measure.count (CriticalPhysical.Periodic.latticeFreq n) (raw n false q)
      (CriticalPressure.Periodic.pHat n q) := by
  apply real_pair Measure.count _ _ (k n) _ (raw n false q) ((input n false).mem q)
  · apply Measure.ae_count_iff.mpr
    intro z
    by_cases hz : z = 0
    · subst z; simp [raw_zero]
    · have h := Measure.ae_count_iff.mp (hermitian_coefficients (m n false) (SpatialFlux.alpha n) q) ⟨z,hz⟩
      rw [raw,dif_neg (neg_ne_zero.mpr hz),raw,dif_neg hz]
      exact h
  · intro z
    ext i
    simp [CriticalPhysical.Periodic.latticeFreq]
  · intro z
    ext i
    change ((2*Real.pi*((-z i : ℤ):ℝ) : ℝ):ℂ) = -conj ((2*Real.pi*(z i : ℝ) : ℝ):ℂ)
    rw [Complex.conj_ofReal,Int.cast_neg,mul_neg,Complex.ofReal_neg]

end Periodic
#print axioms Euclidean.readout
#print axioms Periodic.readout
end
end AttackOnStokes.Bridges.CriticalPhysicalReality
