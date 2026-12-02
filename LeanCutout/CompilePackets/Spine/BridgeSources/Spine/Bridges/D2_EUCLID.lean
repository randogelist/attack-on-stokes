import Spine.Bridges.EuclideanSobolev
import Spine.Bridges.WR05C_L1

/-! # D2-EUCLID · ARITHMETICAL_CINF_SIGMA_DIMENSIONAL_EUCLIDEAN

Scope. Use Lebesgue frequency measure, the unitary Fourier transform with phase 2πx·ξ and
physical weight 1+4π²|ξ|². All frequency conditions hold almost everywhere. Reality is conjugate
reflection, transversality is ξ·b(ξ)=0. Negative-order conclusions use the corresponding
distribution space.

Registered identity. ‖u‖²_Hᵐ=∫(1+4π²|ξ|²)^m|b(ξ)|²dξ, b(−ξ)=conj b(ξ), ξ·b(ξ)=0 a.e.;
b_angular(q)=b(q/(2π)).

Proof status in the dossier. Derived on the registered inputs. The concrete
reality/transversality equivalences are local R³ witnesses; the dimension-generic angular
convention and Schwartz contract are also local. The full real solenoidal all-order equivalence
in the chosen d is the paper argument.

Dossier: endpoints/subspines/D2-EUCLID.md
-/

namespace AttackOnStokes.Bridges.D2_EUCLID

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (U B K : Type*) [MeasurableSpace K] where
  fourier : U → B
  realSolenoidal : U → Prop
  schwartzData : U → Prop
  admissible : B → Prop
  rapidlyDecreasing : B → Prop
  sobolevSq : ℕ → U → ℝ
  angular : B → K → ℂ
  cycles : B → K → ℂ
  inverseFourier : B → U
  coeffNormSq : B → K → ℝ
  freqMeasure : MeasureTheory.Measure K
  freqSq : K → ℝ

variable {U B K : Type*} [TopologicalSpace U] [TopologicalSpace B] [MeasurableSpace K] [SMul ℝ K] (ctx : Context U B K)

/-- Plancherel realizes each real solenoidal Hᵐ(Rᵈ) as a closed constrained weighted L² space.
Inputs: exists_fourier_complexify_iff_hermitian_eq, solenoidal_iff_fourier_transverse,
spatialWeakGradient_iff_fourier_ae. -/
def step1 : Prop :=
  ∀ u, ctx.realSolenoidal u → ctx.admissible (ctx.fourier u) ∧ ∀ m, ctx.sobolevSq m u = ∫ k, (1 + 4
    * Real.pi ^ 2 * ctx.freqSq k) ^ m * ctx.coeffNormSq (ctx.fourier u) k ∂ctx.freqMeasure

/-- Intersecting all orders gives an equivalence of Fréchet spaces and smooth representatives.
Inputs: S1. -/
def step2 : Prop :=
  Set.BijOn ctx.fourier {u | ctx.realSolenoidal u} {b | ctx.admissible b} ∧
  ContinuousOn ctx.fourier {u | ctx.realSolenoidal u} ∧
  ContinuousOn ctx.inverseFourier {b | ctx.admissible b} ∧
  (∀ u, ctx.realSolenoidal u → ctx.inverseFourier (ctx.fourier u) = u) ∧
  (∀ b, ctx.admissible b → ctx.realSolenoidal (ctx.inverseFourier b) ∧
    ctx.fourier (ctx.inverseFourier b) = b)

/-- The native angular test and the Schwartz version have precise additional conventions. Inputs:
S1, angularFourier, spectralMoment, Datum. -/
def step3 : Prop :=
  (∀ u, ctx.schwartzData u → ctx.rapidlyDecreasing (ctx.fourier u)) ∧ ∀ b k, ctx.angular b k =
    ctx.cycles b ((2 * Real.pi)⁻¹ • k)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.D2_EUCLID

namespace AttackOnStokes.Bridges.D2_EUCLID

open EuclideanSobolev MeasureTheory FourierTransform
open scoped ENNReal Real Topology
noncomputable section
variable {d : ℕ}

/-- The component selects only which angular-frequency evaluation is displayed.
All admissibility conditions and energies concern the full vector field. -/
def nativeContext (i : Fin d) : Context (Physical d) (Spectrum d) (Space d) where
  fourier := transform
  realSolenoidal := Solenoidal
  schwartzData a := SchwartzSpectrum a.val
  admissible := Admissible
  rapidlyDecreasing b := SchwartzSpectrum b.val
  sobolevSq := physicalEnergy
  angular b q := b.val i ((2 * π)⁻¹ • q)
  cycles b k := b.val i k
  inverseFourier := inverse
  coeffNormSq := coeffEnergy
  freqMeasure := volume
  freqSq k := ‖k‖ ^ 2

theorem nativeConclusion (i : Fin d) : conclusion (nativeContext i) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact ⟨(admissible_iff a).mp ha,fun m => energy_identity m a⟩
  · refine ⟨⟨fun a ha => (admissible_iff a).mp ha,?_,?_⟩,
      transform_continuous.continuousOn,inverse_continuous.continuousOn,(fun u _ => inverse_transform u),?_⟩
    · intro a _ a' _ h
      simpa only [nativeContext,inverse_transform] using congrArg inverse h
    · intro b hb
      exact ⟨inverse b,(admissible_iff (inverse b)).mpr (by rw [transform_inverse]; exact hb),transform_inverse b⟩
    · intro b hb
      exact ⟨(admissible_iff (inverse b)).mpr (by rw [transform_inverse]; exact hb),transform_inverse b⟩
  · exact ⟨fun a h => (fourier_schwartz_iff _).mp h,fun _ _ => rfl⟩

#print axioms nativeConclusion
end
end AttackOnStokes.Bridges.D2_EUCLID
