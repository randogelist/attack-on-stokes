import Emperor.Forward
import Emperor.Inverse
import SingularClosure.InitialFourier
import SingularClosure.PeriodicFourierInjective

/-!
Actual physical Fourier equivalence

This module packages the actual cube Fourier integrals and the actual smooth
Fourier synthesis into inverse maps.  The physical side is the existing
`SingularClosure.SmoothSigmaZero` predicate, not an abstract sequence model.
The left inverse uses the existing unit-torus Fourier injectivity theorem.

Prepared by static source inspection against the pinned source snapshot.
No Lean execution or kernel verification is claimed by this file.
-/

set_option autoImplicit false

open SingularClosure
open scoped ContDiff

namespace Emperor

noncomputable section

/-- Actual real, smooth, periodic, divergence-free, mean-zero fields. -/
abbrev SmoothField : Type := {a : Field // SmoothSigmaZero a}

/-- Rapid Fourier data with the three concrete physical constraints. -/
abbrev FreqData : Type :=
  {c : FourierCoeff // AllWeightedMoments c ∧ SpectralReality c ∧
    SpectralMeanZero c ∧ SpectralSolenoidal c}

namespace FreqData

theorem allWeightedMoments (c : FreqData) : AllWeightedMoments c.val :=
  c.property.1

theorem reality (c : FreqData) : SpectralReality c.val :=
  c.property.2.1

theorem meanZero (c : FreqData) : SpectralMeanZero c.val :=
  c.property.2.2.1

theorem solenoidal (c : FreqData) : SpectralSolenoidal c.val :=
  c.property.2.2.2

end FreqData

/-- The forward map is exactly the physical cube Fourier integral. -/
def toFreqData (a : SmoothField) : FreqData :=
  ⟨datumFourierCoeff a.val,
    smoothPeriodic_weightedMoments a.val a.property.smooth a.property.periodic,
    datumFourierCoeff_reality a.val,
    smoothSigmaZero_fourier_meanZero a.property,
    smoothSigmaZero_fourier_solenoidal a.property⟩

/-- The inverse map is exactly the convergent smooth Fourier synthesis. -/
def toSmoothField (c : FreqData) : SmoothField :=
  ⟨smoothFourierSynthesis c.val,
    (physical_of_rapid c.val (FreqData.allWeightedMoments c) (FreqData.reality c)
      (FreqData.meanZero c) (FreqData.solenoidal c)).1⟩

@[simp]
theorem toFreqData_val (a : SmoothField) :
    (toFreqData a).val = datumFourierCoeff a.val := rfl

@[simp]
theorem toSmoothField_val (c : FreqData) :
    (toSmoothField c).val = smoothFourierSynthesis c.val := rfl

/-- Right inverse at the level of literal Fourier coefficients. -/
theorem datumFourierCoeff_toSmoothField (c : FreqData) :
    datumFourierCoeff (toSmoothField c).val = c.val :=
  (physical_of_rapid c.val (FreqData.allWeightedMoments c) (FreqData.reality c)
    (FreqData.meanZero c) (FreqData.solenoidal c)).2

/-- Left inverse at the level of actual pointwise physical fields. -/
theorem smoothFourierSynthesis_datumFourierCoeff (a : Field)
    (ha : SmoothSigmaZero a) :
    smoothFourierSynthesis (datumFourierCoeff a) = a := by
  have hrealization := physical_of_rapid (datumFourierCoeff a)
    (smoothPeriodic_weightedMoments a ha.smooth ha.periodic)
    (datumFourierCoeff_reality a)
    (smoothSigmaZero_fourier_meanZero ha)
    (smoothSigmaZero_fourier_solenoidal ha)
  exact datumFourierCoeff_injective_continuous_periodic
    (smoothFourierSynthesis (datumFourierCoeff a)) a
    hrealization.1.smooth.continuous ha.smooth.continuous
    hrealization.1.periodic ha.periodic hrealization.2

@[simp]
theorem toSmoothField_toFreqData (a : SmoothField) :
    toSmoothField (toFreqData a) = a := by
  apply Subtype.ext
  exact smoothFourierSynthesis_datumFourierCoeff a.val a.property

@[simp]
theorem toFreqData_toSmoothField (c : FreqData) :
    toFreqData (toSmoothField c) = c := by
  apply Subtype.ext
  exact datumFourierCoeff_toSmoothField c

/-- The actual physical/frequency bijection, including both inverse laws. -/
def fourierEquiv : SmoothField ≃ FreqData where
  toFun := toFreqData
  invFun := toSmoothField
  left_inv := toSmoothField_toFreqData
  right_inv := toFreqData_toSmoothField

@[simp]
theorem fourierEquiv_apply_val (a : SmoothField) :
    (fourierEquiv a).val = datumFourierCoeff a.val := rfl

@[simp]
theorem fourierEquiv_symm_apply_val (c : FreqData) :
    (fourierEquiv.symm c).val = smoothFourierSynthesis c.val := rfl

/-- Physical uniqueness is pointwise, rather than merely almost everywhere. -/
theorem smoothField_ext {a b : SmoothField}
    (h : datumFourierCoeff a.val = datumFourierCoeff b.val) : a = b := by
  apply Subtype.ext
  exact datumFourierCoeff_injective_continuous_periodic a.val b.val
    a.property.smooth.continuous b.property.smooth.continuous
    a.property.periodic b.property.periodic h

/-- Each constrained rapid sequence realizes one unique actual physical field. -/
theorem existsUnique_smoothField (c : FreqData) :
    ∃! a : SmoothField, datumFourierCoeff a.val = c.val := by
  refine ⟨toSmoothField c, datumFourierCoeff_toSmoothField c, ?_⟩
  intro a ha
  apply smoothField_ext
  exact ha.trans (datumFourierCoeff_toSmoothField c).symm

/-- The raw sequence characterization has no separate inversion premise. -/
theorem constraints_iff_exists_smoothField (c : FourierCoeff) :
    (AllWeightedMoments c ∧ SpectralReality c ∧ SpectralMeanZero c ∧
      SpectralSolenoidal c) ↔
    ∃ a : SmoothField, datumFourierCoeff a.val = c := by
  constructor
  · intro hc
    exact ⟨toSmoothField ⟨c, hc⟩, datumFourierCoeff_toSmoothField ⟨c, hc⟩⟩
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact (toFreqData a).property

/-- Reality, the zero mode, and solenoidality are derived from the field. -/
theorem fourierEquiv_constraints (a : SmoothField) :
    SpectralReality (fourierEquiv a).val ∧
    SpectralMeanZero (fourierEquiv a).val ∧
    SpectralSolenoidal (fourierEquiv a).val :=
  (fourierEquiv a).property.2

/-- The inverse recovers the physical smoothness, periodicity, divergence, and mean. -/
theorem fourierEquiv_symm_smoothSigmaZero (c : FreqData) :
    SmoothSigmaZero (fourierEquiv.symm c).val :=
  (fourierEquiv.symm c).property

end

end Emperor
