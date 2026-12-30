import FrontierArchive.Profile.FrontierATransport
import FrontierArchive.ConstructionFix.UpperHarmonicTransfer

set_option autoImplicit false

noncomputable section

/-!
# Frontier A localization bridge

This module moves the remaining Frontier-A obligation one level closer to the
actual arithmetic.

Instead of postulating a harmonic layer estimate, we ask for two finite facts:

* a sparse carrier at resolution `s`, with an affine prefix-count bound whose
  leading coefficient is the already-derived heavy/slope geometric envelope;
* localization of every actual square-root failure-layer point into that
  carrier outside one finite resolution-dependent prefix.

The count-to-harmonic conversion and the construction of
`FrontierATransportCertificate` are proved here.  Thus the remaining hard
Collatz statement is support localization, not an analytic density limit.
-/

namespace CollatzFrontierALocalization

open CollatzActualProfile
open CollatzFrontierATransport

/-- Arithmetic localization/count certificate.

`carrier s k n` may depend on the restart depth `k`; only the *same numerical
count envelope* must hold uniformly in `k`.  This is important: it does not
pretend that all dagger layers have the same residue support.
-/
structure FrontierALocalizationCertificate where
  carrier : ℕ → ℕ → ℕ → Prop
  cutoff : ℕ → ℕ
  countError : ℕ → ℝ
  countError_nonneg : ∀ s, 0 ≤ countError s
  carrier_count : ∀ s k N : ℕ,
    DaggerMazur.positiveCountR (carrier s k) N ≤
      slopeGeometricBound s * (N : ℝ) + countError s
  localize : ∀ s k n : ℕ,
    cutoff s ≤ n → failureLayer k n → carrier s k n

/-- Pointwise localization outside a finite prefix gives an unnormalized
harmonic-mass comparison with exactly one fixed exceptional term. -/
theorem LOCALIZATION_GIVES_MASS_BOUND
    (C : FrontierALocalizationCertificate)
    (s k X : ℕ) :
    DaggerMazur.mass (failureLayer k) X ≤
      DaggerMazur.mass (C.carrier s k) X + DaggerMazur.H (C.cutoff s) := by
  let G : ℕ → Prop := fun n => C.carrier s k n ∨ n < C.cutoff s
  have hsub : ∀ n, failureLayer k n → G n := by
    intro n hn
    by_cases hcut : C.cutoff s ≤ n
    · exact Or.inl (C.localize s k n hcut hn)
    · exact Or.inr (by omega)
  calc
    DaggerMazur.mass (failureLayer k) X
        ≤ DaggerMazur.mass G X :=
      DaggerMazur.mass_mono_set hsub X
    _ ≤ DaggerMazur.mass (C.carrier s k) X +
          DaggerMazur.mass (fun n => n < C.cutoff s) X := by
      exact DaggerMazur.mass_union_le (C.carrier s k)
        (fun n => n < C.cutoff s) X
    _ ≤ DaggerMazur.mass (C.carrier s k) X +
          DaggerMazur.H (C.cutoff s) := by
      exact add_le_add (le_refl (DaggerMazur.mass (C.carrier s k) X))
        (DaggerMazur.mass_lt_cutoff_le_H (C.cutoff s) X)

/-- The carrier prefix-count estimate converts to the desired harmonic carrier
bound with no asymptotic assumption. -/
theorem CARRIER_COUNT_GIVES_HARMONIC_BOUND
    (C : FrontierALocalizationCertificate)
    (s k X : ℕ) :
    DaggerMazur.mass (C.carrier s k) X ≤
      slopeGeometricBound s * DaggerMazur.H X + C.countError s := by
  apply DaggerMazur.harmonic_upper_of_positive_count
  intro N
  exact C.carrier_count s k N

/-- The localization certificate constructs the exact transport certificate
from v0.2.  Its finite error is completely explicit. -/
def localizationToTransport
    (C : FrontierALocalizationCertificate) : FrontierATransportCertificate where
  error := fun s => C.countError s + DaggerMazur.H (C.cutoff s)
  error_nonneg := by
    intro s
    exact add_nonneg (C.countError_nonneg s) (DaggerMazur.H_nonneg (C.cutoff s))
  layer_bound := by
    intro s N k hk
    let X : ℕ := N + 1
    have hmLoc := LOCALIZATION_GIVES_MASS_BOUND C s k X
    have hmCar := CARRIER_COUNT_GIVES_HARMONIC_BOUND C s k X
    have hm :
        DaggerMazur.mass (failureLayer k) X ≤
          slopeGeometricBound s * DaggerMazur.H X +
            (C.countError s + DaggerMazur.H (C.cutoff s)) := by
      linarith
    by_cases hH : DaggerMazur.H X = 0
    · have hmass0 : DaggerMazur.mass (failureLayer k) X = 0 := by
        apply le_antisymm
        · exact (DaggerMazur.mass_le_H (failureLayer k) X).trans_eq hH
        · exact DaggerMazur.mass_nonneg (failureLayer k) X
      change DaggerMazur.mass (failureLayer k) X / DaggerMazur.H X ≤
        slopeGeometricBound s +
          (C.countError s + DaggerMazur.H (C.cutoff s)) / DaggerMazur.H X
      rw [hH, hmass0]
      simpa using SLOPE_GEOMETRIC_BOUND_NONNEG s
    · have hHpos : 0 < DaggerMazur.H X :=
        lt_of_le_of_ne (DaggerMazur.H_nonneg X) (Ne.symm hH)
      change DaggerMazur.mass (failureLayer k) X / DaggerMazur.H X ≤
        slopeGeometricBound s +
          (C.countError s + DaggerMazur.H (C.cutoff s)) / DaggerMazur.H X
      rw [div_le_iff₀ hHpos]
      rw [add_mul, div_mul_cancel₀ _ hH]
      exact hm

/-- Pure arithmetic localization is sufficient for Frontier A.  Mazur is not
used here. -/
theorem LOCALIZATION_CERTIFICATE_IMPLIES_FRONTIER_A
    (C : FrontierALocalizationCertificate) : CollatzFrontierA.FrontierA :=
  TRANSPORT_CERTIFICATE_IMPLIES_FRONTIER_A (localizationToTransport C)

/-- Adding the single Mazur literature binding then gives ordinary Collatz. -/
theorem LOCALIZATION_CERTIFICATE_MAZUR_IMPLIES_COLLATZ
    (C : FrontierALocalizationCertificate) : CollatzBrutalChain.Collatz :=
  TRANSPORT_CERTIFICATE_MAZUR_IMPLIES_COLLATZ (localizationToTransport C)

end CollatzFrontierALocalization
