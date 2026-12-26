import EmporerAllDimensions.Spine.WindowFourier

/-!
Scalar coordinate reduction. The local Fourier inputs are explicit.
The independently checkable Slice target provides the slice family in
the last two consequences.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.ScalarResult

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open DomainReduction SchwartzSplit ScalarBridge

/-- Sufficient local Fourier data. No synthesis-on-coefficients identity
and no uniqueness of the scalar expansion are required. -/
theorem scalar_of_windows (d : ℕ) [NeZero d] (D : WindowFourier.Data d) : ScalarRapid d :=
  WindowFourier.Data.scalar D

/-- A fixed-dimensional endpoint only needs a retraction in that dimension. -/
theorem domain_iff_retract (s : ∀ n : ℕ, 1 ≤ n → Slice n) (d : ℕ) (hd : 2 ≤ d) :
    DomainFrechetIso d ↔ Retract d := by
  letI : NeZero d := ⟨by omega⟩
  exact (domain_iff_scalar s d hd).trans (scalar_iff_retract d)

/-- It suffices to construct the local Fourier data in unboundedly many
dimensions. Integrating out a coordinate gives descent. -/
theorem domain_of_cofinal_windows
    (s : ∀ n : ℕ, 1 ≤ n → Slice n)
    (w : ∀ n : ℕ, 2 ≤ n → ∃ m ≥ n, Nonempty (WindowFourier.Data m))
    (d : ℕ) (hd : 2 ≤ d) : DomainFrechetIso d := by
  apply (domain_iff_scalar s d hd).mpr
  have descend (m : ℕ) (hm : d ≤ m) : ScalarRapid m → ScalarRapid d := by
    induction m, hm using Nat.le_induction with
    | base => exact id
    | succ k hk ih =>
      letI : NeZero k := ⟨by omega⟩
      exact fun h => ih (lower (s k (by omega)) h)
  obtain ⟨m,hm,⟨D⟩⟩ := w d hd
  letI : NeZero m := ⟨by omega⟩
  exact descend m hm (scalar_of_windows m D)

#check SchwartzSampling.rapid_retract
#check SchwartzWindows.piece_reconstruct
#check RapidAbsorption.of_retractions
#check of_expansion
#check scalar_iff_retract
#check domain_iff_scalar
#check domain_of_cofinal_windows

end EmporerAllDimensions.ScalarResult
end
