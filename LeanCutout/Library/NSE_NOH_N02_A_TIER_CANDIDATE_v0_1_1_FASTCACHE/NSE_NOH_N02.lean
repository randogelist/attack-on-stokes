import NSE_NOH

/-!
# N02: exact algebraic Fourier descent for x1-invariant data

Formalizes the mode-level part of invariantSplit without conflating a
Fourier-symbol identity with the analytic L2/distributional descent theorem.
The latter remains an explicit unresolved endpoint of NSE_NOH.AnalyticPorts.

All declarations below are independent of the Navier--Stokes PDE endpoints.
-/

set_option autoImplicit false
set_option maxHeartbeats 0

namespace NSE_NOH

noncomputable section

abbrev N02Mode2 := Fin 2 → ℤ
abbrev N02Mode3 := Fin 3 → ℤ

/- Coordinates are (x1,x2,x3); the missing Fourier coordinate is x1. -/
def N02ModeEmbed (h : N02Mode2) : N02Mode3 :=
  ![(0 : ℤ), h 0, h 1]

def N02ModeRestrict (k : N02Mode3) : N02Mode2 :=
  ![k 1, k 2]

theorem n02_restrict_embed (h : N02Mode2) :
    N02ModeRestrict (N02ModeEmbed h) = h := by
  funext j
  fin_cases j <;> rfl

theorem n02_embed_injective : Function.Injective N02ModeEmbed := by
  intro h l heq
  have hrestrict := congrArg N02ModeRestrict heq
  simpa only [n02_restrict_embed] using hrestrict

theorem n02_embed_restrict (k : N02Mode3) (hk : k 0 = 0) :
    N02ModeEmbed (N02ModeRestrict k) = k := by
  funext j
  fin_cases j <;> simp [N02ModeEmbed, N02ModeRestrict, hk]

/- The coefficients are the spectral coordinates of a vector distribution.
The following hypotheses are MODE-LEVEL statements. Their derivation from
WeakX1Invariant and WeakDivergenceFree is still an analytic obligation. -/
abbrev N02Coeff := N02Mode3 → Fin 3 → ℂ

def N02ModeDerivativeZero (F : N02Coeff) : Prop :=
  ∀ (k : N02Mode3) (j : Fin 3), (k 0 : ℂ) * F k j = 0

def N02ZeroCoordinateSupport (F : N02Coeff) : Prop :=
  ∀ k : N02Mode3, k 0 ≠ 0 → ∀ j : Fin 3, F k j = 0

theorem n02_mode0_complex_ne_zero (k : N02Mode3) (hk : k 0 ≠ 0) :
    (k 0 : ℂ) ≠ 0 := by
  exact_mod_cast hk

theorem n02_support_of_mode_derivative_zero
    (F : N02Coeff) (hF : N02ModeDerivativeZero F) :
    N02ZeroCoordinateSupport F := by
  intro k hk j
  exact (mul_eq_zero.mp (hF k j)).resolve_left
    (n02_mode0_complex_ne_zero k hk)

theorem n02_mode_derivative_zero_of_support
    (F : N02Coeff) (hF : N02ZeroCoordinateSupport F) :
    N02ModeDerivativeZero F := by
  intro k j
  by_cases hk : k 0 = 0
  · simp [hk]
  · rw [hF k hk j]
    simp

theorem n02_mode_derivative_zero_iff_support (F : N02Coeff) :
    N02ModeDerivativeZero F ↔ N02ZeroCoordinateSupport F := by
  constructor
  · exact n02_support_of_mode_derivative_zero F
  · exact n02_mode_derivative_zero_of_support F

/- Extraction and reassembly are exact, not just one-way implications. -/
def N02CoeffExtract (F : N02Coeff) : N02Mode2 → Fin 3 → ℂ :=
  fun h j => F (N02ModeEmbed h) j

theorem n02_coeff_reconstruct (F : N02Coeff)
    (hF : N02ModeDerivativeZero F) (k : N02Mode3) (j : Fin 3) :
    F k j =
      if k 0 = 0 then N02CoeffExtract F (N02ModeRestrict k) j else 0 := by
  by_cases hk : k 0 = 0
  · simp only [if_pos hk]
    change F k j = F (N02ModeEmbed (N02ModeRestrict k)) j
    rw [n02_embed_restrict k hk]
  · simp only [if_neg hk]
    exact n02_support_of_mode_derivative_zero F hF k hk j

theorem n02_coeff_determined_by_planar
    (F G : N02Coeff)
    (hF : N02ModeDerivativeZero F) (hG : N02ModeDerivativeZero G)
    (he : N02CoeffExtract F = N02CoeffExtract G) : F = G := by
  funext k j
  calc
    F k j = (if k 0 = 0 then N02CoeffExtract F (N02ModeRestrict k) j
      else 0) := n02_coeff_reconstruct F hF k j
    _ = (if k 0 = 0 then N02CoeffExtract G (N02ModeRestrict k) j
      else 0) := by rw [he]
    _ = G k j := (n02_coeff_reconstruct G hG k j).symm

/- Fourier divergence: the scalar (index 0) is unconstrained, while the
last two components satisfy exactly the planar divergence relation. -/
def N02ModeSolenoidal (F : N02Coeff) : Prop :=
  ∀ k : N02Mode3,
    (k 0 : ℂ) * F k 0 + (k 1 : ℂ) * F k 1 +
      (k 2 : ℂ) * F k 2 = 0

def N02PlanarSolenoidal (F : N02Coeff) : Prop :=
  ∀ h : N02Mode2,
    (h 0 : ℂ) * F (N02ModeEmbed h) 1 +
      (h 1 : ℂ) * F (N02ModeEmbed h) 2 = 0

theorem n02_planar_solenoidal_of_threeD (F : N02Coeff)
    (hF : N02ModeSolenoidal F) : N02PlanarSolenoidal F := by
  intro h
  have hs := hF (N02ModeEmbed h)
  simpa [N02ModeEmbed] using hs

theorem n02_threeD_solenoidal_of_planar
    (F : N02Coeff) (hSupport : N02ZeroCoordinateSupport F)
    (hPlanar : N02PlanarSolenoidal F) : N02ModeSolenoidal F := by
  intro k
  by_cases hk : k 0 = 0
  · have hp := hPlanar (N02ModeRestrict k)
    rw [← n02_embed_restrict k hk]
    simpa [N02ModeEmbed] using hp
  · have h0 := hSupport k hk 0
    have h1 := hSupport k hk 1
    have h2 := hSupport k hk 2
    simp [h0, h1, h2]

/- This records the exact spectral reduction, with no new PDE assumption. -/
theorem n02_divfree_iff_planar_under_support
    (F : N02Coeff) (hSupport : N02ZeroCoordinateSupport F) :
    N02ModeSolenoidal F ↔ N02PlanarSolenoidal F := by
  constructor
  · exact n02_planar_solenoidal_of_threeD F
  · exact n02_threeD_solenoidal_of_planar F hSupport

end
end NSE_NOH

