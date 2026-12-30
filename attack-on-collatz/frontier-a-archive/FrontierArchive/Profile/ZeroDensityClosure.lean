import FrontierArchive.Profile.FrontierTarget
import FrontierArchive.Profile.MazurLiteratureAnchor

set_option autoImplicit false

noncomputable section
open Filter

namespace CollatzZeroDensityATier

open CollatzBrutalChain
open CollatzHypothesisDischarge
open CollatzActualProfile
open CollatzDirectBasin
open CollatzHardFrontier

/-- Cofinal epsilon-form of zero lower normalized harmonic/logarithmic density
for the fixed predecessor basin of `c`. -/
def BasinLowerLogDensityZero (c : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ basinMass c N < ε

/-- ActualFrontier forces every fixed bad predecessor basin to have zero lower
normalized harmonic/logarithmic density. -/
theorem ACTUAL_FRONTIER_BAD_BASIN_LOWER_LOG_DENSITY_ZERO
    {c : ℕ} (hc : Bad c) (hFrontier : ActualFrontier) :
    BasinLowerLogDensityZero c := by
  intro ε hε N₀
  have hThird : 0 < ε / 3 := by linarith
  rcases GEOMETRIC_SELECTOR_AFTER (basinCoefficient c) (1 / 2)
      (by norm_num) (by norm_num) (ε / 3) hThird 1 with
    ⟨M, hM, hGeo⟩
  have hM1 : 1 ≤ M := by omega
  have hMR : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < M by omega)
  rcases HARMONIC_ERROR_EVENTUALLY_SMALL 1 (ε / 3) hThird with
    ⟨NErr, hErr⟩
  have hFrontEps : 0 < (ε / 3) / (M : ℝ) := div_pos hThird hMR
  rcases hFrontier ((ε / 3) / (M : ℝ)) hFrontEps
      (max 1 (max N₀ NErr)) with ⟨N, hN, hSmall⟩
  have hN1 : 1 ≤ N := by omega
  have hNN₀ : N₀ ≤ N := by omega
  have hNErr : NErr ≤ N := by omega
  have hHarm : 1 / DaggerMazur.H (N + 1) < ε / 3 := hErr N hNErr
  have hMul := mul_lt_mul_of_pos_left hSmall hMR
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMR
  have hCancel : (M : ℝ) * ((ε / 3) / (M : ℝ)) = ε / 3 := by
    calc
      (M : ℝ) * ((ε / 3) / (M : ℝ)) = ((ε / 3) / (M : ℝ)) * (M : ℝ) := mul_comm _ _
      _ = ε / 3 := div_mul_cancel₀ (ε / 3) hMne
  have hLayer : (M : ℝ) * layerMax N < ε / 3 := by
    simpa only [hCancel] using hMul
  have hBound := DIRECT_BASIN_TERMINAL_BOUND hc N M hN1 hM1
  refine ⟨N, hNN₀, ?_⟩
  linarith

/-- Positive lower natural predecessor density gives an eventual strictly
positive normalized harmonic/logarithmic mass for the same fixed basin. -/
theorem MAZUR_BAD_BASIN_EVENTUALLY_POSITIVE_LOG_MASS
    {c : ℕ}
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → η ≤ basinMass c N := by
  exact BASIN_POSITIVE_HARMONIC_GAP hDensity

/-- Zero lower basin mass from ActualFrontier contradicts positive predecessor
lower density for one fixed bad target. -/
theorem BAD_BASIN_ZERO_VS_MAZUR_CONTRADICTION
    {c : ℕ} (hc : Bad c)
    (hFrontier : ActualFrontier)
    (hDensity : DaggerMazur.PosLowerDensity (Predecessor c)) : False := by
  have hZero := ACTUAL_FRONTIER_BAD_BASIN_LOWER_LOG_DENSITY_ZERO hc hFrontier
  rcases MAZUR_BAD_BASIN_EVENTUALLY_POSITIVE_LOG_MASS hDensity with
    ⟨η, hη, N₀, hPos⟩
  rcases hZero η hη N₀ with ⟨N, hN, hSmall⟩
  have hLarge := hPos N hN
  linarith

/-- Core zero-density closure before binding Mazur as literature. -/
theorem ACTUAL_FRONTIER_MAZUR_ZERO_DENSITY_CLOSURE
    (hFrontier : ActualFrontier)
    (hPred : ActualPredecessorDensity) : Collatz := by
  classical
  by_contra hNot
  rcases NOT_COLLATZ_HAS_BAD hNot with ⟨n, hn⟩
  rcases BAD_HAS_ELIGIBLE_TARGET n hn with ⟨c, hc, hc3⟩
  exact BAD_BASIN_ZERO_VS_MAZUR_CONTRADICTION
    hc hFrontier (hPred c hc.1 hc3)

/-- Publication-facing theorem: with Mazur's established theorem as the sole
literature input, ActualFrontier implies ordinary Collatz. -/
theorem MAZUR_ACTUAL_FRONTIER_ZERO_DENSITY_IMPLIES_COLLATZ
    (hFrontier : ActualFrontier) : Collatz := by
  exact ACTUAL_FRONTIER_MAZUR_ZERO_DENSITY_CLOSURE
    hFrontier CollatzMazurLiterature.MAZUR_2026_PREDECESSOR_DENSITY

/-- Reverse direction is arithmetic. -/
theorem MAZUR_ACTUAL_FRONTIER_ZERO_DENSITY_IFF_COLLATZ :
    ActualFrontier ↔ Collatz := by
  constructor
  · exact MAZUR_ACTUAL_FRONTIER_ZERO_DENSITY_IMPLIES_COLLATZ
  · exact ACTUAL_FRONTIER_OF_COLLATZ

structure FrontierMajorantCertificate where
  U : ℕ → ℕ → ℝ
  sound : ActualLayerMajorant U
  cofinalSmall : CofinalDyadicMajorant U

theorem FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_ACTUAL_FRONTIER
    (C : FrontierMajorantCertificate) : ActualFrontier := by
  exact SOUND_MAJORANT_DISCHARGES_FRONTIER C.U C.sound C.cofinalSmall

theorem MAZUR_FRONTIER_MAJORANT_ZERO_DENSITY_IMPLIES_COLLATZ
    (C : FrontierMajorantCertificate) : Collatz := by
  exact MAZUR_ACTUAL_FRONTIER_ZERO_DENSITY_IMPLIES_COLLATZ
    (FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_ACTUAL_FRONTIER C)

end CollatzZeroDensityATier
