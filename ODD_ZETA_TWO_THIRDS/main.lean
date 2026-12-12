import Spine.Core
import Spine.Bounds
import Spine.Cert
import Spine.CorrectionSum
import Spine.Grids
import Spine.Localization
import Spine.Shift
import Spine.Moments
import Spine.Root
import Spine.Interpolation
import Spine.Kernel
import Spine.Zeta
import Spine.GridMoments
import Spine.Joint
import Spine.ShiftSeries

noncomputable section

namespace OddZetaTwoThirds

/-- The frozen unrestricted statement, expressed without real cube roots. -/
def ODD_ZETA_TWO_THIRDS : Prop :=
  ∀ N : ℕ, 10^22 ≤ N →
    ((8 * (10 : ℝ)^9) * (count oddZeta N : ℝ))^3 * Real.log (N : ℝ) ≥ (N : ℝ)^2

/-- This implication retains the small-form construction as an explicit premise. -/
theorem odd_zeta_two_thirds_of_forms
    (forms : ∀ N : ℕ, 10^22 ≤ N → ∀ r : ℕ, 16 ≤ r →
      (10 : ℝ)^26 * (r : ℝ)^3 * Real.log (r : ℝ) ≤ (2 * (N : ℝ) + 1)^2 →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc 1 N → 4 * I.card ≤ r →
      ∀ Q : ℕ, 0 < Q → SmallForm oddZeta (Finset.Icc 1 N \ I) Q) :
    ODD_ZETA_TWO_THIRDS := by
  intro N hN
  exact count_bound_of_forms oddZeta N hN (forms N hN)

/-- The outstanding construction at each admissible scale. Both sides of
the argument must use the same basis values and the same grid summands. -/
def MomentConstruction (x : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 10^22 ≤ N → ∀ r : ℕ, 16 ≤ r →
    (10 : ℝ)^26 * (r : ℝ)^3 * Real.log (r : ℝ) ≤ (2 * (N : ℝ) + 1)^2 →
    ∀ I : Finset ℕ, I ⊆ Finset.Icc 1 N → 4 * I.card ≤ r →
    ∀ n : ℕ, (∃ e : ℕ, n = 2^e) → 2*N+1 ≤ n → Nonempty (MomentData x N r I n)

/-- [T′] from the analytic construction. The argument does not require
an a priori bound on the denominators of the rational zeta values. -/
theorem odd_zeta_two_thirds_of_moments (build : MomentConstruction oddZeta) :
    ODD_ZETA_TWO_THIRDS := by
  apply odd_zeta_two_thirds_of_forms
  intro N hN r hr hrN I hI hcard Q _hQ
  have hN₁ : 1 ≤ N := (by norm_num : 1 ≤ (10 : ℕ)^22).trans hN
  obtain ⟨n, he, hn, hp, hpow⟩ := dyadic_length hN₁ r Q
  obtain ⟨d⟩ := build N hN r hr hrN I hI hcard n he hn
  exact d.smallForm hr hp hpow

/-- Literal asymptotic statement [T]. -/
def AsymptoticLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    c * (((N : ℝ)^2 / Real.log (N : ℝ)) ^ ((1 : ℝ) / 3)) ≤ (count oddZeta N : ℝ)

theorem asymptotic_of_cubic (h : ODD_ZETA_TWO_THIRDS) : AsymptoticLowerBound := by
  refine ⟨1 / (8 * (10 : ℝ)^9), by norm_num, 10^22, by norm_num, ?_⟩
  intro N hN
  exact root_count hN (Nat.cast_nonneg _) (h N hN)

theorem odd_zeta_asymptotic_of_moments (build : MomentConstruction oddZeta) :
    AsymptoticLowerBound :=
  asymptotic_of_cubic (odd_zeta_two_thirds_of_moments build)

/-- Concrete analytic work remaining at the sorted primitive grids. -/
def GridConstruction (x : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 10^22 ≤ N → ∀ r : ℕ, 16 ≤ r →
    (10 : ℝ)^26 * (r : ℝ)^3 * Real.log (r : ℝ) ≤ (2 * (N : ℝ) + 1)^2 →
    ∀ I : Finset ℕ, I ⊆ Finset.Icc 1 N → 4 * I.card ≤ r →
    ∀ n : ℕ, (∃ e : ℕ, n = 2^e) → 2*N+1 ≤ n → Nonempty (GridMoments x N r I n)

theorem moments_of_grids {x : ℕ → ℝ} (build : GridConstruction x) :
    MomentConstruction x := by
  intro N hN r hr hrN I hI hcard n he hn
  obtain ⟨g⟩ := build N hN r hr hrN I hI hcard n he hn
  have hN' : 24 ≤ N := (by norm_num : 24 ≤ (10 : ℕ)^22).trans hN
  exact ⟨g.toMoments hN' (by omega) (by omega)⟩

theorem odd_zeta_two_thirds_of_grids (build : GridConstruction oddZeta) :
    ODD_ZETA_TWO_THIRDS :=
  odd_zeta_two_thirds_of_moments (moments_of_grids build)

theorem odd_zeta_asymptotic_of_grids (build : GridConstruction oddZeta) :
    AsymptoticLowerBound :=
  asymptotic_of_cubic (odd_zeta_two_thirds_of_grids build)

end OddZetaTwoThirds

end
