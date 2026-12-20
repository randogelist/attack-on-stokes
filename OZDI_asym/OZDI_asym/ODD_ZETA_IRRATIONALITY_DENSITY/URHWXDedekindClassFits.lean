import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassApprox
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Group.Units.Hom

/-!
# WX-02. Recovering a class model from arbitrarily accurate fits

A single coefficient sequence may use a different class character at
every length. Finiteness of the character group forces one character
to recur at unbounded lengths. No test for triviality is used here.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Filter NumberField
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {a b : ℕ → ℂ}

theorem finite_characters (K : Type) [Field K] [NumberField K] :
    Finite (ClassCharacter K) := by
  let f : ClassCharacter K → (ClassGroup (𝓞 K) →* ℂˣ) := fun χ => χ.toHomUnits
  refine Finite.of_injective f ?_
  intro χ ψ h
  exact MonoidHom.ext fun C => congrArg (fun u : ClassGroup (𝓞 K) →* ℂˣ => (u C : ℂ)) h

theorem error_zero (h : Same a b) (N : ℕ) : error a b N = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [h n (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1), sub_self, norm_zero]

theorem same_of_frequent_error {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (h : ∃ᶠ N in atTop, error a b N ≤ e N) : Same a b := by
  intro n hn
  have hentry : ∃ᶠ N in atTop, ‖a n / (n : ℂ) ^ 2 - b n / (n : ℂ) ^ 2‖ ≤ e N :=
    (h.and_eventually (eventually_ge_atTop n)).mono fun _ hN =>
      (entry_error (a := a) (b := b) hn hN.2).trans hN.1
  have hz : ‖a n / (n : ℂ) ^ 2 - b n / (n : ℂ) ^ 2‖ ≤ 0 :=
    le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds he hentry
  have hv := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))
  exact (div_left_inj' (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn : (n : ℂ) ≠ 0))).mp hv

/-- Any nonnegative tolerance tending to zero gives the same model. -/
theorem fits_iff_member (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hp : ∀ N, 0 ≤ e N) :
    (∃ᶠ N in atTop, ∃ χ : ClassCharacter K, error a (coefficient χ) N ≤ e N) ↔
      Member K a := by
  let _ : Finite (ClassCharacter K) := finite_characters K
  constructor
  · intro h
    obtain ⟨χ, hχ⟩ := frequently_exists.mp h
    exact ⟨χ, same_of_frequent_error he hχ⟩
  · rintro ⟨χ, hχ⟩
    refine (Eventually.of_forall fun N => ⟨χ, ?_⟩).frequently
    rw [error_zero hχ]
    exact hp N

theorem approx_iff_member (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ) :
    Approx K a ↔ Member K a := by
  have he : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ)) (g := fun N => (N : ℝ) + 1)
        (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  exact fits_iff_member K a he (fun N => by positivity)

#print axioms finite_characters
#print axioms fits_iff_member
#print axioms approx_iff_member

end Secondgen.Admission.OddURH.WX02.ClassTest

end
