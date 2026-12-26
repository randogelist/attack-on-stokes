import TheEndOfRH.GL2LitSymTransfer.Spine.Satake
import TheEndOfRH.GL2LitSymTransfer.Spine.AnchorPair

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler GL2Mismatch Filter
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K}

open scoped ComplexConjugate

/-- All good places of the vector, including any additional good places
which its chosen Hecke-class representative may omit. -/
def GoodSatake (D : Parameters K) : Prop :=
  ∀ (F : CuspEigen K) (w : PrimePlace K), w ∉ F.bad →
  ∃ α β : ℂ, eigenvalue F w = α + β ∧ ‖α * β‖ = 1 ∧
    conj (α + β) = α⁻¹ + β⁻¹ ∧
    ∀ n : ℕ, 0 < n → symExps D (systemOf F) n (.inl w) =
      Set.range fun j : Fin (n+1) =>
        ((n : ℝ) - (j.val : ℝ)) * (Real.log ‖α‖ / Real.log (q w : ℝ)) +
        (j.val : ℝ) * (Real.log ‖β‖ / Real.log (q w : ℝ))

theorem monomial_peak (n : ℕ) (a b : ℝ) :
    IsGreatest (Set.range fun j : Fin (n+1) =>
      ((n : ℝ) - (j.val : ℝ)) * a + (j.val : ℝ) * b) ((n : ℝ) * max a b) := by
  constructor
  · rcases le_total b a with h | h
    · refine ⟨⟨0, Nat.succ_pos n⟩, ?_⟩
      simp [max_eq_left h]
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
      simp [max_eq_right h]
  · rintro x ⟨j, rfl⟩
    have hj : (j.val : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr hj)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right a b) (by positivity : 0 ≤ (j.val : ℝ))
    linarith only [h₁, h₂]

theorem GoodSatake.peak (h : GoodSatake D) (F : CuspEigen K)
    (w : PrimePlace K) (hw : w ∉ F.bad) :
    PeakAt D (systemOf F) (.inl w) (traceHeight (q w) (eigenvalue F w)) := by
  obtain ⟨α, β, he, hd, ht, hpow⟩ := h F w hw
  intro n hn
  rw [hpow n hn, he, traceHeight_satake (EulerBox.two_le_norm w) hd ht]
  exact monomial_peak n _ _

theorem GoodSatake.anchorCap (h : GoodSatake D) : AnchorCap D := by
  intro π w hw hsmall n hn y hy
  have he : systemOf (representative π) = π := Subtype.ext (representative_spec π)
  have hz := (traceHeight_eq_zero_iff (EulerBox.two_le_norm w)
    (eigenvalue (representative π) w)).mpr hsmall.le
  have ha := h.peak (representative π) w hw
  rw [he, hz] at ha
  simpa only [mul_zero] using (ha n hn).2 hy

/-- No identification with D.theta is required for this conclusion. -/
theorem hecke_of_pairs (hs : Spread D) (hg : GoodSatake D)
    (pairs : CofinalPairs D) (F : CuspEigen K) (origin : OriginLower F)
    (v : PrimePlace K) (hv : v ∉ F.bad) : ‖eigenvalue F v‖ ≤ 2 := by
  obtain ⟨w, hw, _, hl⟩ := origin.small_prime ∅
  have hw0 := (traceHeight_eq_zero_iff (EulerBox.two_le_norm w) _).mpr hl.le
  have hle := peak_le hs pairs (hg.peak F v hv) (hg.peak F w hw)
  rw [hw0] at hle
  exact (traceHeight_eq_zero_iff (EulerBox.two_le_norm v) _).mp
    (le_antisymm hle (traceHeight_nonneg (EulerBox.two_le_norm v) _))

end R07GL2.LitSym
end
