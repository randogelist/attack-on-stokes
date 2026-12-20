import RHRedURH.PrincipalCX
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main

/-!
The degree-one field case of the fourth-power estimate is unconditional.
For a cofinal tower, charge the difference of the two first Riesz means.
No density assertion about splitting primes follows from the principal row.
-/

set_option autoImplicit false
noncomputable section

namespace RHRedURH

open Filter NumberField Ideal IsDedekindDomain
open Secondgen.Admission.OddURH
open Secondgen.Admission.OddURH.WX03.Cyclotomic
open Secondgen.Admission.OddURH.SplitPNT
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

/-- At degree one the fundamental identity forces every e and f to be one. -/
theorem splits_rank_one (hd : Module.finrank ℚ K = 1) (p : Nat.Primes) :
    WX03.Descent.Split K p := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have total : (∑ Q : ↥(Above K p), Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ) = 1 := by
    refine Eq.trans ?_ hd
    rw [← RingOfIntegers.rank K]
    exact Ideal.sum_ramification_inertia_eq_finrank (below p) (𝓞 K)
  intro Q
  have he : Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ = 1 := by
    apply le_antisymm
    · rw [← total]
      exact Finset.single_le_sum (f := fun R : ↥(Above K p) =>
        R.val.ramificationIdx ℤ * R.val.inertiaDeg ℤ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ Q)
    · exact Nat.mul_pos (Q.val.ramificationIdx_pos ℤ) (Q.val.inertiaDeg_pos ℤ)
  exact ⟨Nat.dvd_one.mp ⟨_, he.symm⟩, Nat.dvd_one.mp ⟨_, he.symm.trans (mul_comm _ _)⟩⟩

theorem weight_rank_one (hd : Module.finrank ℚ K = 1) :
    fieldWeight K = PrincipalFourth.primeWeight := by
  funext n
  by_cases hn : n.Prime
  · have hs : splits K n := ⟨hn, splits_rank_one K hd ⟨n, hn⟩⟩
    simp [fieldWeight, weight, PrincipalFourth.primeWeight, hn, hs, hd]
  · simp [fieldWeight, weight, PrincipalFourth.primeWeight, hn]

theorem fourth_rank_one (hd : Module.finrank ℚ K = 1) {a : ℝ} (ha : 1/2 < a) (ha1 : a < 1) :
    FourthAt K a := by
  unfold FourthAt
  rw [weight_rank_one K hd]
  exact PrincipalFourth.fourth_of_product principalCX a ha ha1

theorem rationalFourth {a : ℝ} (ha : 1/2 < a) (ha1 : a < 1) : FourthAt ℚ a :=
  fourth_rank_one ℚ (by simp) ha ha1

/-- Only the upper side of this signed difference is needed. The weight
at a completely split prime includes the full field degree. -/
def SplitGapAt (a : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ m : ℕ in atTop,
    riesz PrincipalFourth.primeWeight (m^4) - riesz (fieldWeight K) (m^4) ≤
      D * ((m^4 : ℕ) : ℝ)^a

theorem fourth_of_gap {a : ℝ} (ha : 1/2 < a) (ha1 : a < 1)
    (gap : SplitGapAt K a) : FourthAt K a := by
  obtain ⟨B, hB, hq⟩ := PrincipalFourth.fourth_of_product principalCX a ha ha1
  obtain ⟨D, hD, hd⟩ := gap
  refine ⟨B + D, add_nonneg hB hD, ?_⟩
  filter_upwards [hq, hd] with m hm hgap
  rw [add_mul]
  linarith only [hm, hgap]

def SplitGap (T : Tower) : Prop :=
  UnboundedLevels (fun j => SplitGapAt (T.stage j).K (exponent j))

/-- The selected level, field, exponent and tower are unchanged. -/
theorem splitCX_of_gap {T : Tower} (gap : SplitGap T) : CX_PNT_SPLIT_FOURTH T := by
  intro J
  obtain ⟨j, hJ, hj, hgap⟩ := gap J
  obtain ⟨ha, ha1⟩ := exponent_range hj
  exact ⟨j, hJ, hj, fourth_of_gap (T.stage j).K ha ha1 hgap⟩

#print axioms rationalFourth
#print axioms splitCX_of_gap

end RHRedURH

end
