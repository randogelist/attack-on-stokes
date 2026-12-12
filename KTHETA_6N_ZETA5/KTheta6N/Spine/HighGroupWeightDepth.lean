import KTheta6N.Spine.HighSelectedWeights
import KTheta6N.Spine.KThetaThirdBandMixedTerm
import KTheta6N.Spine.KThetaThirdBandLowDepth

/-!
# Group depth from the actual selected pole weights

The exact weight-product factorization yields a full-group Gauss bound
when the actual residual background is entrywise integral. In the third
band, taking the ambient set to be all retained poles makes that residual
the quotient matrix, whose integrality is already available. This bound
does not include the additional Vandermonde collision gains needed to close
the full third-band determinant budget.
-/

open Finset Polynomial
open scoped BigOperators

namespace KTheta.HighGroupWeightDepth
noncomputable section

/-- The frozen residual is precisely the quotient matrix after every
retained pole has been removed. -/
theorem full_residual_eq_quotient (n : ℕ) :
    DetRankExpansion.actualResidual n (Family.poles n) = HighRankOne.quotientMatrix n := by
  unfold DetRankExpansion.actualResidual DetRegroup.poleClass
  rw [HighRankOne.pencil_eq_quotient_add_poles]
  exact add_sub_cancel_right _ _

/-- Every optional geometric row factor is integral. -/
theorem optionVector_integral (n p : ℕ) [Fact p.Prime]
    (f : Fin (6*n) → Option ℕ) (i : Fin (6*n)) :
    Apery.GV p (HighSelectedWeights.optionVector (6*n)
      (fun a j => HighRankOne.poleVector a j) i (f i)) 0 := by
  cases hf : f i with
  | none =>
      simpa [HighSelectedWeights.optionVector, hf] using
        (Apery.GV.C (p := p) (Apery.VG.one (p := p)))
  | some a =>
      simpa only [HighSelectedWeights.optionVector, hf, HighRankOne.poleVector] using
        (Apery.GV.C (Phase5Tail.node_power_integral p a i.val))

/-- Bare chosen matrices are integral when the actual residual is. -/
theorem bare_det_integral (n p : ℕ) [Fact p.Prime] (S : Finset ℕ)
    (hB : ∀ i j, Apery.GV p (DetRankExpansion.actualResidual n S i j) 0)
    (f : Fin (6*n) → Option ℕ) :
    Apery.GV p (DetRankExpansion.bareMatrix (6*n)
      (DetRankExpansion.actualResidual n S)
      (fun a j => HighRankOne.poleVector a j) f).det 0 := by
  have hd := Apery.det_GV (p := p)
    (DetRankExpansion.bareMatrix (6*n) (DetRankExpansion.actualResidual n S)
      (fun a j => HighRankOne.poleVector a j) f)
    (fun _ => 0) (fun _ => 0) (by
      intro i j
      cases hf : f i with
      | none =>
          simpa only [DetRankExpansion.bareMatrix, Matrix.of_apply,
            DetRankExpansion.bareRow, hf, zero_add] using hB i j
      | some a =>
          simpa only [DetRankExpansion.bareMatrix, Matrix.of_apply,
            DetRankExpansion.bareRow, hf, HighRankOne.poleVector, zero_add] using
              (Apery.GV.C (Phase5Tail.node_power_integral p a j.val)))
  simpa only [Finset.sum_const_zero, zero_add] using hd

/-- An entire selected-pole group has depth at least the sum of the
individual selected-weight depths, provided the actual residual is integral. -/
theorem actual_group_depth_of_integral_residual (n p : ℕ) [Fact p.Prime]
    (S T : Finset ℕ) (r : ℕ → ℚ)
    (hB : ∀ i j, Apery.GV p (DetRankExpansion.actualResidual n S i j) 0)
    (hw : ∀ a ∈ T, Apery.GV p (HighRankOne.poleWeight n a) (r a)) :
    Apery.GV p
      (∑ f ∈ HighPoleGrouping.poleChoices (6*n) S T,
        (DetRankExpansion.chosenMatrix (6*n) (DetRankExpansion.actualResidual n S)
          (HighRankOne.poleWeight n) (fun a i => HighRankOne.poleVector a i)
          (fun a i => HighRankOne.poleVector a i) f).det)
      (∑ a ∈ T, r a) := by
  rw [HighSelectedWeights.actual_group_factor]
  have hwprod : Apery.GV p (∏ a ∈ T, HighRankOne.poleWeight n a)
      (∑ a ∈ T, r a) := by
    apply Apery.GV.prod T
    intro a ha
    exact hw a ha
  have hsum : Apery.GV p
      (∑ f ∈ HighPoleGrouping.poleChoices (6*n) S T,
        (∏ i, HighSelectedWeights.optionVector (6*n)
          (fun a j => HighRankOne.poleVector a j) i (f i)) *
        (DetRankExpansion.bareMatrix (6*n) (DetRankExpansion.actualResidual n S)
          (fun a j => HighRankOne.poleVector a j) f).det) 0 := by
    apply Apery.GV.sum
    intro f hf
    have hv : Apery.GV p (∏ i, HighSelectedWeights.optionVector (6*n)
        (fun a j => HighRankOne.poleVector a j) i (f i)) 0 := by
      have hv' : Apery.GV p (∏ i, HighSelectedWeights.optionVector (6*n)
          (fun a j => HighRankOne.poleVector a j) i (f i))
          (∑ _i : Fin (6*n), (0 : ℚ)) :=
        Apery.GV.prod (p := p) (Finset.univ : Finset (Fin (6*n)))
          (fun i _ => optionVector_integral n p f i)
      simpa only [Finset.sum_const_zero] using hv'
    simpa only [zero_add] using hv.mul (bare_det_integral n p S hB f)
  simpa only [add_zero] using hwprod.mul hsum

/-- In the third band the full retained-pole ambient set gives an
unconditional residual-integrality instance of the whole-group bound. -/
theorem third_band_full_group_depth (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (T : Finset ℕ) (r : ℕ → ℚ)
    (hw : ∀ a ∈ T, Apery.GV p (HighRankOne.poleWeight n a) (r a)) :
    Apery.GV p
      (∑ f ∈ HighPoleGrouping.poleChoices (6*n) (Family.poles n) T,
        (DetRankExpansion.chosenMatrix (6*n)
          (DetRankExpansion.actualResidual n (Family.poles n))
          (HighRankOne.poleWeight n) (fun a i => HighRankOne.poleVector a i)
          (fun a i => HighRankOne.poleVector a i) f).det)
      (∑ a ∈ T, r a) := by
  apply actual_group_depth_of_integral_residual n p (Family.poles n) T r
  · intro i j
    rw [full_residual_eq_quotient]
    exact ThirdBandMixedTerm.quotient_entry_integral n p hn h16 i j
  · exact hw

/-- The actual no-pole group is integral in the third band. -/
theorem third_band_empty_group_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) :
    Apery.GV p
      (∑ f ∈ HighPoleGrouping.poleChoices (6*n) (Family.poles n) ∅,
        (DetRankExpansion.chosenMatrix (6*n)
          (DetRankExpansion.actualResidual n (Family.poles n))
          (HighRankOne.poleWeight n) (fun a i => HighRankOne.poleVector a i)
          (fun a i => HighRankOne.poleVector a i) f).det) 0 := by
  have h := third_band_full_group_depth n p hn h16 ∅ (fun _ => 0) (by simp)
  simpa only [Finset.sum_empty] using h

/-- Every actual singleton group for a high retained pole has depth at
least -7 in the third band, without a background or minor premise. -/
theorem third_band_high_singleton_depth (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (ha : a ∈ Family.poles n) (hpa : p < a) :
    Apery.GV p
      (∑ f ∈ HighPoleGrouping.poleChoices (6*n) (Family.poles n) {a},
        (DetRankExpansion.chosenMatrix (6*n)
          (DetRankExpansion.actualResidual n (Family.poles n))
          (HighRankOne.poleWeight n) (fun b i => HighRankOne.poleVector b i)
          (fun b i => HighRankOne.poleVector b i) f).det) (-7) := by
  have h := third_band_full_group_depth n p hn h16 {a} (fun _ => -7) (by
    intro b hb
    have he : b = a := Finset.mem_singleton.mp hb
    subst b
    exact ThirdBandRegularizedDepth.high_pole_weight n p a hn h16 h8 ha hpa)
  simpa only [Finset.sum_singleton] using h

/-- The singleton group at a protected high pole has the sharper actual
depth -2, with every required premise discharged. -/
theorem third_band_protected_high_singleton_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.GV p
      (∑ f ∈ HighPoleGrouping.poleChoices (6*n) (Family.poles n) {p+s},
        (DetRankExpansion.chosenMatrix (6*n)
          (DetRankExpansion.actualResidual n (Family.poles n))
          (HighRankOne.poleWeight n) (fun b i => HighRankOne.poleVector b i)
          (fun b i => HighRankOne.poleVector b i) f).det) (-2) := by
  have h := third_band_full_group_depth n p hn h16 {p+s} (fun _ => -2) (by
    intro b hb
    have he : b = p+s := Finset.mem_singleton.mp hb
    subst b
    exact ThirdBandRegularizedDepth.protected_high_pole_weight n p s
      hn h16 h8 hs hprotect)
  simpa only [Finset.sum_singleton] using h

/-- The complementary low singleton in a protected class has actual
depth at least 3. -/
theorem third_band_protected_low_singleton_depth (n p s : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (hs : s ∈ Icc 1 (8*n-p)) (hprotect : s ≤ n) :
    Apery.GV p
      (∑ f ∈ HighPoleGrouping.poleChoices (6*n) (Family.poles n) {p-s},
        (DetRankExpansion.chosenMatrix (6*n)
          (DetRankExpansion.actualResidual n (Family.poles n))
          (HighRankOne.poleWeight n) (fun b i => HighRankOne.poleVector b i)
          (fun b i => HighRankOne.poleVector b i) f).det) 3 := by
  have h := third_band_full_group_depth n p hn h16 {p-s} (fun _ => 3) (by
    intro b hb
    have he : b = p-s := Finset.mem_singleton.mp hb
    subst b
    exact ThirdBandLowDepth.protected_low_pole_weight n p s hn h16 h8 hs hprotect)
  simpa only [Finset.sum_singleton] using h

end
end KTheta.HighGroupWeightDepth
