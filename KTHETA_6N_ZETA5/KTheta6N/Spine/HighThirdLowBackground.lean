import KTheta6N.Spine.HighCornerBackground
import KTheta6N.Spine.KThetaThirdBandMixedTerm
import KTheta6N.Spine.KThetaThirdBandGeometry
import KTheta6N.Spine.HighGroupWeightDepth

/-!
# Actual integral low-only background in the third band

Low retained indices a with d < a < p-d, d = 8n-p, have no high-pole
collision. Their complementary classes can therefore be paired before
the determinant expansion. This proves the isolation and integrality of
this concrete finite background; it does not yet establish the multi-pole
group bounds for the remaining classes.
-/

open Finset Polynomial
open scoped BigOperators

namespace KTheta.HighThirdLowBackground
noncomputable section

/-- Low-only poles are strictly between the two collision thresholds. -/
def lowOnly (n p : ℕ) : Finset ℕ :=
  (Family.poles n).filter (fun a => a < p ∧ 8*n-p < a ∧ a < p-(8*n-p))

/-- The retained pole labels outside the low-only background. -/
def exposed (n p : ℕ) : Finset ℕ :=
  (Family.poles n).filter (fun a => ¬ (a < p ∧ 8*n-p < a ∧ a < p-(8*n-p)))

/-- Apart from the complementary low pole p-a, a low-only pole has no
collision with any retained node. -/
theorem node_charge_zero (n p a c : ℕ) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (ha : a ∈ lowOnly n p) (hc : c ∈ Family.poles n)
    (hne : a ≠ c) (hcomp : c ≠ p-a) : Middle.nodeCharge p a c = 0 := by
  have ha' : a ∈ Family.poles n ∧ a < p ∧ 8*n-p < a ∧ a < p-(8*n-p) := by
    simpa only [lowOnly, Finset.mem_filter] using ha
  have haI := Finset.mem_Icc.mp ha'.1
  have hcI := Finset.mem_Icc.mp hc
  rw [HighCollisionArithmetic.nodeCharge_above_four n p a c (by omega) ha'.1 hc hne]
  split_ifs <;> omega

/-- Taking an available complement preserves the low-only collection. -/
theorem complement_mem (n p a : ℕ) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (ha : a ∈ lowOnly n p) (hcomp : p-a ∈ Family.poles n) :
    p-a ∈ lowOnly n p := by
  have ha' : a ∈ Family.poles n ∧ a < p ∧ 8*n-p < a ∧ a < p-(8*n-p) := by
    simpa only [lowOnly, Finset.mem_filter] using ha
  simp only [lowOnly, Finset.mem_filter]
  refine ⟨hcomp, ?_⟩
  omega

/-- The actual low-only collection satisfies every premise of the audited
isolated-singleton and complementary-pair integrality theorem. -/
theorem isolated_lowOnly (n p : ℕ) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n) :
    HighIsolatedBackground.IsolatedLowSet n p (lowOnly n p) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have ha' : a ∈ Family.poles n ∧ a < p ∧ 8*n-p < a ∧ a < p-(8*n-p) := by
      simpa only [lowOnly, Finset.mem_filter] using ha
    exact ⟨ha'.1, ha'.2.1⟩
  · intro a ha hcomp
    exact complement_mem n p a h16 h8 ha hcomp
  · intro a ha
    by_cases hcomp : p-a ∈ Family.poles n
    · simp only [if_pos hcomp]
      intro c hc
      have hc' := Finset.mem_erase.mp hc
      have hc'' := Finset.mem_erase.mp hc'.2
      have hpa : p-a ∈ lowOnly n p := complement_mem n p a h16 h8 ha hcomp
      have hap : a < p := ((Finset.mem_filter.mp ha).2).1
      have hback : p-(p-a) = a := by omega
      constructor
      · exact node_charge_zero n p a c h16 h8 ha hc''.2 (Ne.symm hc''.1) hc'.1
      · apply node_charge_zero n p (p-a) c h16 h8 hpa hc''.2 (Ne.symm hc'.1)
        simpa only [hback] using hc''.1
    · simp only [if_neg hcomp]
      intro c hc
      have hc' := Finset.mem_erase.mp hc
      apply node_charge_zero n p a c h16 h8 ha hc'.2 (Ne.symm hc'.1)
      intro he
      apply hcomp
      simpa only [← he] using hc'.2

/-- In the third band, the quotient plus every actual low-only pole matrix
is integral entrywise. The pair cancellation is internal to this result. -/
theorem lowOnly_background_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (i j : Fin (6*n)) :
    Apery.GV p (HighCornerBackground.lowBackground n (lowOnly n p) i j) 0 := by
  have hq := ThirdBandMixedTerm.quotient_entry_integral n p hn h16 i j
  have hs := HighCornerBackground.isolated_poleMatrix_sum_integral n p hn (by omega)
    (lowOnly n p) (isolated_lowOnly n p h16 h8) i j
  simpa only [HighCornerBackground.lowBackground, Matrix.add_apply, zero_add] using hq.add hs

/-- Subtracting the exposed pole matrices from the actual pencil leaves
exactly the integral quotient-plus-low-only background. -/
theorem exposed_residual_eq_background (n p : ℕ) :
    DetRankExpansion.actualResidual n (exposed n p) =
      HighCornerBackground.lowBackground n (lowOnly n p) := by
  classical
  have hsplit : (∑ a ∈ Family.poles n, HighRankOne.poleMatrix n a) =
      (∑ a ∈ lowOnly n p, HighRankOne.poleMatrix n a) +
        ∑ a ∈ exposed n p, HighRankOne.poleMatrix n a := by
    unfold lowOnly exposed
    rw [← Finset.sum_filter_add_sum_filter_not (Family.poles n)
      (fun a => a < p ∧ 8*n-p < a ∧ a < p-(8*n-p))]
  unfold DetRankExpansion.actualResidual DetRegroup.poleClass
    HighCornerBackground.lowBackground
  rw [HighRankOne.pencil_eq_quotient_add_poles, hsplit]
  abel

/-- Consequently the actual residual of the exposed pole set is
entrywise integral, without any isolation or background premise. -/
theorem exposed_residual_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (i j : Fin (6*n)) :
    Apery.GV p (DetRankExpansion.actualResidual n (exposed n p) i j) 0 := by
  rw [exposed_residual_eq_background]
  exact lowOnly_background_integral n p hn h16 h8 i j

/-- Every exposed label is p itself or one of the explicitly indexed
high-containing class members. This is a finite classification and does
not assert any valuation estimate for a selected class. -/
theorem exposed_classification (n p a : ℕ)
    (h16 : 16*n < 3*p) (h8 : p ≤ 8*n) (ha : a ∈ exposed n p) :
    a = p ∨ ∃ s ∈ Icc 1 (8*n-p),
      a = p+s ∨ a = p-s ∨ (a = s ∧ n < s) := by
  have ha' : a ∈ Family.poles n ∧ ¬ (a < p ∧ 8*n-p < a ∧ a < p-(8*n-p)) := by
    simpa only [exposed, Finset.mem_filter] using ha
  have haI := Finset.mem_Icc.mp ha'.1
  by_cases hgt : p < a
  · right
    refine ⟨a-p, ?_, Or.inl ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · omega
  · by_cases heq : a = p
    · exact Or.inl heq
    · have halt : a < p := by omega
      by_cases had : a ≤ 8*n-p
      · right
        refine ⟨a, ?_, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        · simp only [Finset.mem_Icc]
          omega
        · omega
      · have hnear : p-(8*n-p) ≤ a := by
          by_contra hnot
          have hlt : a < p-(8*n-p) := by omega
          exact ha'.2 ⟨halt, by omega, hlt⟩
        right
        refine ⟨p-a, ?_, Or.inr (Or.inl ?_)⟩
        · simp only [Finset.mem_Icc]
          omega
        · omega

/-- The actual whole-group bound can now use the correct integral exposed
background. Individual pole-weight estimates remain explicit here; the
additional collision gains for multi-pole groups are still needed. -/
theorem exposed_group_depth_of_weights (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (T : Finset ℕ) (r : ℕ → ℚ)
    (hw : ∀ a ∈ T, Apery.GV p (HighRankOne.poleWeight n a) (r a)) :
    Apery.GV p
      (∑ f ∈ HighPoleGrouping.poleChoices (6*n) (exposed n p) T,
        (DetRankExpansion.chosenMatrix (6*n) (DetRankExpansion.actualResidual n (exposed n p))
          (HighRankOne.poleWeight n) (fun a i => HighRankOne.poleVector a i)
          (fun a i => HighRankOne.poleVector a i) f).det)
      (∑ a ∈ T, r a) := by
  apply HighGroupWeightDepth.actual_group_depth_of_integral_residual n p (exposed n p) T r
  · exact exposed_residual_integral n p hn h16 h8
  · exact hw

end
end KTheta.HighThirdLowBackground
