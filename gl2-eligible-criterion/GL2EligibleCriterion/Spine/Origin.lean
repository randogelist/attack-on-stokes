import GL2FixedGap.main

/-!
BX09. Mixed nonvanishing at one by the ordinary positive Dirichlet series.
The extra place is omitted only in this auxiliary series. The two cleared
identities come from the diagonal poles and the reflected functional equation.
Neither identity prescribes a value for B at either possible singularity.
-/

set_option autoImplicit false
noncomputable section

namespace GL2RankinSelbergProducts.Forward
open GL2PairingData Filter
open scoped Topology Classical ComplexOrder

/-- After removal of the extra local factor, the ordinary series agrees with
`omitOne q B` in a far right half-plane. V and W absorb the other factors at
the respective ends. The mixed function enters twice in each comparison. -/
structure Auxiliary (L : ℂ → ℂ) where
  q : ℝ
  q_gt : 1 < q
  B : ℂ → ℂ
  a : ℕ → ℂ
  nonnegative : 0 ≤ a
  unit : a 1 = 1
  abscissa : ℝ
  abscissa_gt : 1 < abscissa
  bound : LSeries.abscissaOfAbsConv a ≤ abscissa
  matchesSeries : {z : ℂ | abscissa < z.re}.EqOn (omitOne q B) (LSeries a)
  away : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → DifferentiableAt ℂ B z
  V : ℂ → ℂ
  W : ℂ → ℂ
  analytic_one : AnalyticAt ℂ V 1
  analytic_zero : AnalyticAt ℂ W 0
  cleared_one : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 1 → B z * (z - 1)^2 = V z * (L z)^2
  cleared_zero : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → B z * z^2 = W z * (L (1 - z))^2

private theorem nearby_ne {x y : ℂ} (h : x ≠ y) : ∀ᶠ z in 𝓝 x, z ≠ y :=
  (show IsOpen {z : ℂ | z ≠ y} from isOpen_ne_fun continuous_id continuous_const).mem_nhds h

/-- Repair just the two point values and preserve all other values.
The analytic germs need only agree with B off their centers. -/
private theorem patch_product {B F G : ℂ → ℂ}
    (hB : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → DifferentiableAt ℂ B z)
    (hF : DifferentiableAt ℂ F 1) (hG : DifferentiableAt ℂ G 0)
    (eF : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 1 → B z = F z)
    (eG : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → B z = G z) :
    ∃ C : ℂ → ℂ, Differentiable ℂ C ∧ ∀ z : ℂ, z ≠ 0 → z ≠ 1 → C z = B z := by
  let C : ℂ → ℂ := fun z => if z = 0 then G 0 else if z = 1 then F 1 else B z
  have he (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1) : C z = B z := by simp [C, h0, h1]
  refine ⟨C, ?_, he⟩
  intro z
  by_cases hz : z = 0
  · subst z
    apply hG.congr_of_eventuallyEq
    filter_upwards [eG, nearby_ne (zero_ne_one : (0 : ℂ) ≠ 1)] with w hw hw1
    by_cases hw0 : w = 0
    · subst w
      simp [C]
    exact (he w hw0 hw1).trans (hw hw0)
  by_cases ho : z = 1
  · subst z
    apply hF.congr_of_eventuallyEq
    filter_upwards [eF, nearby_ne (one_ne_zero : (1 : ℂ) ≠ 0)] with w hw hw0
    by_cases hw1 : w = 1
    · subst w
      simp [C]
    exact (he w hw0 hw1).trans (hw hw1)
  apply (hB z hz ho).congr_of_eventuallyEq
  filter_upwards [nearby_ne hz, nearby_ne ho] with w hw0 hw1
  exact he w hw0 hw1

variable {L : ℂ → ℂ}

/-- A putative mixed zero cancels both possible double poles. The same
divided difference works at the reflected point because it is squared. -/
private theorem remove_both (A : Auxiliary L) (hL : AnalyticAt ℂ L 1) (h : L 1 = 0) :
    ∃ C : ℂ → ℂ, Differentiable ℂ C ∧ ∀ z : ℂ, z ≠ 0 → z ≠ 1 → C z = A.B z := by
  let D := dslope L 1
  have hD : AnalyticAt ℂ D 1 := by
    obtain ⟨p, hp⟩ := hL
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hfac (z : ℂ) : (z - 1) * D z = L z := by
    simpa only [smul_eq_mul, h, sub_zero, D] using sub_smul_dslope L 1 z
  have hd : DifferentiableAt ℂ (fun z : ℂ => D (1 - z)) 0 := by
    have hu : DifferentiableAt ℂ (fun z : ℂ => 1 - z) 0 := by fun_prop
    have hd' : DifferentiableAt ℂ D (1 - 0) := by simpa using hD.differentiableAt
    exact hd'.comp 0 hu
  let F : ℂ → ℂ := fun z => A.V z * (D z)^2
  let G : ℂ → ℂ := fun z => A.W z * (D (1 - z))^2
  have hF : DifferentiableAt ℂ F 1 :=
    A.analytic_one.differentiableAt.mul (hD.differentiableAt.pow 2)
  have hG : DifferentiableAt ℂ G 0 :=
    A.analytic_zero.differentiableAt.mul (hd.pow 2)
  refine patch_product A.away hF hG ?_ ?_
  · filter_upwards [A.cleared_one] with z hz
    intro hn
    apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hn))
    rw [hz hn, ← hfac z]
    unfold F
    ring
  · filter_upwards [A.cleared_zero] with z hz
    intro hn
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [hz hn, ← hfac (1 - z)]
    unfold G
    ring

/-- Positivity of the entire ordinary series would contradict its forced
zero at zero. No condition on a nonzero boundary height enters here. -/
theorem origin_nonzero (A : Auxiliary L) (hL : AnalyticAt ℂ L 1) : L 1 ≠ 0 := by
  intro h
  obtain ⟨C, hC, he⟩ := remove_both A hL h
  have hm : {z : ℂ | A.abscissa < z.re}.EqOn (omitOne A.q C) (LSeries A.a) := by
    intro z hz
    have hr : 1 < z.re := lt_trans A.abscissa_gt hz
    have h0 : z ≠ 0 := by
      intro hzero
      subst z
      norm_num at hr
    have h1 : z ≠ 1 := by
      intro hone
      subst z
      norm_num at hr
    rw [omitOne, he z h0 h1]
    exact A.matchesSeries hz
  let U : Ordinary 1 := {
    q := A.q
    q_gt := A.q_gt
    B := C
    a := A.a
    nonnegative := A.nonnegative
    unit := A.unit
    abscissa := A.abscissa
    bound := A.bound
    matchesSeries := hm
    away := fun z _ _ => hC z
    cancel_one := fun _ => hC 1
    cancel_zero := fun _ => hC 0 }
  exact Nat.one_ne_zero (BX02_origin U)

end GL2RankinSelbergProducts.Forward
end
