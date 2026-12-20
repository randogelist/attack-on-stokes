import FRONTIER_PRIME.Euler.LogarithmGrowth
import FRONTIER_PRIME.Euler.EntireLog
import FRONTIER_PRIME.Euler.GenusOrder

/-! A symmetric entire completion with the dyadic bound determines its
own genus-one product. All multiplicities belong to the completed
function and are then transported back to the original continuation. -/
namespace FrontierPrime.Expanded
open TheEndOfRH
attribute [local instance] kFieldNumberField
set_option autoImplicit false

private theorem index_order {Q : ℂ → ℂ} (hd : Differentiable ℂ Q) (h0 : Q 0 ≠ 0)
    (z : ℂ) : analyticOrderAt Q z =
      (Nat.card {i : EntireZeroIndex Q // i.1.val = z} : ℕ∞) := by
  let T := {i : EntireZeroIndex Q // i.1.val = z}
  by_cases hz : Q z = 0
  · let e : T ≃ Fin (analyticOrderNatAt Q z) :=
      { toFun := by
          rintro ⟨⟨⟨w, hw⟩, k⟩, h⟩
          change w = z at h
          subst w
          exact k
        invFun := fun k => ⟨⟨⟨z, hz⟩, k⟩, rfl⟩
        left_inv := by
          rintro ⟨⟨⟨w, hw⟩, k⟩, h⟩
          change w = z at h
          subst w
          rfl
        right_inv := by intro k; rfl }
    have ht : analyticOrderAt Q z ≠ ⊤ := by
      intro h
      exact h0 (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hd.analyticAt).mp h) 0)
    change analyticOrderAt Q z = (Nat.card T : ℕ∞)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin, analyticOrderNatAt]
    revert ht
    cases analyticOrderAt Q z using ENat.recTopCoe <;> simp
  · letI : IsEmpty T := ⟨fun i => hz ((congrArg Q i.property).symm.trans i.val.1.property)⟩
    change analyticOrderAt Q z = (Nat.card T : ℕ∞)
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    exact (hd.analyticAt z).analyticOrderAt_eq_zero.mpr hz

theorem dyadic_hadamard {Q : ℂ → ℂ} (hd : Differentiable ℂ Q) (h0 : Q 0 ≠ 0)
    (hg : DyadicGrowth Q) :
    ∃ A B : ℂ, ∀ z : ℂ, Q z = exponential A B z *
      ∏' i : EntireZeroIndex Q, genusFactor i.1.val z := by
  let ρ := fun i : EntireZeroIndex Q => i.1.val
  let P := fun z => ∏' i, genusFactor (ρ i) z
  have hn (i : EntireZeroIndex Q) : ρ i ≠ 0 := by
    intro h
    exact h0 ((congrArg Q h).symm.trans i.1.property)
  have hsum := inv_sq_from_growth hd h0 hg
  obtain ⟨hp,ho⟩ := genus_order ρ hsum hn
  have hp0 : P 0 ≠ 0 := by simp [P, genusFactor]
  obtain ⟨g,hdg,he⟩ := entire_log_of_order_eq hd hp h0 hp0
    (fun z => (index_order hd h0 z).trans (ho z).symm)
  have hb := genus_log_subquadratic ρ hsum hd hg hp hdg he
  refine ⟨g 0, deriv g 0, fun z => ?_⟩
  rw [he z, affine_of_subquadratic hdg hb z]
  <;> rfl

theorem E09_of_entire_growth {m n : ℕ} (F : DedekindContinuation (KField m n)) {Q : ℂ → ℂ}
    (hd : Differentiable ℂ Q)
    (hc : ∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z =
      completed (rCount m n) (cCount m n) (logDiscK m n) F.value z)
    (hs : ∀ z, Q (1 - z) = Q z)
    (hg : DyadicGrowth Q) : E09_HadamardProduct F := by
  have h0 : Q 0 ≠ 0 := by
    intro h
    have hh := ((completion_zero_iff F hd.continuous.continuousAt hc hs 0).mp h).1.1
    rw [Complex.zero_re] at hh
    exact lt_irrefl _ hh
  exact E09_of_growth_and_factorization F hd hc hs hg (dyadic_hadamard hd h0 hg)

end FrontierPrime.Expanded
