import Mathlib

/-!
# Character averages for ray identification

Pairing with the inverse character detects membership in a finite support.
The finite group itself need not be abelian.
-/

namespace HilbertXII.RayIdentification

set_option autoImplicit false

variable {ι : Type*} {H : Type*} [Group H] [Fintype H]

private theorem pair_sum_zero (χ ψ : H →* ℂ) (hne : χ ≠ ψ) :
    (∑ u : H, χ u * ψ (u⁻¹)) = 0 := by
  classical
  have hsep : ∃ v : H, χ v ≠ ψ v := by
    by_contra hn
    apply hne
    apply MonoidHom.ext
    intro v
    by_contra hv
    exact hn ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hsep
  let f : H → ℂ := fun u => χ u * ψ (u⁻¹)
  have hshift : (∑ u : H, f (v * u)) = ∑ u : H, f u :=
    Equiv.sum_comp (Equiv.mulLeft v) f
  have hpair (u : H) : ψ v * ψ ((v * u)⁻¹) = ψ (u⁻¹) := by
    rw [mul_comm, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have heq : χ v * (∑ u : H, f u) = ψ v * (∑ u : H, f u) := by
    calc
      χ v * (∑ u : H, f u) = ψ v * (∑ u : H, f (v * u)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro u _
        calc
          χ v * f u = χ (v * u) * ψ (u⁻¹) := by
            dsimp only [f]
            rw [map_mul, mul_assoc]
          _ = χ (v * u) * (ψ v * ψ ((v * u)⁻¹)) := by rw [hpair]
          _ = ψ v * f (v * u) := mul_left_comm _ _ _
      _ = ψ v * (∑ u : H, f u) := by rw [hshift]
  have hz : (χ v - ψ v) * (∑ u : H, f u) = 0 := by
    rw [sub_mul, heq, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hv)

private theorem pair_sum_self (χ : H →* ℂ) :
    (∑ u : H, χ u * χ (u⁻¹)) = (Fintype.card H : ℂ) := by
  calc
    _ = ∑ _u : H, (1 : ℂ) := by
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [← map_mul, mul_inv_cancel, map_one]
    _ = _ := by simp

private theorem support_pairing [DecidableEq ι]
    (θ : ι → H →* ℂ) (hθ : Function.Injective θ) (S : Finset ι) (j : ι) :
    (∑ u : H, (∑ i ∈ S, θ i u) * θ j (u⁻¹)) =
      if j ∈ S then (Fintype.card H : ℂ) else 0 := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ S, (if i = j then (Fintype.card H : ℂ) else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hij : i = j
      · subst i
        rw [if_pos rfl]
        exact pair_sum_self (θ j)
      · rw [if_neg hij]
        exact pair_sum_zero (θ i) (θ j) (fun he => hij (hθ he))
    _ = _ := by simp

/-- Nonzero constant weights preserve the support of a character sum. -/
theorem weighted_support_eq (θ : ι → H →* ℂ) (hθ : Function.Injective θ)
    (S T : Finset ι) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ u : H, a * (∑ i ∈ S, θ i u) = b * (∑ i ∈ T, θ i u)) :
    S = T := by
  classical
  have hnum : Fintype.card H ≠ 0 :=
    ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩)
  have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast hnum
  apply Finset.ext
  intro j
  have hp :
      a * (∑ u : H, (∑ i ∈ S, θ i u) * θ j (u⁻¹)) =
      b * (∑ u : H, (∑ i ∈ T, θ i u) * θ j (u⁻¹)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [← mul_assoc, h u, mul_assoc]
  rw [support_pairing θ hθ S j, support_pairing θ hθ T j] at hp
  constructor
  · intro hs
    by_contra ht
    rw [if_pos hs, if_neg ht, mul_zero] at hp
    exact mul_ne_zero ha hc hp
  · intro ht
    by_contra hs
    rw [if_neg hs, if_pos ht, mul_zero] at hp
    exact mul_ne_zero hb hc hp.symm

/-- The uniform averages in the ray comparison determine their labels. -/
theorem normalized_support_eq (θ : ι → H →* ℂ) (hθ : Function.Injective θ)
    (S T : Finset ι) (hS : S.Nonempty) (hT : T.Nonempty)
    (h : ∀ u : H, (S.card : ℂ)⁻¹ * (∑ i ∈ S, θ i u) =
      (T.card : ℂ)⁻¹ * (∑ i ∈ T, θ i u)) : S = T := by
  have hs : (S.card : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Finset.card_pos.mpr hS))
  have ht : (T.card : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Finset.card_pos.mpr hT))
  exact weighted_support_eq θ hθ S T _ _ (inv_ne_zero hs) (inv_ne_zero ht) h

end HilbertXII.RayIdentification
