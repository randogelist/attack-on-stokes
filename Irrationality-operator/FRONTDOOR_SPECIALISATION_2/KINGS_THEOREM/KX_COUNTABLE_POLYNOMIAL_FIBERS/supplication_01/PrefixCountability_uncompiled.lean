import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_POLYNOMIAL_TAYLOR_DOMINANCE.«main-endpoints».Endpoint
import Mathlib.Data.Countable.Basic

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- A set of prefix-isolated points in a set of natural-digit codes is countable.
No compactness, measure, or global isolation is assumed. -/
theorem countable_of_prefix_isolation {b : ℕ} {R S : Set (FullCode b)}
    (hsub : R ⊆ S)
    (hiso : ∀ c ∈ R, ∃ J : ℕ, ∀ d ∈ S, prefixAgree J c d → d = c) :
    R.Countable := by
  classical
  let Rj : ℕ → Set (FullCode b) := fun J =>
    {c | c ∈ R ∧ ∀ d ∈ S, prefixAgree J c d → d = c}
  have hJ : ∀ J : ℕ, (Rj J).Countable := by
    intro J
    let f : Rj J → Fin J → ℕ := fun c j => c.val.val j.val
    have hf : Function.Injective f := by
      intro c d h
      apply Subtype.ext
      have hc : c.val ∈ R ∧ ∀ e ∈ S, prefixAgree J c.val e → e = c.val := c.property
      have hd : d.val ∈ R ∧ ∀ e ∈ S, prefixAgree J d.val e → e = d.val := d.property
      exact (hc.2 d.val (hsub hd.1) (fun j hj => congrFun h ⟨j, hj⟩)).symm
    letI : Countable (Rj J) := hf.countable
    exact Set.to_countable (Rj J)
  refine (Set.countable_iUnion hJ).mono ?_
  intro c hc
  obtain ⟨J, h⟩ := hiso c hc
  exact Set.mem_iUnion.mpr ⟨J, show c ∈ Rj J from ⟨hc, h⟩⟩

theorem kx04_regular_countable (hIso : KX03) (b : ℕ) (hb : 2 ≤ b)
    (P : ComplexPolynomial) : (regularZeros b P).Countable :=
  countable_of_prefix_isolation (fun _ hc => hc.1) (hIso b hb P)

end NumberTheory.FrontdoorSpecialisation2.Kings
