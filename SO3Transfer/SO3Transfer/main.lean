import SO3Transfer.Spine.Systems
import SO3Transfer.Spine.Catalogue

/-! Compact SO(3) obstruction. The final statement uses one fixed form.
Attaching every genuine automorphic representation to this model requires
the separate arithmetic and spectral identifications listed in README.md. -/
namespace SO3Transfer
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

/-- The diagonal transfer from the trivial character fails in the nonempty
class of adelic systems. Even infinitely many central matches are excluded. -/
theorem main :
    Nonempty CompactSystem ∧
    (∀ P : CompactSystem,
      {p : ℕ | p.Prime ∧ (P.param p = 1 ∨ P.param p = -1)}.Finite) ∧
    ¬ ∃ P : CompactSystem, WeakTransfer P.param := by
  refine ⟨⟨constantSystem⟩, fun P => P.finite_central, ?_⟩
  rintro ⟨P, hP⟩
  exact P.no_transfer hP

/-- Arithmetic interface. The compact quotient and spherical equations
are inputs. The finite rational eigenvector and its nonvanishing are derived. -/
theorem no_transfer_of_spherical_equations
    (hc : CompactQuotient) (F : Family) (hi : Invariant F)
    (K : Subgroup Away) (ho : IsOpen (K : Set Away))
    (hk : ∀ x : Away, ∀ k ∈ K, F (x * k) = F x)
    (hn : ∃ x R, F x R ≠ 0)
    (s : Parameters) (S : Set ℕ) (hS : S.Finite)
    (he : ∀ p : ℕ, p.Prime → p ∉ S → RightSum F p (satakeValue p (s p))) :
    ¬ WeakTransfer s := by
  let P : CompactSystem :=
    ⟨s, F, hi, locallyConstant_of_level F K ho hk, hc.values F, hn, S, hS, he⟩
  exact P.no_transfer

/-- Pointwise version before the normalization calculation. The spherical
sum is the list of p+1 values in normalized induction. The supplied group
elements are the intended right coset representatives. -/
def LocalEquation (F : Family) (s : Parameters) (p : ℕ) : Prop :=
  ∃ (z : ℂˣ) (g : SL(2, ℂ)) (t : Fin (p+1) → Away),
    s p = g * dualMap z * g⁻¹ ∧
    ∀ x : Away, ∀ R : Rot, ∑ k, F (x * t k) R = sphericalSum p z * F x R

theorem LocalEquation.to_rightSum {F : Family} {s : Parameters} {p : ℕ}
    (h : LocalEquation F s p) (hp : p.Prime) : RightSum F p (satakeValue p (s p)) := by
  obtain ⟨z, g, t, hs, he⟩ := h
  refine ⟨t, ?_⟩
  intro x
  apply ContinuousMap.ext
  intro R
  rw [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, he x R,
    hs, satakeValue_conjugate, sphericalSum_eq p hp.pos]

/-- Class one, an open right level and the raw local eigenfunction equations
are sufficient. No coefficient field or moment assumptions are supplied. -/
theorem no_transfer_of_class_one
    (U : Subgroup Away) (hc : IsCompact (U : Set Away))
    (hu : ∀ x : Away, ∃ γ : DiagonalPoint, γ.finitePart⁻¹ * x ∈ U)
    (F : Family) (hi : Invariant F)
    (K : Subgroup Away) (ho : IsOpen (K : Set Away))
    (hk : ∀ x : Away, ∀ k ∈ K, F (x * k) = F x)
    (hn : ∃ x R, F x R ≠ 0)
    (s : Parameters) (S : Set ℕ) (hS : S.Finite)
    (he : ∀ p : ℕ, p.Prime → p ∉ S → LocalEquation F s p) :
    ¬ WeakTransfer s :=
  no_transfer_of_spherical_equations (compactQuotient_of_class_one U hc hu)
    F hi K ho hk hn s S hS (fun p hp e => (he p hp e).to_rightSum hp)

/-- Independent problem-schema endpoint in the local, declaration-only mirror. -/
theorem catalogue_refutation : ¬ Catalogue.Claim :=
  Catalogue.refutation

end
end SO3Transfer
