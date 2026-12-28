import HilbertXII.Dirichlet.Spine.Modes

/-! BX105–106. Fiber averages, the actual relative trace, and span transfer. -/

noncomputable section
namespace HilbertXII.Dirichlet

open scoped IsMulCommutative Classical

/-- Average on the fiber of the specified group homomorphism, with
the normalization used when the map is surjective. -/
def fiberAvg {G C : Type*} [Group G] [Fintype G] [CommGroup C] [Fintype C]
    (π : G →* C) (g : C) (u : G → ℂ) : ℂ :=
  (Fintype.card C : ℂ) * ((Fintype.card G : ℂ)⁻¹ *
    ∑ σ, if π σ = g then u σ else 0)

/-- The normalized trace in (176), viewed as a map over the base field. -/
def normalizedTrace (K H P : Type*) [Field K] [Field H] [Field P]
    [Algebra K H] [Algebra K P] [Algebra H P] [IsScalarTower K H P] :
    P →ₗ[K] H :=
  (((Module.finrank H P : H)⁻¹ • Algebra.trace H P) : P →ₗ[H] H).restrictScalars K

section Trace
variable (K H P : Type*) [Field K] [Field H] [Field P]
  [Algebra K H] [Algebra K P] [Algebra H P] [IsScalarTower K H P]

theorem normalizedTrace_apply (y : P) :
    normalizedTrace K H P y =
      (Module.finrank H P : H)⁻¹ * Algebra.trace H P y := rfl

variable [CharZero H] [FiniteDimensional H P]

theorem normalizedTrace_algebraMap (x : H) :
    normalizedTrace K H P (algebraMap H P x) = x := by
  have hd : (Module.finrank H P : H) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [normalizedTrace_apply, Algebra.trace_algebraMap, nsmul_eq_mul, inv_mul_cancel_left₀ hd]

theorem normalizedTrace_surjective : Function.Surjective (normalizedTrace K H P) :=
  fun x => ⟨algebraMap H P x, normalizedTrace_algebraMap K H P x⟩

variable {P}

/-- The arithmetic input for BX106 is a spanning list in P. Its image
spans H even when some individual seeds have zero projection. -/
theorem normalizedTrace_span {I : Type*} (y : I → P) (hy : Submodule.span K (Set.range y) = ⊤) :
    Submodule.span K (Set.range (fun j => normalizedTrace K H P (y j))) = ⊤ := by
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨x, rfl⟩ := normalizedTrace_surjective K H P z
  have hx : x ∈ Submodule.span K (Set.range y) := by rw [hy]; trivial
  induction hx using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      exact Submodule.subset_span ⟨j, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul a u _ hu => rw [map_smul]; exact Submodule.smul_mem _ a hu

end Trace

section Tower
variable {K H P : Type*} [Field K] [Field H] [Field P]
  [Algebra K H] [Algebra K P] [Algebra H P] [IsScalarTower K H P]
  [FiniteDimensional K H] [FiniteDimensional K P] [FiniteDimensional H P]
  [IsGalois K P] [IsGalois H P] [IsAbelianGalois K H]

private theorem aut_card_tower :
    Fintype.card (P ≃ₐ[K] P) =
      Fintype.card (H ≃ₐ[K] H) * Fintype.card (P ≃ₐ[H] P) := by
  simp only [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
  exact (Module.finrank_mul_finrank K H P).symm

/-- Restriction sends all H-automorphisms to the identity. Multiplying
them by one chosen lift per element of Gal(H/K) enumerates Gal(P/K). -/
private theorem sum_on_fiber (π : (P ≃ₐ[K] P) →* (H ≃ₐ[K] H))
    (hπ : Function.Surjective π)
    (hc : ∀ (σ : P ≃ₐ[K] P) (x : H), σ (algebraMap H P x) = algebraMap H P (π σ x))
    (g : H ≃ₐ[K] H) (u : (P ≃ₐ[K] P) → ℂ) :
    ∃ α, π α = g ∧
      (∑ σ, if π σ = g then u σ else 0) =
        ∑ τ : P ≃ₐ[H] P, u (α * τ.restrictScalars K) := by
  have hlift : ∀ k, ∃ t, π t = k := hπ
  choose s hs using hlift
  have hk (τ : P ≃ₐ[H] P) : π (τ.restrictScalars K) = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap H P).injective
    rw [← hc]
    exact τ.commutes x
  let f : (H ≃ₐ[K] H) × (P ≃ₐ[H] P) → (P ≃ₐ[K] P) :=
    fun z => s z.1 * z.2.restrictScalars K
  have hf (k : H ≃ₐ[K] H) (τ : P ≃ₐ[H] P) : π (f (k, τ)) = k := by
    change π (s k * τ.restrictScalars K) = k
    rw [map_mul, hs, hk, mul_one]
  have hi : Function.Injective f := by
    rintro ⟨k, τ⟩ ⟨l, ξ⟩ he
    have hkl : k = l := (hf k τ).symm.trans ((congrArg π he).trans (hf l ξ))
    subst l
    change s k * τ.restrictScalars K = s k * ξ.restrictScalars K at he
    have hτ : τ = ξ := AlgEquiv.ext fun a => DFunLike.congr_fun (mul_left_cancel he) a
    rw [hτ]
  have hb : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨hi, (Fintype.card_prod _ _).trans (aut_card_tower (K := K) (H := H) (P := P)).symm⟩
  let e := Equiv.ofBijective f hb
  refine ⟨s g, hs g, ?_⟩
  rw [← e.sum_comp (fun σ => if π σ = g then u σ else 0), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl ?_
    intro τ _
    have h : π (e (g, τ)) = g := hf g τ
    rw [if_pos h] <;> rfl
  · intro l _ hlg
    refine Finset.sum_eq_zero ?_
    intro τ _
    have h : π (e (l, τ)) = l := hf l τ
    rw [h, if_neg hlg]

/-- BX105, finite part of (176). This identifies the fiber average with
the embedded Galois orbit of the normalized relative trace. -/
theorem fiberAvg_eq_orbit (π : (P ≃ₐ[K] P) →* (H ≃ₐ[K] H))
    (hπ : Function.Surjective π)
    (hc : ∀ (σ : P ≃ₐ[K] P) (x : H), σ (algebraMap H P x) = algebraMap H P (π σ x))
    (ιP : P →+* ℂ) (ιH : H →+* ℂ)
    (hi : ∀ x : H, ιP (algebraMap H P x) = ιH x) (g : H ≃ₐ[K] H) (y : P) :
    fiberAvg π g (fun σ => ιP (σ y)) = orbit K ιH (normalizedTrace K H P y) g := by
  obtain ⟨α, ha, he⟩ := sum_on_fiber π hπ hc g (fun σ => ιP (σ y))
  have hs : (∑ τ : P ≃ₐ[H] P, ιP ((α * τ.restrictScalars K) y)) =
      ιH (g (Algebra.trace H P y)) := by
    calc
      _ = ιP (α (∑ τ : P ≃ₐ[H] P, τ y)) := by
        rw [map_sum, map_sum] <;> rfl
      _ = _ := by rw [← trace_eq_sum_automorphisms, hc, ha, hi]
  have hcard := aut_card_tower (K := K) (H := H) (P := P)
  have hc' : Fintype.card (P ≃ₐ[H] P) = Module.finrank H P :=
    Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank H P)
  rw [hc'] at hcard
  have hne : (Fintype.card (H ≃ₐ[K] H) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold fiberAvg orbit
  rw [he, hs, hcard, Nat.cast_mul, normalizedTrace_apply, map_mul g, map_inv₀ g,
    map_natCast g, map_mul ιH, map_inv₀ ιH, map_natCast ιH]
  rw [mul_inv_rev]
  calc
    _ = ((Fintype.card (H ≃ₐ[K] H) : ℂ) * (Fintype.card (H ≃ₐ[K] H) : ℂ)⁻¹) *
        ((Module.finrank H P : ℂ)⁻¹ * ιH (g (Algebra.trace H P y))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hne, one_mul]

end Tower
end HilbertXII.Dirichlet
end
