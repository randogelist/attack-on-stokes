import Mathlib

/-! BX113. The ray group A acts through its Artin quotient over E.
The target J is the image of the norm, not the whole ray group of K.
Construction of the common conductor and the residue-symbol computation
are arithmetic inputs. -/
noncomputable section
namespace HilbertXII.Reductions

variable {A J U : Type*} [Group A] [Group J] [Group U]

/-- Descent along a surjective norm, including uniqueness. -/
theorem norm_factor_iff (N : A →* J) (hN : Function.Surjective N) (χ : A →* U) :
    (∀ t, N t = 1 → χ t = 1) ↔ ∃! ψ : J →* U, ψ.comp N = χ := by
  constructor
  · intro h
    choose s hs using hN
    have eq (a b : A) (hab : N a = N b) : χ a = χ b := by
      have hh := h (a / b) (by rw [map_div, div_eq_one]; exact hab)
      rw [map_div, div_eq_one] at hh
      exact hh
    let ψ : J →* U :=
      { toFun := fun j => χ (s j)
        map_one' := h _ (hs 1)
        map_mul' := by
          intro j k
          rw [← map_mul]
          exact eq _ _ (by rw [hs, map_mul, hs, hs]) }
    refine ⟨ψ, ?_, ?_⟩
    · exact MonoidHom.ext fun t => eq _ _ (hs (N t))
    · intro φ hφ
      apply MonoidHom.ext
      intro j
      change φ j = χ (s j)
      have hh : φ (N (s j)) = χ (s j) := DFunLike.congr_fun hφ _
      rwa [hs] at hh
  · rintro ⟨ψ, hψ, _⟩ t ht
    rw [← hψ, MonoidHom.comp_apply, ht, map_one]

/-- A common finite ray extension L/E, and the restriction to P = H E.
The kernel identity is the functoriality input for the norm of ideals. -/
structure NormData (E L A J : Type*) [Field E] [Field L] [Algebra E L]
    [Group A] [Group J] where
  P : IntermediateField E L
  art : A →* (L ≃ₐ[E] L)
  art_onto : Function.Surjective art
  N : A →* J
  onto : Function.Surjective N
  kernel : ∀ t, N t = 1 ↔ art t ∈ P.fixingSubgroup

namespace NormData
variable {E L : Type*} [Field E] [Field L] [Algebra E L]
  (D : NormData E L A J)

/-- Power identities yield a root character. Matching it to the computed
residue character on ideal generators is a separate arithmetic step. -/
theorem power_character {n : ℕ} {y : L} (hy : y ≠ 0) (a : E)
    (ha : y ^ n = algebraMap E L a)
    (hμ : ∀ ξ : L, ξ ^ n = 1 → ∀ t, D.art t ξ = ξ) :
    ∃ χ : A →* Lˣ, (∀ t, D.art t y = (χ t : L) * y) ∧
      ∀ t, χ t ^ n = 1 := by
  let c (t : A) := D.art t y / y
  have hc (t : A) : c t * y = D.art t y := div_mul_cancel₀ _ hy
  have hp (t : A) : c t ^ n = 1 := by
    unfold c
    rw [div_pow, ← map_pow, ha, (D.art t).commutes]
    exact div_self (ha ▸ pow_ne_zero n hy)
  have hn (t : A) : c t ≠ 0 := by
    refine div_ne_zero ?_ hy
    intro h
    exact hy ((D.art t).injective (h.trans (map_zero (D.art t)).symm))
  let χ : A →* Lˣ :=
    { toFun := fun t => Units.mk0 _ (hn t)
      map_one' := by
        apply Units.ext
        change c 1 = 1
        unfold c
        rw [map_one]
        exact div_self hy
      map_mul' := by
        intro s t
        apply Units.ext
        change c (s * t) = c s * c t
        apply mul_right_cancel₀ hy
        rw [hc, map_mul D.art]
        change D.art s (D.art t y) = c s * c t * y
        rw [← hc t, map_mul, hμ _ (hp t), ← hc s]
        ring }
  refine ⟨χ, fun t => (hc t).symm, ?_⟩
  intro t
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact hp t

variable [FiniteDimensional E L] [IsGalois E L]

theorem mem_iff_fixed (y : L) :
    y ∈ D.P ↔ ∀ t, D.N t = 1 → D.art t y = y := by
  constructor
  · intro hy t ht
    exact (IntermediateField.mem_fixingSubgroup_iff D.P _).mp ((D.kernel t).mp ht) y hy
  · intro h
    rw [← IsGalois.fixedField_fixingSubgroup D.P, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨t, rfl⟩ := D.art_onto σ
    exact h t ((D.kernel t).mpr hσ)

theorem action_fixed {y : L} {χ : A →* Lˣ} (hy : y ≠ 0)
    (hχ : ∀ t, D.art t y = (χ t : L) * y) (t : A) :
    D.art t y = y ↔ χ t = 1 := by
  rw [hχ]
  constructor
  · intro h
    apply Units.ext
    change (χ t : L) = 1
    exact mul_right_cancel₀ hy (h.trans (one_mul y).symm)
  · intro h
    rw [h, Units.val_one, one_mul]

/-- First equivalence of (189). -/
theorem norm_test {y : L} {χ : A →* Lˣ} (hy : y ≠ 0)
    (hχ : ∀ t, D.art t y = (χ t : L) * y) :
    y ∈ D.P ↔ ∀ t, D.N t = 1 → χ t = 1 := by
  rw [D.mem_iff_fixed]
  simp only [D.action_fixed hy hχ]

/-- Full character form of (189). -/
theorem norm_factor {y : L} {χ : A →* Lˣ} (hy : y ≠ 0)
    (hχ : ∀ t, D.art t y = (χ t : L) * y) :
    y ∈ D.P ↔ ∃! ψ : J →* Lˣ, ψ.comp D.N = χ :=
  (D.norm_test hy hχ).trans (norm_factor_iff D.N D.onto χ)

/-- A rejected root has zero sum over the norm kernel. The action may
have repetitions, as happens when the ambient conductor is enlarged. -/
theorem rejected_sum [Fintype D.N.ker] {y : L} {χ : A →* Lˣ} (hy : y ≠ 0)
    (hχ : ∀ t, D.art t y = (χ t : L) * y) (hout : y ∉ D.P) :
    (∑ t : D.N.ker, D.art t.val y) = 0 := by
  have hh := mt (D.norm_test hy hχ).mpr hout
  push Not at hh
  obtain ⟨t, ht, hne⟩ := hh
  let u : D.N.ker := ⟨t, ht⟩
  let f (v : D.N.ker) := D.art v.val y
  have he : (∑ v, f v) = (χ t : L) * ∑ v, f v := by
    calc
      _ = ∑ v, f (u * v) := (Equiv.sum_comp (Equiv.mulLeft u) f).symm
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro v _
        change D.art (t * v.val) y = (χ t : L) * D.art v.val y
        rw [hχ, hχ, map_mul, Units.val_mul, mul_assoc]
  have hz : ((χ t : L) - 1) * (∑ v, f v) = 0 := by
    rw [sub_mul, one_mul, ← he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (fun e => hne (Units.ext e)))

/-- Coverage for a common Kummer splitting field. The unpruned root
list spans L over E (r4 radical_span). Distinct classes are supplied
as distinct characters. Restricting the resulting correspondences
to those factoring through N gives exactly one index per character of J. -/
theorem accepted_coverage {I : Type*} (z : I → L) (χ : I → A →* Lˣ)
    (hspan : Submodule.span E (Set.range z) = ⊤)
    (hact : ∀ i t, D.art t (z i) = (χ i t : L) * z i)
    (hsep : Function.Injective χ) (ψ : J →* Lˣ) :
    ∃! i, χ i = ψ.comp D.N := by
  have hn : ∀ t, D.art t = 1 → D.N t = 1 := by
    intro t ht
    apply (D.kernel t).mpr
    rw [ht]
    exact Subgroup.one_mem _
  obtain ⟨ρ, hρ, _⟩ := (norm_factor_iff D.art D.art_onto D.N).mp hn
  let c (g : L ≃ₐ[E] L) : L := (ψ (ρ g) : L)⁻¹
  let f (x : L) := ∑ g : L ≃ₐ[E] L, c g * g x
  have hex : ∃ i, f (z i) ≠ 0 := by
    by_contra! h
    have hz (x : L) : f x = 0 := by
      have hx : x ∈ Submodule.span E (Set.range z) := by rw [hspan]; trivial
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
      | zero => simp [f]
      | add a b _ _ ha hb =>
          unfold f at ha hb ⊢
          simp only [map_add, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
      | smul a b _ hb =>
          have he : f (a • b) = algebraMap E L a * f b := by
            unfold f
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro g _
            rw [Algebra.smul_def, map_mul, g.commutes, mul_left_comm]
          rw [he, hb, mul_zero]
    let e : (L ≃ₐ[E] L) → L →* L := fun g =>
      { toFun := g
        map_one' := map_one g
        map_mul' := map_mul g }
    have hi : Function.Injective e := by
      intro g k he
      exact AlgEquiv.ext fun a => DFunLike.congr_fun he a
    have hs : (∑ g, c g • (⇑(e g) : L → L)) = 0 := by
      funext a
      rw [Finset.sum_apply]
      exact hz a
    have h0 := Fintype.linearIndependent_iff.mp
      ((linearIndependent_monoidHom L L).comp e hi) c hs 1
    exact (inv_ne_zero (ψ (ρ 1)).ne_zero) h0
  obtain ⟨i, hi⟩ := hex
  have he : χ i = ψ.comp D.N := by
    apply MonoidHom.ext
    intro t
    have hh : f (z i) = ((ψ (D.N t) : L)⁻¹ * (χ i t : L)) * f (z i) := by
      unfold f
      calc
        _ = ∑ g : L ≃ₐ[E] L, c (D.art t * g) * (D.art t * g) (z i) :=
          (Equiv.sum_comp (Equiv.mulLeft (D.art t)) (fun g => c g * g (z i))).symm
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro g _
          obtain ⟨u, rfl⟩ := D.art_onto g
          have hr : ρ (D.art t) = D.N t := DFunLike.congr_fun hρ t
          unfold c
          rw [map_mul ρ, hr, map_mul ψ, Units.val_mul, mul_inv_rev,
            ← map_mul D.art, hact, hact, map_mul, Units.val_mul]
          ring
    have hh' := mul_right_cancel₀ hi (hh.symm.trans (one_mul _).symm)
    apply Units.ext
    change (χ i t : L) = (ψ (D.N t) : L)
    apply mul_left_cancel₀ (inv_ne_zero (ψ (D.N t)).ne_zero)
    rw [hh', inv_mul_cancel₀ (ψ (D.N t)).ne_zero]
  exact ⟨i, he, fun j hj => hsep (hj.trans he.symm)⟩

end NormData
end HilbertXII.Reductions
end
