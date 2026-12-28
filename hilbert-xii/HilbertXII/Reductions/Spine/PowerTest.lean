import HilbertXII.Reductions.Spine.NormTest

/-! BX121 and BX122. Use a single ray extension over E containing the
analytic radicals. The tests use lifts in the ray group, so no choice of
a section or of a descended character is needed in the joint test. -/

noncomputable section
namespace HilbertXII.Reductions

variable {E L A J I : Type*} [Field E] [Field L] [Algebra E L]
  [Group A] [Group J]

private def fixesList (E : Type*) [Field E] [Algebra E L] (z : I → L) :
    Subgroup (L ≃ₐ[E] L) where
  carrier := {σ | ∀ i, σ (z i) = z i}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ i
    change σ (τ (z i)) = z i
    rw [hτ i, hσ i]
  inv_mem' := by
    intro σ hσ i
    change σ.symm (z i) = z i
    apply σ.injective
    rw [AlgEquiv.apply_symm_apply, hσ i]

theorem fixes_adjoin_iff (z : I → L) (σ : L ≃ₐ[E] L) :
    σ ∈ (IntermediateField.adjoin E (Set.range z)).fixingSubgroup ↔
      ∀ i, σ (z i) = z i := by
  constructor
  · intro h i
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp h _
      (IntermediateField.subset_adjoin E (Set.range z) ⟨i, rfl⟩)
  · intro h
    have hsub : IntermediateField.adjoin E (Set.range z) ≤
        IntermediateField.fixedField (fixesList E z) := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      change z i ∈ IntermediateField.fixedField (fixesList E z)
      rw [IntermediateField.mem_fixedField_iff]
      exact fun _ hτ => hτ i
    exact ((IntermediateField.le_iff_le _ _).mp hsub) (show σ ∈ fixesList E z from h)

/-- A nontrivial image element has a nontrivial prime-order power. -/
theorem prime_power_witness [Fintype J] (j : J) (hj : j ≠ 1) :
    ∃ p k : ℕ, p.Prime ∧ p ∣ Fintype.card J ∧ (j ^ k) ^ p = 1 ∧ j ^ k ≠ 1 := by
  have hn : orderOf j ≠ 1 := mt orderOf_eq_one_iff.mp hj
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  refine ⟨p, orderOf j / p, hp, hd.trans (orderOf_dvd_card (x := j)), ?_, ?_⟩
  · rw [← pow_mul, Nat.div_mul_cancel hd, pow_orderOf_eq_one]
  · intro h
    have hlo := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos j) hd) hp.pos)
      (orderOf_dvd_iff_pow_eq_one.mpr h)
    exact (Nat.not_le_of_lt (Nat.div_lt_self (orderOf_pos j) hp.one_lt)) hlo

namespace NormData
variable [FiniteDimensional E L] [IsGalois E L] (D : NormData E L A J)

/-- The joint fixed subgroup gives the field equality in both directions. -/
theorem joint_kernel (z : I → L) (χ : I → A →* Lˣ) (hz : ∀ i, z i ≠ 0)
    (hχ : ∀ i t, D.art t (z i) = (χ i t : L) * z i) :
    IntermediateField.adjoin E (Set.range z) = D.P ↔
      ∀ t, D.N t = 1 ↔ ∀ i, χ i t = 1 := by
  have hh (t : A) :
      D.art t ∈ (IntermediateField.adjoin E (Set.range z)).fixingSubgroup ↔
      ∀ i, χ i t = 1 := by
    rw [fixes_adjoin_iff]
    exact forall_congr' fun i => D.action_fixed (hz i) (hχ i) t
  constructor
  · intro he t
    rw [D.kernel, ← he, hh]
  · intro h
    have hs : (IntermediateField.adjoin E (Set.range z)).fixingSubgroup =
        D.P.fixingSubgroup := by
      ext σ
      obtain ⟨t, rfl⟩ := D.art_onto σ
      rw [hh, ← h t, D.kernel]
    have he := congrArg (fun S : Subgroup (L ≃ₐ[E] L) => IntermediateField.fixedField S) hs
    simpa only [IsGalois.fixedField_fixingSubgroup] using he

variable [Fintype J]

/-- Equation (205) in the basis-free form. The last condition is vacuous for J = 1. -/
theorem joint_test (z : I → L) (χ : I → A →* Lˣ) (hz : ∀ i, z i ≠ 0)
    (hχ : ∀ i t, D.art t (z i) = (χ i t : L) * z i) :
    IntermediateField.adjoin E (Set.range z) = D.P ↔
      (∀ i t, D.N t = 1 → χ i t = 1) ∧
      (∀ p : ℕ, p.Prime → p ∣ Fintype.card J →
        ∀ t, (D.N t) ^ p = 1 → (∀ i, χ i t = 1) → D.N t = 1) := by
  rw [D.joint_kernel z χ hz hχ]
  constructor
  · intro h
    exact ⟨fun i t ht => (h t).mp ht i, fun _ _ _ t _ => (h t).mpr⟩
  · rintro ⟨hk, ht⟩ t
    refine ⟨fun h i => hk i t h, ?_⟩
    intro h
    by_contra hn
    obtain ⟨p, k, hp, hd, he, hne⟩ := prime_power_witness (D.N t) hn
    apply hne
    rw [← map_pow]
    apply ht p hp hd
    · rwa [map_pow]
    · intro i
      rw [map_pow, h i, one_pow]

/-- One cyclic prime-power quotient. The input generator and order are
ordinary finite group data. The indicated lift has nonidentity image
killed by p. -/
theorem cyclic_test (y : L) (χ : A →* Lˣ) (hy : y ≠ 0)
    (hχ : ∀ t, D.art t y = (χ t : L) * y)
    (p b : ℕ) (hp : p.Prime) (hj : Fintype.card J = p ^ (b + 1))
    (g : J) (hg : orderOf g = Fintype.card J) (hgen : ∀ j, ∃ k : ℕ, j = g ^ k)
    (t : A) (ht : D.N t ≠ 1) (htp : (D.N t) ^ p = 1) :
    IntermediateField.adjoin E ({y} : Set L) = D.P ↔
      (∀ u, D.N u = 1 → χ u = 1) ∧ χ t ≠ 1 := by
  have hr : Set.range (fun _ : Unit => y) = ({y} : Set L) := by
    ext x
    simp [eq_comm]
  rw [← hr, D.joint_test _ (fun _ => χ) (fun _ => hy) (fun _ => hχ)]
  have hd : p ∣ Fintype.card J := by rw [hj, pow_succ]; exact dvd_mul_left _ _
  constructor
  · rintro ⟨hk, hh⟩
    exact ⟨hk (), fun e => ht (hh p hp hd t htp (fun _ => e))⟩
  · rintro ⟨hk, hh⟩
    refine ⟨fun _ => hk, ?_⟩
    intro q hq hqd u hu huχ
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (hj ▸ hqd : q ∣ p ^ (b + 1)))
    subst q
    obtain ⟨ψ, hψ, _⟩ := (norm_factor_iff D.N D.onto χ).mp hk
    let a := g ^ (p ^ b)
    have ha : a ^ p = 1 := by
      unfold a
      rw [← pow_mul, ← pow_succ, ← hj, ← hg, pow_orderOf_eq_one]
    have hrepr (x : J) (hx : x ^ p = 1) : ∃ k : ℕ, x = a ^ k := by
      obtain ⟨k, rfl⟩ := hgen x
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hg, hj, pow_succ] at hx
      have hd' : p ^ b ∣ k := Nat.dvd_of_mul_dvd_mul_right hp.pos hx
      obtain ⟨m, hm⟩ := hd'
      exact ⟨m, by rw [hm, pow_mul]⟩
    have hf (v : A) : ψ (D.N v) = χ v := DFunLike.congr_fun hψ v
    have hn : ψ a ≠ 1 := by
      obtain ⟨k, he⟩ := hrepr _ htp
      intro h
      apply hh
      rw [← hf, he, map_pow, h, one_pow]
    have ho : orderOf (ψ a) = p := by
      have hd' : orderOf (ψ a) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr
        (by rw [← map_pow, ha, map_one])
      exact ((Nat.dvd_prime hp).mp hd').resolve_left (mt orderOf_eq_one_iff.mp hn)
    obtain ⟨k, hk'⟩ := hrepr _ hu
    have hu' : ψ (D.N u) = 1 := (hf u).trans (huχ ())
    rw [hk', map_pow, ← orderOf_dvd_iff_pow_eq_one, ho] at hu'
    obtain ⟨m, hm⟩ := hu'
    rw [hk', hm, pow_mul, ha, one_pow]

end NormData

namespace NormData

variable (D : NormData E L A J)

/-- Coordinate conversion for one prime in (205). Take k = ZMod p and V
the coordinate space of J[p]. The three inputs are a lift of each
coordinate vector, identification of zero, and the zero-entry rule
from (204). The matrix acts on column vectors via M. -/
theorem rank_test {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (χ : I → A →* Lˣ) (p : ℕ)
    (coord : A → V) (M : V →ₗ[k] (I → k))
    (hlift : ∀ v, ∃ t, (D.N t) ^ p = 1 ∧ coord t = v)
    (hzero : ∀ t, (D.N t) ^ p = 1 → (coord t = 0 ↔ D.N t = 1))
    (hentry : ∀ t, (D.N t) ^ p = 1 → ∀ i, M (coord t) i = 0 ↔ χ i t = 1) :
    (∀ t, (D.N t) ^ p = 1 → (∀ i, χ i t = 1) → D.N t = 1) ↔
      Module.finrank k (LinearMap.range M) = Module.finrank k V := by
  have he : (∀ t, (D.N t) ^ p = 1 → (∀ i, χ i t = 1) → D.N t = 1) ↔
      LinearMap.ker M = ⊥ := by
    constructor
    · intro h
      apply eq_bot_iff.mpr
      intro v hv
      obtain ⟨t, ht, rfl⟩ := hlift v
      have hh := LinearMap.mem_ker.mp hv
      exact (Submodule.mem_bot k).mpr ((hzero t ht).mpr (h t ht
        (fun i => (hentry t ht i).mp (congrFun hh i))))
    · intro h t ht hh
      have hm : coord t ∈ LinearMap.ker M :=
        LinearMap.mem_ker.mpr (funext fun i => (hentry t ht i).mpr (hh i))
      rw [h] at hm
      exact (hzero t ht).mp ((Submodule.mem_bot k).mp hm)
  rw [he, ← Submodule.finrank_eq_zero]
  have h := M.finrank_range_add_finrank_ker
  omega

variable [FiniteDimensional E L] [IsGalois E L]

/-- Comparison underlying (207). The exponent is arbitrary. Equality of
the two characters after powering is equivalent to an identity of
d-th powers up to a d-th power from the base field. -/
theorem power_compare (d e : ℕ) (z w : L) (hz : z ≠ 0) (hw : w ≠ 0)
    (χ ψ : A →* Lˣ)
    (hχ : ∀ t, D.art t z = (χ t : L) * z)
    (hψ : ∀ t, D.art t w = (ψ t : L) * w)
    (hμ : ∀ ξ : L, ξ ^ d = 1 → ξ ∈ (⊥ : IntermediateField E L)) :
    (∀ t, χ t = ψ t ^ e) ↔
      ∃ q : L, q ∈ (⊥ : IntermediateField E L) ∧ q ≠ 0 ∧
        z ^ d = (w ^ d) ^ e * q ^ d := by
  let r := z / w ^ e
  have hn : r ≠ 0 := div_ne_zero hz (pow_ne_zero _ hw)
  have he : r ^ d = z ^ d / (w ^ d) ^ e := by
    unfold r
    rw [div_pow, ← pow_mul, Nat.mul_comm e d, pow_mul]
  have hfix (t : A) : D.art t r = r ↔ χ t = ψ t ^ e := by
    have hc : D.art t r = ((χ t : L) / (ψ t : L) ^ e) * r := by
      unfold r
      rw [map_div₀, hχ, map_pow, hψ, mul_pow, div_mul_div_comm]
    rw [hc]
    constructor
    · intro h
      have h' := mul_right_cancel₀ hn (h.trans (one_mul r).symm)
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      exact (div_eq_one_iff_eq (pow_ne_zero e (ψ t).ne_zero)).mp h'
    · intro h
      rw [h, Units.val_pow_eq_pow_val, div_self (pow_ne_zero _ (ψ t).ne_zero), one_mul]
  constructor
  · intro h
    refine ⟨r, ?_, hn, ?_⟩
    · rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField E L),
        IntermediateField.mem_fixedField_iff]
      intro σ _
      obtain ⟨t, rfl⟩ := D.art_onto σ
      exact (hfix t).mpr (h t)
    · rw [he, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hw))]
  · rintro ⟨q, hq, hq0, h⟩ t
    have hx : r / q ∈ (⊥ : IntermediateField E L) := by
      apply hμ
      rw [div_pow, he, h, mul_comm ((w ^ d) ^ e), mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ hw)),
        div_self (pow_ne_zero _ hq0)]
    have hr := (⊥ : IntermediateField E L).mul_mem hx hq
    rw [div_mul_cancel₀ _ hq0] at hr
    apply (hfix t).mp
    have hb : (⊥ : IntermediateField E L) ≤ IntermediateField.fixedField
        (⊤ : Subgroup (L ≃ₐ[E] L)) := bot_le
    have hh := hb hr
    rw [IntermediateField.mem_fixedField_iff] at hh
    exact hh (D.art t) (by trivial)

end NormData

/-- Last containment test in §76. Any root in F suffices. -/
theorem contains_radical_iff (d : ℕ) (hd : d ≠ 0) (y : L) (hy : y ≠ 0)
    (F : IntermediateField E L)
    (hμ : ∀ ξ : L, ξ ^ d = 1 → ξ ∈ (⊥ : IntermediateField E L)) :
    IntermediateField.adjoin E ({y} : Set L) ≤ F ↔ ∃ w ∈ F, w ^ d = y ^ d := by
  rw [IntermediateField.adjoin_simple_le_iff]
  constructor
  · exact fun h => ⟨y, h, rfl⟩
  · rintro ⟨w, hw, he⟩
    have hm : w / y ∈ F :=
      (show (⊥ : IntermediateField E L) ≤ F from bot_le)
        (hμ _ (by rw [div_pow, he, div_self (pow_ne_zero _ hy)]))
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, zero_pow hd] at he
      exact pow_ne_zero d hy he.symm
    have hh := F.div_mem hw hm
    have hdiv : w / (w / y) = y := by field_simp
    rwa [hdiv] at hh

end HilbertXII.Reductions
end
