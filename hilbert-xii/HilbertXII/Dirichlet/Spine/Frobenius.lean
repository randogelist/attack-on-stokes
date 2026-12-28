import Mathlib

/-! BX103. Recover the conjugacy mean from the cyclotomic residue test.
The coset enumeration and the local behavior at the selected prime are
inputs. The radical extension need not be abelian over the base field. -/

noncomputable section
namespace HilbertXII.Dirichlet

open scoped Classical

/-- W indexes primes over the base prime, J the equally many cosets
per prime. The two additive subgroups model the maximal ideals inside
the respective local fields. The residue hypotheses are needed only
on the displayed elements. Q = n*k + r. -/
structure FrobeniusData (K L W J : Type*) [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) (σ : L ≃ₐ[K] L) (y : L) (n r : ℕ) where
  a : L
  deltaA : L
  Q : ℕ
  k : ℕ
  divmod : Q = n * k + r
  seed : a ∈ E
  shifted : deltaA ∈ E
  radical : y ^ n = a
  nonzero : y ≠ 0
  contains : ∀ ξ : L, ξ ^ n = 1 → ξ ∈ E
  cyclo : ∀ ξ : L, ξ ^ n = 1 → σ ξ = ξ ^ r
  rep : W → J → (L ≃ₐ[K] L)
  cosets : (W × J × E.fixingSubgroup) ≃ (L ≃ₐ[K] L)
  cosets_apply : ∀ w j τ, cosets (w, j, τ) = (τ : L ≃ₐ[K] L) * rep w j
  same_delta : ∀ w j, (rep w j * σ * (rep w j)⁻¹) a = deltaA
  place : W → AddSubgroup L
  above : W → J → AddSubgroup L
  frob : ∀ w j, (rep w j * σ * (rep w j)⁻¹) y - y ^ Q ∈ above w j
  cancel_restrict : ∀ w j z, z ∈ E → z * y ^ r ∈ above w j → z ∈ place w
  separate : ∀ w c d, c ∈ E → d ∈ E → c ^ n = deltaA / a ^ r →
    d ^ n = deltaA / a ^ r → c - d ∈ place w → c = d

namespace FrobeniusData

variable {K L W J : Type*} [Field K] [Field L] [Algebra K L]
  {E : IntermediateField K L} {σ : L ≃ₐ[K] L} {y : L} {n r : ℕ}
  (D : FrobeniusData K L W J E σ y n r)

/-- The test (168) involves no radical outside E. -/
def Candidate (w : W) (c : L) : Prop :=
  c ∈ E ∧ c ^ n = D.deltaA / D.a ^ r ∧ c - D.a ^ D.k ∈ D.place w

/-- Select the unique matching E-root, returning zero on failure. -/
def selected (w : W) : L :=
  if h : ∃ c, D.Candidate w c then h.choose else 0

def coefficient [Fintype W] : L :=
  (Fintype.card W : L)⁻¹ * ∑ w : W, D.selected w

private def representativeFrob (w : W) (j : J) : L ≃ₐ[K] L :=
  D.rep w j * σ * (D.rep w j)⁻¹

private def ratio (w : W) (j : J) : L :=
  D.representativeFrob w j y / y ^ r

private theorem fixed {x : L} (hx : x ∈ E) (τ : E.fixingSubgroup) :
    (τ : L ≃ₐ[K] L) x = x :=
  (IntermediateField.mem_fixingSubgroup_iff E _).mp τ.property _ hx

private theorem ratio_power (w : W) (j : J) :
    (D.ratio w j) ^ n = D.deltaA / D.a ^ r := by
  have he : D.representativeFrob w j D.a = D.deltaA := D.same_delta w j
  rw [ratio, div_pow, ← map_pow, D.radical, he, ← pow_mul, Nat.mul_comm r n,
    pow_mul, D.radical]

private theorem ratio_times (w : W) (j : J) :
    D.ratio w j * y ^ r = D.representativeFrob w j y :=
  div_mul_cancel₀ _ (pow_ne_zero _ D.nonzero)

private theorem ratio_ne (w : W) (j : J) : D.ratio w j ≠ 0 :=
  by
    unfold ratio
    refine div_ne_zero ?_ (pow_ne_zero _ D.nonzero)
    intro h
    exact D.nonzero ((D.representativeFrob w j).injective
      (h.trans (map_zero (D.representativeFrob w j)).symm))

theorem selected_unique {w : W} {c : L} (hc : D.Candidate w c) :
    D.selected w = c := by
  have h : ∃ z, D.Candidate w z := ⟨c, hc⟩
  rw [selected, dif_pos h]
  have hz : D.Candidate w h.choose := h.choose_spec
  apply D.separate w _ _ hz.1 hc.1 hz.2.1 hc.2.1
  simpa only [sub_sub_sub_cancel_right] using (D.place w).sub_mem hz.2.2 hc.2.2

private theorem selected_eq (w : W) (j : J) (hb : D.ratio w j ∈ E) :
    D.selected w = D.ratio w j := by
  apply D.selected_unique
  refine ⟨hb, D.ratio_power w j, ?_⟩
  refine D.cancel_restrict w j (D.ratio w j - D.a ^ D.k)
    (E.sub_mem hb (_root_.pow_mem D.seed D.k)) ?_
  have he : y ^ D.Q = D.a ^ D.k * y ^ r := by
    rw [D.divmod, pow_add, pow_mul, D.radical]
  rw [sub_mul, D.ratio_times, ← he]
  exact D.frob w j

private theorem selected_zero (w : W) (j : J) (hb : D.ratio w j ∉ E) :
    D.selected w = 0 := by
  have hn : ¬∃ c, D.Candidate w c := by
    rintro ⟨c, hc⟩
    have hn0 : n ≠ 0 := by
      intro h
      subst n
      exact hb (D.contains _ (pow_zero _))
    have hc0 : c ≠ 0 := by
      intro hz
      have he := hc.2.1.trans (D.ratio_power w j).symm
      rw [hz, zero_pow hn0] at he
      exact pow_ne_zero _ (D.ratio_ne w j) he.symm
    have hu : D.ratio w j / c ∈ E := by
      apply D.contains
      rw [div_pow, D.ratio_power w j, ← hc.2.1, div_self (pow_ne_zero _ hc0)]
    apply hb
    have hmul := E.mul_mem hu hc.1
    rwa [div_mul_cancel₀ _ hc0] at hmul
  rw [selected, dif_neg hn]

/-- Conjugating a cyclotomic Frobenius preserves its exponent. -/
private theorem representativeFrob_cyclo (w : W) (j : J) (ξ : L) (hξ : ξ ^ n = 1) :
    D.representativeFrob w j ξ = ξ ^ r := by
  have h : ((D.rep w j).symm ξ) ^ n = 1 := by rw [← map_pow, hξ, map_one]
  change D.rep w j (σ ((D.rep w j).symm ξ)) = ξ ^ r
  rw [D.cyclo _ h, map_pow, AlgEquiv.apply_symm_apply]

/-- Moving through the fixing subgroup acts only on the ratio. -/
private theorem conjugate_action (w : W) (j : J) (τ : E.fixingSubgroup) :
    (D.cosets (w, j, τ) * σ * (D.cosets (w, j, τ))⁻¹) y =
      (τ : L ≃ₐ[K] L) (D.ratio w j) * y ^ r := by
  let t : L ≃ₐ[K] L := τ
  let ξ := t.symm y / y
  have hξ : ξ ^ n = 1 := by
    have ht : t.symm D.a = D.a := fixed D.seed (τ⁻¹)
    have ha : D.a ≠ 0 := by rw [← D.radical]; exact pow_ne_zero _ D.nonzero
    unfold ξ
    rw [div_pow, ← map_pow, D.radical, ht, div_self ha]
  have htξ : t ξ = ξ := fixed (D.contains _ hξ) τ
  have hy : t.symm y = ξ * y := (div_mul_cancel₀ _ D.nonzero).symm
  have hty : ξ * t y = y := by
    rw [← htξ, ← map_mul, ← hy, AlgEquiv.apply_symm_apply]
  have he : D.cosets (w, j, τ) * σ * (D.cosets (w, j, τ))⁻¹ =
      t * D.representativeFrob w j * t⁻¹ := by
    rw [D.cosets_apply]
    unfold representativeFrob t
    group
  rw [he]
  change t (D.representativeFrob w j (t.symm y)) = t (D.ratio w j) * y ^ r
  rw [hy, map_mul, D.representativeFrob_cyclo w j ξ hξ, ← D.ratio_times w j,
    map_mul, map_pow, htξ, map_mul, map_pow]
  calc
    _ = t (D.ratio w j) * (ξ * t y) ^ r := by rw [mul_pow]; ring
    _ = _ := by rw [hty]

variable [FiniteDimensional K L] [IsGalois K L]

/-- A radical outside E has zero fixing-subgroup sum when all the
roots of unity are in E. Only the ratio, not the extension, is used. -/
private theorem cancel_ratio (w : W) (j : J) (hb : D.ratio w j ∉ E) :
    (∑ τ : E.fixingSubgroup, (τ : L ≃ₐ[K] L) (D.ratio w j)) = 0 := by
  let b := D.ratio w j
  have hn : ∃ t : E.fixingSubgroup, (t : L ≃ₐ[K] L) b ≠ b := by
    by_contra! h
    apply hb
    have hm : b ∈ IntermediateField.fixedField E.fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      exact fun t ht => h ⟨t, ht⟩
    rwa [IsGalois.fixedField_fixingSubgroup] at hm
  obtain ⟨t, ht⟩ := hn
  let ξ := (t : L ≃ₐ[K] L) b / b
  have hb0 : b ≠ 0 := D.ratio_ne w j
  have hbt : (t : L ≃ₐ[K] L) b = ξ * b := (div_mul_cancel₀ _ hb0).symm
  have hne : ξ ≠ 1 := fun h => ht (by rw [hbt, h, one_mul])
  have hξ : ξ ∈ E := by
    apply D.contains
    have hp : b ^ n ∈ E := by
      unfold b
      rw [D.ratio_power]
      exact E.div_mem D.shifted (_root_.pow_mem D.seed r)
    unfold ξ
    rw [div_pow, ← map_pow, fixed hp t, div_self (pow_ne_zero _ hb0)]
  let f : E.fixingSubgroup → L := fun τ => (τ : L ≃ₐ[K] L) b
  have hs : (∑ τ, f τ) = ξ * ∑ τ, f τ := by
    calc
      _ = ∑ τ, f (τ * t) := (Equiv.sum_comp (Equiv.mulRight t) f).symm
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro τ _
        change (τ : L ≃ₐ[K] L) ((t : L ≃ₐ[K] L) b) = ξ * (τ : L ≃ₐ[K] L) b
        rw [hbt, map_mul, fixed hξ τ]
  have hz : (ξ - 1) * (∑ τ, f τ) = 0 := by
    rw [sub_mul, one_mul, ← hs, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

private theorem block_sum (w : W) (j : J) :
    (∑ τ : E.fixingSubgroup, (D.cosets (w, j, τ) * σ * (D.cosets (w, j, τ))⁻¹) y) =
      (Fintype.card E.fixingSubgroup : L) * (D.selected w * y ^ r) := by
  simp_rw [D.conjugate_action]
  by_cases hb : D.ratio w j ∈ E
  · rw [D.selected_eq w j hb]
    simp_rw [fixed hb]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [← Finset.sum_mul, D.cancel_ratio w j hb, D.selected_zero w j hb,
      zero_mul, mul_zero]

/-- Equation (173). An average over all E-primes agrees with the full
conjugacy average, including the case when the root equation has no
solution in E. -/
theorem conjugacy_mean [Fintype W] [Fintype J] [Nonempty W] [Nonempty J] [CharZero L] :
    D.coefficient * y ^ r =
      (Fintype.card (L ≃ₐ[K] L) : L)⁻¹ * ∑ τ : L ≃ₐ[K] L, (τ * σ * τ⁻¹) y := by
  have hc : Fintype.card (L ≃ₐ[K] L) =
      Fintype.card W * (Fintype.card J * Fintype.card E.fixingSubgroup) := by
    rw [← Fintype.card_congr D.cosets, Fintype.card_prod, Fintype.card_prod]
  have hw : (Fintype.card W : L) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hj : (Fintype.card J : L) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have ht : (Fintype.card E.fixingSubgroup : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← D.cosets.sum_comp (fun τ => (τ * σ * τ⁻¹) y)]
  simp only [Fintype.sum_prod_type, D.block_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [coefficient, hc, Nat.cast_mul, Nat.cast_mul]
  field_simp <;> ring

end FrobeniusData
end HilbertXII.Dirichlet
end
