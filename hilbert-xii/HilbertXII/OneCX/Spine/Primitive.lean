import Mathlib

/-! BX85. Search for a primitive unit using the classes recovered in BX84. -/

noncomputable section
namespace HilbertXII.RayIdentification

open Polynomial

variable {M : Type*} [Field M] {ν : ℕ}

/-- The product in (138), indexed from zero. -/
def unitCandidate (y : Fin ν → Mˣ) (t : ℕ) : M :=
  ((∏ i : Fin ν, (y i) ^ (t ^ i.val) : Mˣ) : M)

/-- For each nontrivial automorphism a rational coordinate vanishes on all
its fixed units but detects at least one of the input units. In the paper
this coordinate is a rational functional applied to the difference of
the translated and original unit classes. -/
def SeparatesUnits (K : Type*) [Field K] [Algebra K M] (y : Fin ν → Mˣ) : Prop :=
  ∀ σ : M ≃ₐ[K] M, σ ≠ 1 → ∃ w : Additive Mˣ →+ ℚ,
    (∀ u : Mˣ, σ (u : M) = (u : M) → w (Additive.ofMul u) = 0) ∧
    ∃ i : Fin ν, w (Additive.ofMul (y i)) ≠ 0

private def unitPolynomial (y : Fin ν → Mˣ) (w : Additive Mˣ →+ ℚ) : ℚ[X] :=
  ∑ i : Fin ν, C (w (Additive.ofMul (y i))) * X ^ i.val

private theorem unitPolynomial_coeff (y : Fin ν → Mˣ) (w : Additive Mˣ →+ ℚ)
    (j : Fin ν) :
    (unitPolynomial y w).coeff j.val = w (Additive.ofMul (y j)) := by
  rw [unitPolynomial, finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro i _ hij
    rw [coeff_C_mul_X_pow, if_neg (fun h : j.val = i.val => hij (Fin.ext h.symm))]

private theorem unitPolynomial_degree (y : Fin ν → Mˣ) (w : Additive Mˣ →+ ℚ) :
    (unitPolynomial y w).natDegree ≤ ν - 1 := by
  unfold unitPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le (w (Additive.ofMul (y i))) i.val).trans (by omega)

private theorem unitPolynomial_eval (y : Fin ν → Mˣ) (w : Additive Mˣ →+ ℚ) (t : ℕ) :
    (unitPolynomial y w).eval (t : ℚ) =
      w (Additive.ofMul (∏ i : Fin ν, (y i) ^ (t ^ i.val))) := by
  simp only [unitPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    ofMul_prod, ofMul_pow, map_sum, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- At most the sum of the degree bounds many positive inputs are excluded.
The index type need not be nonempty. -/
private theorem avoid_unit_polynomials {ι : Type*} (s : Finset ι) (D : ℕ)
    (f : ι → ℚ[X]) (hf : ∀ i ∈ s, f i ≠ 0) (hd : ∀ i ∈ s, (f i).natDegree ≤ D) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 1 + s.card * D ∧ ∀ i ∈ s, (f i).eval (t : ℚ) ≠ 0 := by
  classical
  let P := ∏ i ∈ s, f i
  have hn : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hb : P.natDegree ≤ s.card * D := calc
    P.natDegree ≤ ∑ i ∈ s, (f i).natDegree := natDegree_prod_le s f
    _ ≤ ∑ _i ∈ s, D := Finset.sum_le_sum hd
    _ = s.card * D := by simp [smul_eq_mul]
  let x : Fin (1 + s.card * D) → ℚ := fun i => ((i.val + 1 : ℕ) : ℚ)
  have hx : Function.Injective x := by
    intro i j h
    change ((i.val + 1 : ℕ) : ℚ) = ((j.val + 1 : ℕ) : ℚ) at h
    have hij : i.val + 1 = j.val + 1 := by exact_mod_cast h
    exact Fin.ext (Nat.add_right_cancel hij)
  have ha : ∃ i, P.eval (x i) ≠ 0 := by
    by_contra! h
    apply hn
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx h
    rw [Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := ha
  change (∏ j ∈ s, f j).eval ((i.val + 1 : ℕ) : ℚ) ≠ 0 at hi
  rw [eval_prod] at hi
  exact ⟨i.val + 1, by omega, by omega, Finset.prod_ne_zero_iff.mp hi⟩

variable {K : Type*} [Field K] [Algebra K M]

/-- The natural action on nonzero field elements. -/
def unitTransport (σ : M ≃ₐ[K] M) : Mˣ →* Mˣ :=
  Units.map (MonoidHomClass.toMonoidHom σ)

/-- A nontrivial action on the recovered rational classes gives the
separating functionals. No logarithmic injectivity is used here. -/
theorem separatesUnits_of_moved_classes {V : Type*} [AddCommGroup V] [Module ℚ V]
    (y : Fin ν → Mˣ) (cl : Additive Mˣ →+ V)
    (hm : ∀ σ : M ≃ₐ[K] M, σ ≠ 1 → ∃ i : Fin ν,
      cl (Additive.ofMul (unitTransport σ (y i))) ≠ cl (Additive.ofMul (y i))) :
    SeparatesUnits K y := by
  intro σ hs
  obtain ⟨i, hi⟩ := hm σ hs
  let d : Additive Mˣ →+ V := cl.comp (MonoidHom.toAdditive (unitTransport σ)) - cl
  have hd : d (Additive.ofMul (y i)) ≠ 0 := sub_ne_zero.mpr hi
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℚ hd
  refine ⟨l.toAddMonoidHom.comp d, ?_, i, hl⟩
  intro u hu
  have heu : unitTransport σ u = u := by
    apply Units.ext
    exact hu
  change l (cl (Additive.ofMul (unitTransport σ u)) - cl (Additive.ofMul u)) = 0
  rw [heu, sub_self, map_zero]

private theorem unit_obstruction (y : Fin ν → Mˣ) (hy : SeparatesUnits K y)
    (σ : M ≃ₐ[K] M) :
    ∃ p : ℚ[X], p ≠ 0 ∧ p.natDegree ≤ ν - 1 ∧
      ∀ t : ℕ, σ ≠ 1 → σ (unitCandidate y t) = unitCandidate y t → p.eval (t : ℚ) = 0 := by
  classical
  by_cases hs : σ = 1
  · exact ⟨1, one_ne_zero, by simp, fun _ h => (h hs).elim⟩
  obtain ⟨w, hw, i, hi⟩ := hy σ hs
  refine ⟨unitPolynomial y w, ?_, unitPolynomial_degree y w, ?_⟩
  · intro hz
    apply hi
    rw [← unitPolynomial_coeff y w i, hz, coeff_zero]
  · intro t _ ht
    rw [unitPolynomial_eval]
    exact hw _ ht

/-- BX85. A search through the interval in (138) contains a candidate
with distinct conjugates. No degree or primitivity hypothesis on a
candidate is required. -/
theorem primitive_unit_search [FiniteDimensional K M] [IsGalois K M]
    (y : Fin ν → Mˣ) (hy : SeparatesUnits K y) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 1 + (Fintype.card (M ≃ₐ[K] M) - 1) * (ν - 1) ∧
      Function.Injective (fun σ : M ≃ₐ[K] M => σ (unitCandidate y t)) := by
  classical
  choose p hp hd hz using unit_obstruction y hy
  let s := (Finset.univ : Finset (M ≃ₐ[K] M)).erase 1
  obtain ⟨t, hpos, hb, ht⟩ := avoid_unit_polynomials s (ν - 1) p
    (fun σ _ => hp σ) (fun σ _ => hd σ)
  have hc : s.card = Fintype.card (M ≃ₐ[K] M) - 1 := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hc] at hb
  refine ⟨t, hpos, hb, ?_⟩
  intro σ τ he
  by_contra hne
  have hστ : τ⁻¹ * σ ≠ 1 := fun h => hne (inv_mul_eq_one.mp h).symm
  have hmem : τ⁻¹ * σ ∈ s := Finset.mem_erase.mpr ⟨hστ, Finset.mem_univ _⟩
  apply ht _ hmem
  apply hz _ t hστ
  change τ.symm (σ (unitCandidate y t)) = unitCandidate y t
  change σ (unitCandidate y t) = τ (unitCandidate y t) at he
  rw [he, AlgEquiv.symm_apply_apply]

end HilbertXII.RayIdentification
end
