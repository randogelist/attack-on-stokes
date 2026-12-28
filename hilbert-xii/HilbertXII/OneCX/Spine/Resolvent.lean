import Mathlib

/-! BX86. Subtract the first column from all other columns in the
matrix of cleared reciprocals. Each loses one degree. This gives
the bound of the Fourier proof for any finite Galois extension. -/

noncomputable section
namespace HilbertXII.RayIdentification

open Polynomial

section Cofactors
variable {G L : Type*} [Group G] [Fintype G] [DecidableEq G] [Field L]

private def omittedFactor (x : G → L) (i : G) : L[X] :=
  ∏ k ∈ Finset.univ.erase i, (X - C (x k))

private theorem omitted_degree (x : G → L) (i : G) :
    (omittedFactor x i).natDegree = Fintype.card G - 1 := by
  unfold omittedFactor
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (x j))]
  simp [natDegree_X_sub_C, Finset.card_erase_of_mem]

private theorem diff_degree (x : G → L) (i j : G) :
    (omittedFactor x i - omittedFactor x j).natDegree ≤ Fintype.card G - 2 := by
  have hm (k : G) : (omittedFactor x k).Monic :=
    monic_prod_X_sub_C x (Finset.univ.erase k)
  have he (k : G) : (omittedFactor x k).degree = ↑(Fintype.card G - 1 : ℕ) := by
    rw [degree_eq_natDegree (hm k).ne_zero, omitted_degree]
  by_cases hz : omittedFactor x i - omittedFactor x j = 0
  · rw [hz, natDegree_zero]
    exact Nat.zero_le _
  have h := degree_sub_lt_left ((he i).trans (he j).symm) (hm i).ne_zero
    ((hm i).leadingCoeff.trans (hm j).leadingCoeff.symm)
  rw [he i, ← natDegree_lt_iff_degree_lt hz] at h
  omega

private def shiftMatrix (x : G → L) : Matrix G G L[X] :=
  Matrix.of fun i j =>
    if j = 1 then omittedFactor x i
    else omittedFactor x (j⁻¹ * i) - omittedFactor x i

private theorem shift_degree (x : G → L) :
    (shiftMatrix x).det.natDegree ≤ (Fintype.card G - 1) ^ 2 := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le Finset.univ (fun j => shiftMatrix x (σ j) j)).trans ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : G))]
  have he : (∑ j ∈ Finset.univ.erase (1 : G),
      (shiftMatrix x (σ j) j).natDegree) ≤
      (Fintype.card G - 1) * (Fintype.card G - 2) := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase (1 : G), (Fintype.card G - 2) := by
        apply Finset.sum_le_sum
        intro j hj
        have hne := (Finset.mem_erase.mp hj).1
        simp only [shiftMatrix, Matrix.of_apply, if_neg hne]
        exact diff_degree x _ _
      _ = _ := by simp [Finset.card_erase_of_mem, smul_eq_mul]
  have h1 : (shiftMatrix x (σ 1) 1).natDegree = Fintype.card G - 1 := by
    simp [shiftMatrix, omitted_degree]
  rw [h1]
  refine (add_le_add he le_rfl).trans ?_
  cases Fintype.card G with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      exact le_of_eq (by ring)

private theorem omitted_at_one (x : G → L) (h : Function.Injective x) :
    eval (x 1) (omittedFactor x 1) ≠ 0 := by
  rw [omittedFactor, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hj).1 (h e).symm)

private theorem omitted_away (x : G → L) {i : G} (hi : i ≠ 1) :
    eval (x 1) (omittedFactor x i) = 0 := by
  rw [omittedFactor, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩)
  simp

/-- At the first conjugate, every row except the first is diagonal. -/
private theorem shift_nonzero (x : G → L) (hx : Function.Injective x) :
    (shiftMatrix x).det ≠ 0 := by
  let B := (evalRingHom (x 1)).mapMatrix (shiftMatrix x)
  let c := eval (x 1) (omittedFactor x 1)
  have hc : c ≠ 0 := omitted_at_one x hx
  have entry (i j : G) : B i j =
      if j = 1 then eval (x 1) (omittedFactor x i)
      else eval (x 1) (omittedFactor x (j⁻¹ * i)) -
           eval (x 1) (omittedFactor x i) := by
    change eval (x 1) (shiftMatrix x i j) = _
    by_cases hj : j = 1 <;> simp [shiftMatrix, hj]
  have diag (i : G) : B i i = c := by
    rw [entry]
    by_cases hi : i = 1
    · subst i
      rw [if_pos rfl]
    · rw [if_neg hi, inv_mul_cancel, omitted_away x hi, sub_zero]
  have off (i : G) (hi : i ≠ 1) (j : G) (hj : j ≠ i) : B i j = 0 := by
    rw [entry, omitted_away x hi]
    have hji : j⁻¹ * i ≠ 1 := fun e => hj (inv_mul_eq_one.mp e)
    rw [omitted_away x hji, sub_zero, ite_self]
  have inj : Function.Injective B.mulVec := by
    intro v w he
    have step (i : G) (h : ∀ j, j ≠ i → B i j = 0 ∨ v j = w j) : v i = w i := by
      have hh := congrFun he i
      rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
        ← sub_eq_zero, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hh
      · rw [diag, ← mul_sub] at hh
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc)
      · intro j _ hj
        rcases h j hj with h0 | heq
        · rw [h0, zero_mul, zero_mul, sub_self]
        · rw [heq, sub_self]
    have away (i : G) (hi : i ≠ 1) : v i = w i :=
      step i (fun j hj => Or.inl (off i hi j hj))
    funext i
    by_cases hi : i = 1
    · subst i
      exact step 1 (fun j hj => Or.inr (away j hj))
    · exact away i hi
  have hn : B.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero
  intro hz
  apply hn
  change ((evalRingHom (x 1)).mapMatrix (shiftMatrix x)).det = 0
  rw [← RingHom.map_det, hz, map_zero]

private theorem good_shift [CharZero L] (x : G → L) (hx : Function.Injective x) :
    ∃ b : ℕ, b ≤ (Fintype.card G - 1) ^ 2 ∧
      ((evalRingHom (b : L)).mapMatrix (shiftMatrix x)).det ≠ 0 := by
  let m := (Fintype.card G - 1) ^ 2
  by_contra hn
  apply shift_nonzero x hx
  let f : Fin (m + 1) → L := fun i => (i.val : L)
  have hf : Function.Injective f := by
    intro i j he
    have hij : i.val = j.val := by
      change (i.val : L) = (j.val : L) at he
      exact_mod_cast he
    exact Fin.ext hij
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf
  · intro i
    change evalRingHom (i.val : L) (shiftMatrix x).det = 0
    rw [RingHom.map_det]
    by_contra h
    exact hn ⟨i.val, Nat.le_of_lt_succ i.isLt, h⟩
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (shift_degree x)

end Cofactors

variable {K M : Type*} [Field K] [Field M] [Algebra K M]
  [FiniteDimensional K M] [IsGalois K M]

private theorem matrix_reciprocal_independent [DecidableEq (M ≃ₐ[K] M)]
    (Y : M) (b : ℕ) (hb : ∀ i : M ≃ₐ[K] M, (b : M) - i Y ≠ 0)
    (hn : ((evalRingHom (b : M)).mapMatrix
      (shiftMatrix (fun i : M ≃ₐ[K] M => i Y))).det ≠ 0) :
    LinearIndependent K (fun i : M ≃ₐ[K] M => i (((b : M) - Y)⁻¹)) := by
  let x : (M ≃ₐ[K] M) → M := fun i => i Y
  let B := (evalRingHom (b : M)).mapMatrix (shiftMatrix x)
  let d := ∏ k : M ≃ₐ[K] M, ((b : M) - x k)
  have he (k : M ≃ₐ[K] M) :
      eval (b : M) (omittedFactor x k) = d * k (((b : M) - Y)⁻¹) := by
    have hd : d = (∏ j ∈ Finset.univ.erase k, ((b : M) - x j)) * ((b : M) - x k) :=
      (Finset.prod_erase_mul _ (fun j => (b : M) - x j) (Finset.mem_univ _)).symm
    rw [omittedFactor, eval_prod, hd, map_inv₀, map_sub, map_natCast, mul_assoc]
    simp only [x, eval_sub, eval_X, eval_C, mul_inv_cancel₀ (hb k), mul_one]
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  let r : (M ≃ₐ[K] M) → M := fun j => algebraMap K M (f j)
  have hsum (j : M ≃ₐ[K] M) :
      (∑ k : M ≃ₐ[K] M, r k * eval (b : M) (omittedFactor x (j⁻¹ * k))) = 0 := by
    calc
      _ = d * j.symm (∑ k : M ≃ₐ[K] M, f k • k (((b : M) - Y)⁻¹)) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [he, Algebra.smul_def, map_mul, j.symm.commutes]
        exact mul_left_comm _ _ _
      _ = 0 := by rw [hf, map_zero, mul_zero]
  have hbase : (∑ k : M ≃ₐ[K] M, r k * eval (b : M) (omittedFactor x k)) = 0 := by
    simpa only [inv_one, one_mul] using hsum 1
  have hrows : (∑ k : M ≃ₐ[K] M, r k • B k) = 0 := by
    funext j
    rw [Finset.sum_apply]
    change (∑ k : M ≃ₐ[K] M, r k * eval (b : M) (shiftMatrix x k j)) = 0
    by_cases hj : j = 1
    · simpa only [shiftMatrix, Matrix.of_apply, if_pos hj] using hbase
    · simp only [shiftMatrix, Matrix.of_apply, if_neg hj, eval_sub, mul_sub,
        Finset.sum_sub_distrib, hsum j, hbase, sub_self]
  have hi : LinearIndependent M (fun k => B k) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := B) hn
  have hz : r i = 0 := Fintype.linearIndependent_iff.mp hi r hrows i
  exact (algebraMap K M).injective (hz.trans (map_zero _).symm)

/-- Equation (139) with the normalization in K. -/
def normalReciprocal (K : Type*) [Field K] [Algebra K M] (Y : M) (b : ℕ) : M :=
  (Algebra.trace K M (((b : M) - Y)⁻¹))⁻¹ • (((b : M) - Y)⁻¹)

/-- A nonzero trace follows from independence of the conjugates. -/
theorem orbit_trace_ne_zero (z : M)
    (hi : LinearIndependent K (fun σ : M ≃ₐ[K] M => σ z)) :
    Algebra.trace K M z ≠ 0 := by
  intro h
  have hs : (∑ σ : M ≃ₐ[K] M, (1 : K) • σ z) = 0 := by
    simp only [one_smul]
    rw [← trace_eq_sum_automorphisms, h, map_zero]
  exact (one_ne_zero : (1 : K) ≠ 0) (Fintype.linearIndependent_iff.mp hi (fun _ => 1) hs 1)

/-- BX86. The exact (d−1)² bound on the shift. The input is a primitive
element in the form of injectivity of its orbit. -/
theorem bounded_normal_reciprocal [CharZero M]
    (hd : 1 < Fintype.card (M ≃ₐ[K] M)) (Y : M)
    (hy : Function.Injective (fun σ : M ≃ₐ[K] M => σ Y)) :
    ∃ b : ℕ, b ≤ (Fintype.card (M ≃ₐ[K] M) - 1) ^ 2 ∧
      (b : M) - Y ≠ 0 ∧ Algebra.trace K M (((b : M) - Y)⁻¹) ≠ 0 ∧
      Algebra.trace K M (normalReciprocal K Y b) = 1 ∧
      LinearIndependent K (fun σ : M ≃ₐ[K] M => σ (normalReciprocal K Y b)) := by
  classical
  obtain ⟨b, hb, hn⟩ := good_shift (fun σ : M ≃ₐ[K] M => σ Y) hy
  have h0 : (b : M) - Y ≠ 0 := by
    intro hz
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hd
    apply hij
    apply hy
    change i Y = j Y
    rw [← sub_eq_zero.mp hz, map_natCast, map_natCast]
  have hne (i : M ≃ₐ[K] M) : (b : M) - i Y ≠ 0 := by
    intro he
    apply h0
    apply i.injective
    rw [map_sub, map_natCast, he, map_zero]
  have hi := matrix_reciprocal_independent Y b hne hn
  have ht := orbit_trace_ne_zero (K := K) (((b : M) - Y)⁻¹) hi
  refine ⟨b, hb, h0, ht, ?_, ?_⟩
  · rw [normalReciprocal, map_smul, smul_eq_mul, inv_mul_cancel₀ ht]
  · let c := (Algebra.trace K M (((b : M) - Y)⁻¹))⁻¹
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    have hnorm (σ : M ≃ₐ[K] M) :
        σ (normalReciprocal K Y b) = c • σ (((b : M) - Y)⁻¹) := by
      change σ (c • (((b : M) - Y)⁻¹)) = _
      rw [Algebra.smul_def, map_mul, σ.commutes, Algebra.smul_def]
    have hs : (∑ σ : M ≃ₐ[K] M, (f σ * c) • σ (((b : M) - Y)⁻¹)) = 0 := by
      simpa only [hnorm, mul_smul] using hf
    have hc : c ≠ 0 := inv_ne_zero ht
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hi (fun σ => f σ * c) hs i)).resolve_right hc

end HilbertXII.RayIdentification
end
