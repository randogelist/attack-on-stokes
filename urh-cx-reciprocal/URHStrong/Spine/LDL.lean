import URHStrong.Spine.Arithmetic

/-!
Symmetric elimination over the rationals. A positive first pivot gives a
positive Schur complement by lifting a vector with its minimizing first entry.
-/

set_option autoImplicit false
noncomputable section

namespace URHStrong.LDL
open Finset

def form {n : ℕ} (A : Fin n → Fin n → ℚ) (v : Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, v i * A i j * v j

def Factors {n : ℕ} (A : Fin n → Fin n → ℚ) : Prop :=
  ∃ (L : Fin n → Fin n → ℚ) (D : Fin n → ℚ),
    (∀ k, L k k = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
    (∀ k, 0 < D k) ∧ ∀ i j, A i j = ∑ k, D k * L i k * L j k

private def prep {n : ℕ} (x : ℚ) (v : Fin n → ℚ) : Fin (n+1) → ℚ :=
  Fin.cons (α := fun _ => ℚ) x v

private theorem completion {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℚ)
    (d : ℚ) (u : Fin n → ℚ) (S : Fin n → Fin n → ℚ)
    (a : A 0 0 = d) (r : ∀ i : Fin n, A 0 i.succ = d * u i)
    (s : ∀ i : Fin n, A i.succ 0 = d * u i)
    (t : ∀ i j : Fin n, A i.succ j.succ = d * u i * u j + S i j)
    (x : ℚ) (v : Fin n → ℚ) :
    form A (prep x v) = d * (x + ∑ i, u i * v i)^2 + form S v := by
  have crossRow : (∑ j, x * (d * u j) * v j) = x * d * (∑ j, u j * v j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have crossCol : (∑ i, v i * (d * u i) * x) = x * d * (∑ i, u i * v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have tail : (∑ i : Fin n, ∑ j : Fin n, v i * A i.succ j.succ * v j) =
      d * (∑ i, u i * v i)^2 + ∑ i, ∑ j, v i * S i j * v j := by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [t]
    ring
  simp only [form, Fin.sum_univ_succ, prep, Fin.cons_zero, Fin.cons_succ,
    a, r, s, Finset.sum_add_distrib]
  rw [crossRow, crossCol, tail]
  ring

theorem factors_of_pos {n : ℕ} (A : Fin n → Fin n → ℚ)
    (sym : ∀ i j, A i j = A j i)
    (pos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < form A v) :
    Factors A := by
  induction n with
  | zero =>
    exact ⟨0, 0, fun k => Fin.elim0 k, fun i => Fin.elim0 i,
      fun k => Fin.elim0 k, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let d := A 0 0
    have hd : 0 < d := by
      have h := pos (prep 1 (0 : Fin n → ℚ)) (by
        intro he
        have h0 := congrFun he 0
        simp [prep] at h0)
      simpa [form, prep, Fin.sum_univ_succ, d] using h
    let u : Fin n → ℚ := fun i => A i.succ 0 / d
    let S : Fin n → Fin n → ℚ :=
      fun i j => A i.succ j.succ - d * u i * u j
    have hs (i : Fin n) : A i.succ 0 = d * u i := by
      unfold u
      rw [mul_comm, div_mul_cancel₀ _ hd.ne']
    have hr (i : Fin n) : A 0 i.succ = d * u i := (sym 0 i.succ).trans (hs i)
    have ht (i j : Fin n) : A i.succ j.succ = d * u i * u j + S i j := by
      unfold S
      ring
    have hsym (i j : Fin n) : S i j = S j i := by
      unfold S
      rw [sym i.succ j.succ]
      ring
    have hpos (v : Fin n → ℚ) (hv : v ≠ 0) : 0 < form S v := by
      let x := -(∑ i, u i * v i)
      have hn : prep x v ≠ 0 := by
        intro he
        apply hv
        funext i
        simpa [prep] using congrFun he i.succ
      have h := pos _ hn
      rw [completion A d u S rfl hr hs ht x v] at h
      simpa [x] using h
    obtain ⟨L, D, diag, upper, piv, eq⟩ := ih S hsym hpos
    let L' : Fin (n+1) → Fin (n+1) → ℚ :=
      Fin.cons (α := fun _ => Fin (n+1) → ℚ) (prep 1 (0 : Fin n → ℚ))
        (fun i => prep (u i) (L i))
    refine ⟨L', prep d D, ?_, ?_, ?_, ?_⟩
    · intro k
      cases k using Fin.cases <;> simp [L', prep, diag]
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j => simp [L', prep]
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          change i.val.succ < 0 at hij
          exact (Nat.not_lt_zero _ hij).elim
        | succ j =>
          change i.val.succ < j.val.succ at hij
          have hij' : i < j := Nat.lt_of_succ_lt_succ hij
          simpa [L', prep] using upper i j hij'
    · intro k
      cases k using Fin.cases with
      | zero => simpa [prep] using hd
      | succ k => simpa [prep] using piv k
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp [Fin.sum_univ_succ, L', prep, d]
        | succ j => simp [Fin.sum_univ_succ, L', prep, hr]
      | succ i =>
        cases j using Fin.cases with
        | zero => simp [Fin.sum_univ_succ, L', prep, hs]
        | succ j =>
          simp only [Fin.sum_univ_succ, L', prep, Fin.cons_zero, Fin.cons_succ]
          rw [ht i j, eq i j]

private theorem expansion {n : ℕ} (A L : Fin n → Fin n → ℚ) (D v : Fin n → ℚ)
    (he : ∀ i j, A i j = ∑ k, D k * L i k * L j k) :
    form A v = ∑ k, D k * (∑ i, v i * L i k)^2 := by
  calc
    form A v = ∑ i, ∑ j, ∑ k, v i * (D k * L i k * L j k) * v j := by
      unfold form
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [he, Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ k, ∑ j, v i * (D k * L i k * L j k) * v j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, v i * (D k * L i k * L j k) * v j := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem pos_of_factors {n : ℕ} {A : Fin n → Fin n → ℚ} (f : Factors A)
    (v : Fin n → ℚ) (hv : v ≠ 0) : 0 < form A v := by
  obtain ⟨L,D,diag,upper,piv,he⟩ := f
  let I := Finset.univ.filter fun i => v i ≠ 0
  have hi : I.Nonempty := by
    by_contra hn
    apply hv
    funext i
    change v i = 0
    by_contra h
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let k := I.max' hi
  have hk : v k ≠ 0 := (Finset.mem_filter.mp (I.max'_mem hi)).2
  have hsum : (∑ i, v i * L i k) = v k := by
    rw [Finset.sum_eq_single k]
    · rw [diag, mul_one]
    · intro i _ hne
      by_cases h : v i = 0
      · rw [h, zero_mul]
      have hle : i ≤ k := I.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [upper i k (lt_of_le_of_ne hle hne), mul_zero]
    · simp
  rw [expansion A L D v he]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (piv i).le (sq_nonneg _))
    ⟨k, Finset.mem_univ _, ?_⟩
  rw [hsum]
  exact mul_pos (piv k) (sq_pos_of_ne_zero hk)

end URHStrong.LDL
end
