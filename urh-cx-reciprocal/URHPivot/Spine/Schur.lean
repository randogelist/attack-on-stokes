import URHPivot.Spine.Forms

/-! The smaller matrix is multiplied by its positive pivot to avoid division. -/
set_option autoImplicit false

namespace URHConditional.Pivot

variable {n : ℕ}

def corner (a : MatQ (n+1)) : MatQ n := fun i j => a i.succ j.succ

def edge (a : MatQ (n+1)) (v : Fin n → ℚ) : ℚ := ∑ i, v i * a i.succ 0

def stepQ (a : MatQ (n+1)) : MatQ n :=
  fun i j => a 0 0 * a i.succ j.succ - a i.succ 0 * a j.succ 0

theorem step_symm {a : MatQ (n+1)} (hs : SymmQ a) : SymmQ (stepQ a) := by
  intro i j
  unfold stepQ
  rw [hs i.succ j.succ, mul_comm (a i.succ 0) (a j.succ 0)]

theorem form_extend {a : MatQ (n+1)} (hs : SymmQ a) (x : ℚ) (v : Fin n → ℚ) :
    form a (extend x v) =
      a 0 0 * x^2 + 2 * x * edge a v + form (corner a) v := by
  have left : (∑ j : Fin n, x * a 0 j.succ * v j) = x * edge a v := by
    unfold edge
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs 0 j.succ]
    ring
  have right : (∑ i : Fin n, v i * a i.succ 0 * x) = edge a v * x := by
    unfold edge
    rw [Finset.sum_mul]
  simp only [form, corner, Fin.sum_univ_succ, extend_zero, extend_succ,
    Finset.sum_add_distrib, left, right]
  ring

theorem form_step (a : MatQ (n+1)) (v : Fin n → ℚ) :
    form (stepQ a) v = a 0 0 * form (corner a) v - (edge a v)^2 := by
  have sq : (edge a v)^2 =
      ∑ i : Fin n, ∑ j : Fin n, (v i * a i.succ 0) * (v j * a j.succ 0) := by
    unfold edge
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [sq]
  simp only [form, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold stepQ corner
  ring

/-- Minimize over the first coordinate, holding the remaining coordinates fixed. -/
theorem step_of_positive {a : MatQ (n+1)} (hs : SymmQ a) (ha : Positive a) :
    0 < a 0 0 ∧ Positive (stepQ a) := by
  have hp : 0 < a 0 0 := by
    have ne : extend 1 (0 : Fin n → ℚ) ≠ 0 := by
      intro h
      exact one_ne_zero (show (1 : ℚ) = 0 from congrFun h 0)
    have h := ha _ ne
    rw [form_extend hs] at h
    simpa [form, edge] using h
  refine ⟨hp, ?_⟩
  intro v hv
  let x := -(edge a v) / a 0 0
  have ne : extend x v ≠ 0 := by
    intro h
    exact hv (funext fun i => show v i = 0 from congrFun h i.succ)
  have he : form (stepQ a) v = a 0 0 * form a (extend x v) := by
    rw [form_step, form_extend hs]
    dsimp only [x]
    field_simp [hp.ne'] <;> ring
  rw [he]
  exact mul_pos hp (ha _ ne)

/-- Lift the smaller factorization with one new column and rescaled pivots. -/
theorem ldl_of_step {a : MatQ (n+1)} (hs : SymmQ a) (hp : 0 < a 0 0)
    (ht : LDL (stepQ a)) : LDL a := by
  obtain ⟨L, D, hl, hu, hd, he⟩ := ht
  let M : MatQ (n+1) :=
    Fin.cases (motive := fun _ => Fin (n+1) → ℚ)
      (extend 1 0) (fun i => extend (a i.succ 0 / a 0 0) (L i))
  let E := extend (a 0 0) (fun k : Fin n => D k / a 0 0)
  have m00 : M 0 0 = 1 := rfl
  have m0s (j : Fin n) : M 0 j.succ = 0 := rfl
  have ms0 (i : Fin n) : M i.succ 0 = a i.succ 0 / a 0 0 := rfl
  have mss (i j : Fin n) : M i.succ j.succ = L i j := rfl
  have e0 : E 0 = a 0 0 := rfl
  have es (i : Fin n) : E i.succ = D i / a 0 0 := rfl
  refine ⟨M, E, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact m00
    | succ i => exact hl i
  · intro i j
    cases j using Fin.cases with
    | zero => exact fun hij => False.elim (Nat.not_lt_zero i.val hij)
    | succ j =>
      cases i using Fin.cases with
      | zero => exact fun _ => m0s j
      | succ i => exact fun hij => hu i j (Nat.lt_of_succ_lt_succ hij)
  · intro k
    cases k using Fin.cases with
    | zero => exact hp
    | succ k => exact div_pos (hd k) hp
  · intro i j
    rw [Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [e0, m00, m0s, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
      | succ j =>
        simp only [e0, m00, m0s, ms0, mul_one, mul_zero, zero_mul,
          Finset.sum_const_zero, add_zero]
        rw [hs 0 j.succ]
        field_simp [hp.ne'] <;> ring
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [e0, m00, m0s, ms0, mul_one, mul_zero,
          Finset.sum_const_zero, add_zero]
        field_simp [hp.ne'] <;> ring
      | succ j =>
        have rest : (∑ k : Fin n, D k / a 0 0 * L i k * L j k) =
            stepQ a i j / a 0 0 := by
          rw [he i j]
          conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        simp only [e0, es, ms0, mss, rest, stepQ]
        field_simp [hp.ne'] <;> ring

theorem ldl_of_positive {m : ℕ} (a : MatQ m) (hs : SymmQ a) (ha : Positive a) :
    LDL a := by
  induction m with
  | zero =>
    exact ⟨fun _ _ => 0, fun _ => 0, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨hp, ht⟩ := step_of_positive hs ha
    exact ldl_of_step hs hp (ih _ (step_symm hs) ht)

theorem positive_iff_step {a : MatQ (n+1)} (hs : SymmQ a) :
    Positive a ↔ 0 < a 0 0 ∧ Positive (stepQ a) := by
  refine ⟨step_of_positive hs, ?_⟩
  rintro ⟨hp, ht⟩
  exact positive_of_ldl (ldl_of_step hs hp (ldl_of_positive _ (step_symm hs) ht))

end URHConditional.Pivot
