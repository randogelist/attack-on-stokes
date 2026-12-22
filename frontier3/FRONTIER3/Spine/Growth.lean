import FRONTIER3.Spine.Kernel

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace FRONTIER3

def Late (A : ℕ → ℚ) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧ A n ≤ (n : ℚ) * Hn n
def LinearBound (A : ℕ → ℚ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → A n ≤ (n : ℚ) * C
def Escape (A : ℕ → ℚ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℚ)^2 < A n

theorem Hn_le (n : ℕ) : Hn n ≤ (n : ℚ) := by
  unfold Hn
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [div_le_iff₀ (by positivity : 0 < (i : ℚ) + 1)]
      have hi : (0 : ℚ) ≤ i := by positivity
      linarith
    _ = _ := by simp

theorem Hn_dyadic (t : ℕ) : (t : ℚ) / 2 ≤ Hn (2^t) := by
  induction t with
  | zero => norm_num [Hn]
  | succ t ih =>
    let n : ℕ := 2^t
    have hn : (0 : ℚ) < n := by dsimp [n]; positivity
    have block : (1 : ℚ) / 2 ≤ ∑ i ∈ Finset.range n, (1 : ℚ) / (((n+i : ℕ) : ℚ) + 1) := by
      calc
        (1 : ℚ) / 2 = ∑ _i ∈ Finset.range n, (1 : ℚ) / (2 * (n : ℚ)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hn.ne'] <;> ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have hlt : i < n := Finset.mem_range.mp hi
          have hi' : ((n+i : ℕ) : ℚ) + 1 ≤ 2 * (n : ℚ) := by
            exact_mod_cast (show n+i+1 ≤ 2*n by omega)
          exact one_div_le_one_div_of_le (by positivity) hi'
    rw [pow_succ, mul_two]
    calc
      ((t.succ : ℕ) : ℚ) / 2 = (t : ℚ) / 2 + 1 / 2 := by push_cast; ring
      _ ≤ Hn (2^t) + ∑ i ∈ Finset.range n, (1 : ℚ) / (((n+i : ℕ) : ℚ) + 1) :=
        add_le_add ih block
      _ = _ := by
        exact (Finset.sum_range_add (fun i : ℕ => (1 : ℚ) / ((i : ℚ)+1)) n n).symm

theorem index_lt_pow (j : ℕ) : j < 2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ]
    omega

theorem late_of_linear {A : ℕ → ℚ} (hA : LinearBound A) : Late A := by
  obtain ⟨C, hC⟩ := hA
  intro M
  let t := 2*C+M
  have hlt : t < 2^t := index_lt_pow t
  have hn : 1 ≤ 2^t := by omega
  have hct : (C : ℚ) ≤ (t : ℚ)/2 := by
    dsimp [t]
    push_cast
    have hm : (0 : ℚ) ≤ M := by positivity
    linarith
  have hMt : M ≤ t := by dsimp [t]; omega
  refine ⟨2^t, hMt.trans hlt.le, hn, ?_⟩
  exact (hC _ hn).trans (mul_le_mul_of_nonneg_left (hct.trans (Hn_dyadic t)) (by positivity))

theorem not_late_of_escape {A : ℕ → ℚ} (hA : Escape A) : ¬ Late A := by
  rintro h
  obtain ⟨N,hN⟩ := hA
  obtain ⟨n,hn,_,hbound⟩ := h N
  apply (not_lt_of_ge (hbound.trans (mul_le_mul_of_nonneg_left (Hn_le n)
    (by positivity : 0 ≤ (n : ℚ)))))
  simpa only [sq] using hN n hn

/-- The two analytic estimates are explicit hypotheses, with no imported
    assumption about zero locations. This is the arithmetic implication. -/
theorem late_iff {A : ℕ → ℚ} {P : Prop}
    (upper : P → LinearBound A) (lower : ¬ P → Escape A) : Late A ↔ P := by
  constructor
  · intro h
    by_contra hp
    exact not_late_of_escape (lower hp) h
  · intro hp
    exact late_of_linear (upper hp)

end FRONTIER3
end
