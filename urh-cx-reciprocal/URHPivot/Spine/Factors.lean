import URHPivot.Spine.Transfer

/-! A concrete family with one local factor per row. All digits are rationally generated.
See the note for the all-size proof on paper and the sharpness of the bias.
This file does not use a logarithm oracle, transcendental constants or real coefficients.
-/
set_option autoImplicit false

namespace URHConditional.Pivot

/-- Truncated 2 arctanh((q-1)/(q+1)), evaluated in the rationals. -/
def logApprox (q m : ℕ) : ℚ :=
  let z := ((q : ℚ) - 1) / ((q : ℚ) + 1)
  2 * ∑ k ∈ Finset.range (2 * q * m^4), z^(2*k+1) / (2*(k : ℚ)+1)

def logWord (q m : ℕ) : ℤ :=
  ⌊(m : ℚ)^4 * logApprox q m + (1 : ℚ)/2⌋

def localCode (q b : ℕ) : Code where
  bias := b
  pole := 0
  digit m r :=
    if ∃ k ∈ Finset.Icc 1 m, q^k = r then -logWord q m else 0

/-- Row r corresponds to the single factor 1 - (r+2)^(-s). -/
def pilot (r : ℕ) : Code := localCode (r+2) 1

/-- Stronger than cofinality. This is a new proof target, not a declaration of truth. -/
def PilotAll : Prop :=
  ∀ r m : ℕ, 0 < m → test (pilot r) m = true

theorem pilot_of_all (a : PilotAll) : CX_PICK pilot := by
  intro r M
  exact ⟨M+1, Nat.le_succ M, (pass_iff_test _ _).mpr (a r _ (Nat.succ_pos M))⟩

/-- With bias zero and m < q, all coefficients are still beyond the truncation.
This is the positive finite prefix of the counterexample in the note. -/
theorem unseen (q m : ℕ) (hm : 0 < m) (hlt : m < q) :
    Pass (localCode q 0) m := by
  have hq : 0 < q := lt_trans hm hlt
  have hz (r : ℕ) (hr : r ∈ Finset.Icc 2 m) :
      (localCode q 0).digit m r = 0 := by
    have no : ¬ ∃ k ∈ Finset.Icc 1 m, q^k = r := by
      rintro ⟨k, hk, rfl⟩
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hp : q ≤ q^k := by
        cases k with
        | zero => omega
        | succ k =>
          rw [pow_succ]
          have hn : 1 ≤ q^k := Nat.succ_le_of_lt (pow_pos hq k)
          simpa only [one_mul] using Nat.mul_le_mul_right q hn
      exact (not_lt_of_ge (le_trans hp (Finset.mem_Icc.mp hr).2)) hlt
    simp only [localCode, if_neg no]
  have hw (i : ℕ) : word (localCode q 0) m i = 0 := by
    have emptySum :
        (∑ r ∈ Finset.Icc 2 m, (localCode q 0).digit m r / (r : ℤ)^(6+i)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [hz r hr, Int.zero_ediv]
    unfold word
    rw [emptySum]
    simp [localCode]
  let L : MatQ m := fun i j => if i = j then 1 else 0
  let D : Fin m → ℚ := fun _ => ((m : ℚ)⁻¹)^2
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  refine ⟨hm, L, D, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [L]
  · intro i j hij
    exact if_neg (ne_of_lt hij)
  · intro i
    dsimp only [D]
    positivity
  · intro i j
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        simp [grid, sample, hw, L, D]
      · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
        simp [grid, sample, hw, L, D, hv, h, Ne.symm h]
    · intro k _ hki
      simp [L, Ne.symm hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ _))

end URHConditional.Pivot
