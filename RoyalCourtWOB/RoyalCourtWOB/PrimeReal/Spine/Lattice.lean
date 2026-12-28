import RoyalCourtWOB.PrimeReal.Spine.BX36

/-! BX36. Denominators of finite prefixes. The multiplier d depends on
the rational presentation, while L n depends only on the marker weights. -/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false

def Clears (b : ℕ → ℚ) (L : ℕ → ℕ) : Prop :=
  ∀ n, 0 < L n ∧ ∀ i ≤ n, ∃ k : ℤ, (L n : ℝ) * (b i : ℝ) = (k : ℝ)

def commonDen (b : ℕ → ℚ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (n+1), (b i).den

private theorem clear_rat (q : ℚ) : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
  have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt q.den_pos)
  rw [mul_comm (q.den : ℝ), Rat.cast_def, div_mul_cancel₀ _ hn]

theorem commonDen_clears (b : ℕ → ℚ) : Clears b (commonDen b) := by
  intro n
  constructor
  · unfold commonDen
    exact Finset.prod_pos (fun i _ => (b i).den_pos)
  · intro i hi
    have hd : (b i).den ∣ commonDen b n :=
      Finset.dvd_prod_of_mem (fun j => (b j).den)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    obtain ⟨m, hm⟩ := hd
    refine ⟨(m : ℤ) * (b i).num, ?_⟩
    rw [hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← clear_rat (b i)]
    ring

/-- The same denominator clears q and the coefficient at every digit,
including digits outside every set in the presentation. -/
private theorem coeff_lattice (l : Terms) (q : ℚ) :
    ∃ d : ℕ, 0 < d ∧ (∃ k : ℤ, (d : ℝ) * (q : ℝ) = (k : ℝ)) ∧
      ∀ i : ℕ, ∃ k : ℤ, (d : ℝ) * (coeff l i : ℝ) = (k : ℝ) := by
  induction l with
  | nil =>
    refine ⟨q.den, q.den_pos, ⟨q.num, clear_rat q⟩, ?_⟩
    exact fun _ => ⟨0, by simp [coeff]⟩
  | cons a l ih =>
    obtain ⟨d, hd, ⟨k, hk⟩, hc⟩ := ih
    refine ⟨d * a.1.den, Nat.mul_pos hd a.1.den_pos, ⟨(a.1.den : ℤ) * k, ?_⟩, ?_⟩
    · rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hk]
      ring
    · intro i
      obtain ⟨j, hj⟩ := hc i
      by_cases hi : i ∈ a.2
      · refine ⟨(d : ℤ) * a.1.num + (a.1.den : ℤ) * j, ?_⟩
        rw [coeff, digit_mem hi, mul_one]
        rw [Nat.cast_mul, Rat.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul,
          Int.cast_natCast, Int.cast_natCast]
        rw [← clear_rat a.1, ← hj]
        ring
      · refine ⟨(a.1.den : ℤ) * j, ?_⟩
        rw [coeff, digit_notMem hi, mul_zero, zero_add]
        rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hj]
        ring

theorem prefix_lattice {b : ℕ → ℚ} {L : ℕ → ℕ} (h : Clears b L) (l : Terms) (q : ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, ∃ k : ℤ,
      (d : ℝ) * (L n : ℝ) *
        ((q : ℝ) - ∑ i ∈ Finset.range (n+1), (coeff l i : ℝ) * (b i : ℝ)) = (k : ℝ) := by
  obtain ⟨d, hd, ⟨k, hk⟩, hc⟩ := coeff_lattice l q
  refine ⟨d, hd, ?_⟩
  intro n
  have hsum : ∀ t : ℕ, t ≤ n+1 → ∃ u : ℤ,
      (d : ℝ) * (L n : ℝ) *
        (∑ i ∈ Finset.range t, (coeff l i : ℝ) * (b i : ℝ)) = (u : ℝ) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨0, by simp⟩
    | succ t ih =>
      intro ht
      have htn : t ≤ n := Nat.le_of_succ_le_succ ht
      obtain ⟨u, hu⟩ := ih (Nat.le_succ_of_le htn)
      obtain ⟨j, hj⟩ := hc t
      obtain ⟨v, hv⟩ := (h n).2 t htn
      refine ⟨u + j * v, ?_⟩
      rw [Finset.sum_range_succ, mul_add, hu, Int.cast_add, Int.cast_mul, ← hj, ← hv]
      ring
  obtain ⟨u, hu⟩ := hsum (n+1) le_rfl
  refine ⟨(L n : ℤ) * k - u, ?_⟩
  rw [mul_sub, hu, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hk]
  ring

end RoyalCourtWOB.PrimeReal
