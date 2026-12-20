import AttackOnTPC.RHTPC.Spine.AbelGap

/-!
# Finite Abel summation for the odd Möbius coefficient

At a cube cutoff the allowed moduli extend exactly to the cube root.
An increment in the difference of two truncated Dirichlet series gives
the Abel tail times the increment of the main coefficient. The final
boundary term is retained for every finite cutoff.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def oddSeries (K : ℕ) (s : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 K).filter Odd,
    mob d / (Nat.totient d : ℝ) * (d : ℝ)^(-s)

theorem abel_smallModuli_cube {k : ℕ} (hk : 1 ≤ k) :
    smallModuli (k^3) = (Finset.Icc 1 k).filter Odd := by
  have hcube : k ≤ k^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk (by decide : 1 ≤ (3 : ℕ)))
  have hgap : k^3 + 2 < (k+1)^3 := by nlinarith [Nat.zero_le (k^2)]
  ext d
  simp only [smallModuli, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, hcut, ho⟩
    refine ⟨⟨hd, ?_⟩, ho⟩
    by_contra! hgt
    have hu := pow_le_pow_left₀ (Nat.zero_le (k+1)) (show k+1 ≤ d from hgt) 3
    exact hgap.not_ge (hu.trans hcut)
  · rintro ⟨⟨hd, hdk⟩, ho⟩
    have hu := pow_le_pow_left₀ (Nat.zero_le d) hdk 3
    exact ⟨⟨hd, by omega⟩, by omega, ho⟩

private theorem abel_sum_step {l k : ℕ} (hl : l ≤ k+1) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc l (k+1), f d = (∑ d ∈ Finset.Icc l k, f d) + f (k+1) := by
  have he : Finset.Icc l (k+1) = insert (k+1) (Finset.Icc l k) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hout : k+1 ∉ Finset.Icc l k := by
    intro h
    have := (Finset.mem_Icc.mp h).2
    omega
  rw [he, Finset.sum_insert hout, add_comm]

private theorem abel_term {s : ℝ} (hs : 0 < s) {d : ℕ} (hd : 2 ≤ d) :
    ((if Odd d then mob d / (Nat.totient d : ℝ) * (d : ℝ)^(-(2*s)) else 0) -
      (if Odd d then mob d / (Nat.totient d : ℝ) * (d : ℝ)^(-s) else 0)) / s =
    abelTail s d * (-(if Odd d then mob d * Real.log d / (Nat.totient d : ℝ) else 0)) := by
  by_cases ho : Odd d
  · have hl : 0 < Real.log d :=
      Real.log_pos (by exact_mod_cast (show 1 < d from hd))
    have ht : 0 < (Nat.totient d : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    simp only [if_pos ho, abelTail]
    field_simp <;> ring
  · simp [ho]

private theorem abel_diff_step {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    (oddSeries (k+1) (2*s) - oddSeries (k+1) s) / s =
      (oddSeries k (2*s) - oddSeries k s) / s +
      abelTail s (k+1) * (mainCoeff ((k+1)^3) - mainCoeff (k^3)) := by
  have hk' : 1 ≤ k+1 := by omega
  have ht := abel_term hs (show 2 ≤ k+1 by omega)
  simp only [oddSeries, mainCoeff, abel_smallModuli_cube hk,
    abel_smallModuli_cube hk', Finset.sum_filter, abel_sum_step hk']
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

private theorem abelCoefficient_aux {s : ℝ} (hs : 0 < s) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 2 K, abelWeight s k * mainCoeff (k^3) =
      (oddSeries K (2*s) - oddSeries K s) / s - abelTail s (K+1) * mainCoeff (K^3) := by
  induction K, hK using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : (1 : ℕ) < 2), Finset.sum_empty,
      mainCoeff, abel_smallModuli_cube (show 1 ≤ (1 : ℕ) from le_rfl)]
    simp [oddSeries, Finset.sum_filter, Real.one_rpow]
  | succ k hk ih =>
    rw [abel_sum_step (show 2 ≤ k+1 by omega), ih, abel_diff_step hs hk, abelWeight]
    ring

/-- Exact coefficient on a finite Abel window beginning at 2. -/
theorem abelCoefficient_sum {s : ℝ} (hs : 0 < s) {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Icc 2 K, abelWeight s k * mainCoeff (k^3) =
      (oddSeries K (2*s) - oddSeries K s) / s - abelTail s (K+1) * mainCoeff (K^3) :=
  abelCoefficient_aux hs (by omega)

end AttackOnTPC.RHTPC
