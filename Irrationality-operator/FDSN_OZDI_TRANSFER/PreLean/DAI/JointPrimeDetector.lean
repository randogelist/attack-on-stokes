import Mathlib.Data.Nat.Prime.Infinite
import CX_01_OZDI.Spine.S02b_Separation

/-!
Direct prime-predecessor detection. This is the specialized form of
CX01OZDI.separation_derived, changing only the Archimedean witness to
a cofinal prime. The existing normalized summand and finite-tail
bounds are reused. No generic linear-independence or prime-row
conversion lemma is required.
-/

noncomputable section
namespace FDSNOZDITransfer.PreLean.DAI

open CX01OZDI
open scoped BigOperators

private theorem prime_separation_small_tail (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ q : Nat.Primes,
      1 ≤ Real.log (((q.val - 1 : ℕ) : ℝ) + 1) ∧
      M * (1 / Real.log (((q.val - 1 : ℕ) : ℝ) + 1) +
        1 / (((q.val - 1 : ℕ) : ℝ) + 1)) < A := by
  let T : ℝ := 1 + 4*M/A
  have hT : 1 ≤ T := by
    dsimp [T]
    have hh : 0 ≤ 4*M/A := by positivity
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp T)
  obtain ⟨r, hrN, hr⟩ := Nat.exists_infinite_primes N
  let q : Nat.Primes := ⟨r, hr⟩
  let n : ℕ := q.val - 1
  let x : ℝ := (n : ℝ) + 1
  have hn : n + 1 = q.val :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr q.property.ne_zero)
  have hreal : (n : ℝ) + 1 = (q.val : ℝ) := by
    exact_mod_cast hn
  have hqreal : (N : ℝ) ≤ (q.val : ℝ) := by
    exact_mod_cast (show N ≤ q.val from hrN)
  have hx : Real.exp T < x := by
    change Real.exp T < (n : ℝ) + 1
    rw [hreal]
    exact hN.trans_le hqreal
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have hl : T < Real.log x := by
    rw [← Real.log_exp T]
    exact Real.strictMonoOn_log (Real.exp_pos _) hx0 hx
  have hl0 : 0 < Real.log x := by linarith
  have hlx : Real.log x ≤ x := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith
  have hi : 1 / x ≤ 1 / Real.log x :=
    div_le_div_of_nonneg_left (by norm_num) hl0 hlx
  have hmul : 2*M < A * Real.log x := by
    have hh := (div_lt_iff₀ hA).mp (show 4*M/A < Real.log x by
      dsimp [T] at hl; linarith)
    nlinarith
  refine ⟨q, by change 1 ≤ Real.log x; linarith, ?_⟩
  change M * (1 / Real.log x + 1 / x) < A
  calc
    M * (1 / Real.log x + 1 / x) ≤ M * (1 / Real.log x + 1 / Real.log x) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hi _) hM
    _ = (2*M) / Real.log x := by ring
    _ < A := (div_lt_iff₀ hl0).2 hmul

/- Every nonzero evaluated finite gradient has a nonzero coefficient at
the predecessor of some prime. -/
set_option maxHeartbeats 2000000 in
theorem separation_at_prime (p : CX01OZDI.Poly)
    (h : ∃ i, gradient p i ≠ 0) :
    ∃ q : Nat.Primes, coefficient p (q.val - 1) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := h
  obtain ⟨a, ha, hca, hlead⟩ := leading_index_exists p.vars (gradient p)
    ⟨i, gradient_mem_vars p i hi, hi⟩
  let M := coefficientMass p
  have hM : 0 ≤ M := by
    unfold M coefficientMass
    exact Finset.sum_nonneg (fun j hj => by positivity)
  obtain ⟨q, hl, hsmall⟩ := prime_separation_small_tail ‖gradient p a‖ M
    (norm_pos_iff.mpr hca) hM
  let n : ℕ := q.val - 1
  let x : ℝ := (n : ℝ) + 1
  let t := Real.log x
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx0 : 0 < x := by linarith
  have ht : 1 ≤ t := hl
  have ht0 : 0 < t := by linarith
  let w : ℂ := ((x^(2*a.1+3) / t^a.2 : ℝ) : ℂ)
  let f : Index → ℂ := fun j => w * (gradient p j * (((-t)^j.2 : ℝ) : ℂ) / (x : ℂ)^(2*j.1+3))
  let A : ℂ := (-1 : ℂ)^a.2 * gradient p a
  let ε : ℝ := 1/t + 1/x
  let mass : Index → ℝ := fun j => ‖gradient p j‖ * (j.2.factorial : ℝ)
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have hfa : f a = A := normalized_leading_term _ _ _ _ _ hx0 ht0
  have hbound : ∀ j ∈ p.vars.erase a, ‖f j‖ ≤ ε * mass j := by
    intro j hj
    obtain ⟨hne, hjv⟩ := Finset.mem_erase.mp hj
    by_cases hz : gradient p j = 0
    · simp [f, mass, hz]
    have hfac : 1 ≤ (j.2.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j.2
    rcases hlead j hjv hz hne with hk | ⟨hk, hm⟩
    · let d := j.1 - a.1
      have hd : 1 ≤ d := by dsimp [d]; omega
      have hjk : j.1 = a.1 + d := by dsimp [d]; omega
      have hnorm : ‖f j‖ = ‖gradient p j‖ * (t^j.2 / (x^(2*d)*t^a.2)) := by
        unfold f w
        rw [hjk]
        exact normalized_term_norm _ _ _ _ _ _ _ hx0 ht0
      rw [hnorm]
      calc
        _ ≤ ‖gradient p j‖ * ((j.2.factorial : ℝ)/x) :=
          mul_le_mul_of_nonneg_left (separation_higher_index_bound x d j.2 a.2 hx hl hd) (norm_nonneg _)
        _ = (1/x) * mass j := by unfold mass; ring
        _ ≤ ε * mass j := mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith [show 0 ≤ 1/t by positivity]) (by unfold mass; positivity)
    · have hnorm : ‖f j‖ = ‖gradient p j‖ * (t^j.2 / t^a.2) := by
        unfold f w
        rw [hk]
        simpa using normalized_term_norm (gradient p j) x t a.1 0 j.2 a.2 hx0 ht0
      rw [hnorm]
      calc
        _ ≤ ‖gradient p j‖ * (1/t) := mul_le_mul_of_nonneg_left (separation_lower_degree_bound t j.2 a.2 ht hm) (norm_nonneg _)
        _ ≤ (1/t) * mass j := by
          unfold mass
          have hh := mul_le_mul_of_nonneg_left hfac (norm_nonneg (gradient p j))
          rw [mul_one] at hh
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/t by positivity)
        _ ≤ ε * mass j := mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith [show 0 ≤ 1/x by positivity]) (by unfold mass; positivity)
  have hsum : w * coefficient p n = ∑ j ∈ p.vars, f j := by
    unfold coefficient f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [x, t]
  have hsplit : w * coefficient p n - A = ∑ j ∈ p.vars.erase a, f j := by
    rw [hsum, ← hfa]
    have hh := Finset.sum_erase_add p.vars f ha
    exact sub_eq_of_eq_add (by simpa [add_comm] using hh.symm)
  have hmass : ∑ j ∈ p.vars.erase a, mass j ≤ M := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j hj hn => by unfold mass; positivity)
  have hnormA : ‖A‖ = ‖gradient p a‖ := by simp [A, norm_mul, norm_pow]
  refine ⟨q, normalized_witness w (coefficient p n) A ?_⟩
  rw [hsplit, hnormA]
  calc
    _ ≤ ε * ∑ j ∈ p.vars.erase a, mass j := finite_tail_bound _ _ _ _ hbound
    _ ≤ ε * M := mul_le_mul_of_nonneg_left hmass he
    _ < ‖gradient p a‖ := by simpa [ε, t, x, mul_comm] using hsmall

#print axioms separation_at_prime

end FDSNOZDITransfer.PreLean.DAI
