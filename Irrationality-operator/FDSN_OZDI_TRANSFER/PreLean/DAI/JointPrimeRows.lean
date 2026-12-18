import Mathlib.Data.Nat.Prime.Infinite
import FDSN_OZDI_PRIME_LIFT.PrimeLiftCanonical

/-!
Prime-row independence, using the existing quantitative separation lemmas
and Euclid's cofinal-prime theorem rather than prime distribution.
-/

noncomputable section
namespace FDSNOZDITransfer.PreLean.DAI

open scoped BigOperators
open CX01OZDI FDSNOZDIPrimeLift

private theorem prime_separation_small_tail (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ p : Nat.Primes, 1 ≤ Real.log (p.val : ℝ) ∧
      M * (1 / Real.log (p.val : ℝ) + 1 / (p.val : ℝ)) < A := by
  let T : ℝ := 1 + 4*M/A
  have hT : 1 ≤ T := by
    dsimp [T]
    have hh : 0 ≤ 4*M/A := by positivity
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp T)
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes n
  let x : ℝ := (q : ℝ)
  have hx : Real.exp T < x := hn.trans_le (by exact_mod_cast hqn)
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
  refine ⟨⟨q, hq⟩, by change 1 ≤ Real.log x; linarith, ?_⟩
  change M * (1 / Real.log x + 1 / x) < A
  calc
    M * (1 / Real.log x + 1 / x) ≤ M * (1 / Real.log x + 1 / Real.log x) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hi _) hM
    _ = (2*M) / Real.log x := by ring
    _ < A := (div_lt_iff₀ hl0).2 hmul

private theorem row_eq_dirichlet (i : CX01OZDI.Index) (p : Nat.Primes) :
    ozdiArithmeticRow i p =
      (((-(Real.log (p.val : ℝ))) ^ i.2 : ℝ) : ℂ) /
        (p.val : ℂ) ^ (2*i.1+3) := by
  unfold ozdiArithmeticRow
  simp only [Complex.ofReal_pow, Complex.ofReal_neg, Complex.natCast_log]
  rw [show -(Complex.log (p.val : ℂ)) =
    (-1 : ℂ) * Complex.log (p.val : ℂ) by ring, mul_pow]
  rw [div_eq_mul_inv, ← inv_pow]
  rw [show 2*i.1+3 = 3 + i.1*2 by omega, pow_add]
  ring

set_option maxHeartbeats 2000000 in
theorem finite_prime_row_witness (s : Finset CX01OZDI.Index) (c : CX01OZDI.Index → ℂ)
    (h : ∃ i ∈ s, c i ≠ 0) :
    ∃ p : Nat.Primes, (∑ i ∈ s, c i * ozdiArithmeticRow i p) ≠ 0 := by
  classical
  obtain ⟨a, ha, hca, hlead⟩ := leading_index_exists s c h
  let M : ℝ := ∑ j ∈ s, ‖c j‖ * (j.2.factorial : ℝ)
  have hM : 0 ≤ M := by
    unfold M
    exact Finset.sum_nonneg (fun j hj => by positivity)
  obtain ⟨p, hl, hsmall⟩ := prime_separation_small_tail ‖c a‖ M
    (norm_pos_iff.mpr hca) hM
  let x : ℝ := (p.val : ℝ)
  let t := Real.log x
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr p.property.ne_zero)
  have hx0 : 0 < x := by linarith
  have ht : 1 ≤ t := hl
  have ht0 : 0 < t := by linarith
  let w : ℂ := ((x^(2*a.1+3) / t^a.2 : ℝ) : ℂ)
  let f : CX01OZDI.Index → ℂ := fun j => w * (c j * (((-t)^j.2 : ℝ) : ℂ) / (x : ℂ)^(2*j.1+3))
  let A : ℂ := (-1 : ℂ)^a.2 * c a
  let ε : ℝ := 1/t + 1/x
  let mass : CX01OZDI.Index → ℝ := fun j => ‖c j‖ * (j.2.factorial : ℝ)
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have hfa : f a = A := normalized_leading_term _ _ _ _ _ hx0 ht0
  have hbound : ∀ j ∈ s.erase a, ‖f j‖ ≤ ε * mass j := by
    intro j hj
    obtain ⟨hne, hjv⟩ := Finset.mem_erase.mp hj
    by_cases hz : c j = 0
    · simp [f, mass, hz]
    have hfac : 1 ≤ (j.2.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j.2
    rcases hlead j hjv hz hne with hk | ⟨hk, hm⟩
    · let d := j.1 - a.1
      have hd : 1 ≤ d := by dsimp [d]; omega
      have hjk : j.1 = a.1 + d := by dsimp [d]; omega
      have hnorm : ‖f j‖ = ‖c j‖ * (t^j.2 / (x^(2*d)*t^a.2)) := by
        unfold f w
        rw [hjk]
        exact normalized_term_norm _ _ _ _ _ _ _ hx0 ht0
      rw [hnorm]
      calc
        _ ≤ ‖c j‖ * ((j.2.factorial : ℝ)/x) :=
          mul_le_mul_of_nonneg_left (separation_higher_index_bound x d j.2 a.2 hx hl hd) (norm_nonneg _)
        _ = (1/x) * mass j := by unfold mass; ring
        _ ≤ ε * mass j := mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith [show 0 ≤ 1/t by positivity]) (by unfold mass; positivity)
    · have hnorm : ‖f j‖ = ‖c j‖ * (t^j.2 / t^a.2) := by
        unfold f w
        rw [hk]
        simpa using normalized_term_norm (c j) x t a.1 0 j.2 a.2 hx0 ht0
      rw [hnorm]
      calc
        _ ≤ ‖c j‖ * (1/t) := mul_le_mul_of_nonneg_left (separation_lower_degree_bound t j.2 a.2 ht hm) (norm_nonneg _)
        _ ≤ (1/t) * mass j := by
          unfold mass
          have hh := mul_le_mul_of_nonneg_left hfac (norm_nonneg (c j))
          rw [mul_one] at hh
          simpa [mul_comm] using mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/t by positivity)
        _ ≤ ε * mass j := mul_le_mul_of_nonneg_right (by dsimp [ε]; linarith [show 0 ≤ 1/x by positivity]) (by unfold mass; positivity)
  have hsum : w * (∑ j ∈ s, c j * ozdiArithmeticRow j p) = ∑ j ∈ s, f j := by
    unfold f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [row_eq_dirichlet] <;> simp [x, t]
  have hsplit : w * (∑ j ∈ s, c j * ozdiArithmeticRow j p) - A = ∑ j ∈ s.erase a, f j := by
    rw [hsum, ← hfa]
    have hh := Finset.sum_erase_add s f ha
    exact sub_eq_of_eq_add (by simpa [add_comm] using hh.symm)
  have hmass : ∑ j ∈ s.erase a, mass j ≤ M := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j hj hn => by unfold mass; positivity)
  have hnormA : ‖A‖ = ‖c a‖ := by simp [A, norm_mul, norm_pow]
  refine ⟨p, normalized_witness w _ A ?_⟩
  rw [hsplit, hnormA]
  calc
    _ ≤ ε * ∑ j ∈ s.erase a, mass j := finite_tail_bound _ _ _ _ hbound
    _ ≤ ε * M := mul_le_mul_of_nonneg_left hmass he
    _ < ‖c a‖ := by simpa [ε, t, x, mul_comm] using hsmall


/-- No additional prime-row assumption is needed: the characteristic-zero
finite linear-combination test follows from the cofinal prime witness. -/
theorem primeRowsIndependent_derived : FDSNOZDIPrimeLift.PrimeRowsIndependent := by
  classical
  unfold FDSNOZDIPrimeLift.PrimeRowsIndependent
  apply linearIndependent_iff'.mpr
  intro s c hsum i hi
  by_contra hci
  obtain ⟨p, hp⟩ := finite_prime_row_witness s c ⟨i, hi, hci⟩
  apply hp
  have he := congrFun hsum p
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he

#print axioms finite_prime_row_witness
#print axioms primeRowsIndependent_derived

end FDSNOZDITransfer.PreLean.DAI

