import AttackOnCollatz.FiniteSquareSieve

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- The selected finite support is closed under divisors. -/
theorem oddSquarefreeDivisors_downward {z m d : ℕ}
    (hm : m ∈ oddSquarefreeDivisors z) (hd : d ∣ m) :
    d ∈ oddSquarefreeDivisors z := by
  have hm' := Finset.mem_filter.mp hm
  have hmpos : 0 < m := by
    have := (mem_oddSquarefreeDivisors_bounds hm).1
    omega
  have hdpos : 0 < d := by
    by_contra hn
    have hdz : d = 0 := by omega
    rw [hdz, zero_dvd_iff] at hd
    omega
  have hdz : d ≤ z := (Nat.le_of_dvd hmpos hd).trans
    (mem_oddSquarefreeDivisors_bounds hm).2
  have hodd : d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · have h2 : 2 ∣ m := (Nat.dvd_of_mod_eq_zero h).trans hd
      have hh := Nat.mod_eq_zero_of_dvd h2
      have hmOdd := hm'.2.1
      omega
    · exact h
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hdpos, hdz⟩, hodd,
      Squarefree.squarefree_of_dvd hd hm'.2.2⟩

/-- The Mobius divisor sum, obtained from the existing inversion theorem. -/
theorem real_moebius_divisor_sum (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      (if n = 1 then 1 else 0) := by
  classical
  have hbase : ∀ k : ℕ, 0 < k →
      (∑ i ∈ k.divisors, if i = 1 then (1 : ℝ) else 0) = 1 := by
    intro k hk
    rw [Finset.sum_eq_single 1]
    · simp
    · intro i hi hne
      simp [hne]
    · intro hnot
      exact (hnot (Nat.one_mem_divisors.mpr hk.ne')).elim
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun i : ℕ => if i = 1 then (1 : ℝ) else 0)
    (g := fun _ : ℕ => (1 : ℝ))).mp hbase n hn
  rw [Nat.sum_divisorsAntidiagonal] at h
  simpa only [mul_one] using h

/-- Inversion on the literal interval of the divisor poset.
The upper cutoff is harmless because the support is divisor-closed. -/
theorem sieve_moebius_interval (z r m : ℕ)
    (hr : r ∈ oddSquarefreeDivisors z)
    (hm : m ∈ oddSquarefreeDivisors z) :
    (∑ d ∈ (oddSquarefreeDivisors z).filter
        (fun d => r ∣ d ∧ d ∣ m), (ArithmeticFunction.moebius (m/d) : ℝ)) =
      (if r = m then 1 else 0) := by
  classical
  have hrp : 0 < r := (mem_oddSquarefreeDivisors_bounds hr).1
  have hmp : 0 < m := (mem_oddSquarefreeDivisors_bounds hm).1
  by_cases h : r ∣ m
  · let k := m/r
    have hmk : r*k = m := by
      dsimp [k]
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel h
    have hkp : 0 < k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hmk
      omega
    have hbij :
        (∑ a ∈ k.divisors, (ArithmeticFunction.moebius (k/a) : ℝ)) =
          ∑ d ∈ (oddSquarefreeDivisors z).filter
            (fun d => r ∣ d ∧ d ∣ m), (ArithmeticFunction.moebius (m/d) : ℝ) := by
      apply Finset.sum_bij (fun a _ => r*a)
      · intro a ha
        have had : r*a ∣ m := by
          obtain ⟨b,hb⟩ := Nat.dvd_of_mem_divisors ha
          refine ⟨b,?_⟩
          rw [← hmk,hb]
          ring
        exact Finset.mem_filter.mpr
          ⟨oddSquarefreeDivisors_downward hm had, ⟨a,rfl⟩,had⟩
      · intro a ha b hb he
        exact Nat.eq_of_mul_eq_mul_left hrp he
      · intro d hd
        have hd' := Finset.mem_filter.mp hd
        obtain ⟨a,ha⟩ := hd'.2.1
        obtain ⟨b,hb⟩ := hd'.2.2
        have hk : k = a*b := by
          apply Nat.eq_of_mul_eq_mul_left hrp
          calc
            r*k = m := hmk
            _ = d*b := hb
            _ = r*(a*b) := by rw [ha]; ring
        refine ⟨a,Nat.mem_divisors.mpr ⟨⟨b,hk⟩,hkp.ne'⟩,ha.symm⟩
      · intro a ha
        rw [← Nat.div_div_eq_div_mul]
        rfl
    rw [← hbij,Nat.sum_div_divisors,real_moebius_divisor_sum k hkp]
    have he : k = 1 ↔ r = m := by
      constructor
      · intro hk
        simpa [hk] using hmk
      · intro he
        apply Nat.eq_of_mul_eq_mul_left hrp
        rw [mul_one,hmk,he]
    simp only [he]
  · have hne : r ≠ m := fun he => h (he ▸ dvd_rfl)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro d hd
    exact (h ((Finset.mem_filter.mp hd).2.1.trans
      (Finset.mem_filter.mp hd).2.2)).elim

/-- The prescribed diagonal coordinates of the explicit sieve weights. -/
def sieveDualCoordinate (z r : ℕ) : ℝ :=
  (ArithmeticFunction.moebius r : ℝ) * (r : ℝ)⁻¹ / oddSquarefreeHarmonic z

theorem sieve_weight_div_eq (z d : ℕ)
    (hd : d ∈ oddSquarefreeDivisors z) (hz : 1 ≤ z) :
    oddSquarefreeWeight z d / (d : ℝ) =
      ∑ m ∈ oddSquarefreeDivisors z, if d ∣ m then
        (ArithmeticFunction.moebius (m/d) : ℝ)*sieveDualCoordinate z m else 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (mem_oddSquarefreeDivisors_bounds hd).1)
  have hg := oddSquarefreeHarmonic_pos z hz
  calc
    _ = sieveNumerator z d / oddSquarefreeHarmonic z := by
      unfold oddSquarefreeWeight
      field_simp [hd0,hg.ne'] <;> ring
    _ = _ := by
      unfold sieveNumerator
      rw [div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases h : d ∣ m <;> simp only [h,if_true,if_false,sieveDualCoordinate]
      · ring
      · simp

/-- Exact triangular inverse: summing w_d/d over multiples recovers y_r. -/
theorem sieve_dual_readout (z r : ℕ)
    (hz : 1 ≤ z) (hr : r ∈ oddSquarefreeDivisors z) :
    (∑ d ∈ oddSquarefreeDivisors z, if r ∣ d then
      oddSquarefreeWeight z d/(d : ℝ) else 0) = sieveDualCoordinate z r := by
  classical
  let D := oddSquarefreeDivisors z
  let y := sieveDualCoordinate z
  calc
    _ = ∑ d ∈ D, ∑ m ∈ D,
        if r ∣ d ∧ d ∣ m then (ArithmeticFunction.moebius (m/d) : ℝ)*y m else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : r ∣ d
      · rw [if_pos h,sieve_weight_div_eq z d hd hz]
        apply Finset.sum_congr rfl
        intro m hm
        simp [h,y]
      · simp [h]
    _ = ∑ m ∈ D, ∑ d ∈ D,
        if r ∣ d ∧ d ∣ m then (ArithmeticFunction.moebius (m/d) : ℝ)*y m else 0 :=
      Finset.sum_comm
    _ = ∑ m ∈ D, (if r=m then (1 : ℝ) else 0)*y m := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [← Finset.sum_filter,← Finset.sum_mul]
      rw [sieve_moebius_interval z r m hr hm]
    _ = _ := by
      rw [Finset.sum_eq_single r]
      · simp [y]
      · intro m hm hne
        simp [Ne.symm hne]
      · intro hnot
        exact (hnot hr).elim

/-- Totient expansion of the gcd on the selected support. -/
theorem sieve_gcd_totient_sum (z d e : ℕ)
    (hd : d ∈ oddSquarefreeDivisors z)
    (he : e ∈ oddSquarefreeDivisors z) :
    (∑ r ∈ oddSquarefreeDivisors z, if r ∣ d ∧ r ∣ e then
        (Nat.totient r : ℝ) else 0) = (Nat.gcd d e : ℝ) := by
  classical
  have hdpos : 0 < d := (mem_oddSquarefreeDivisors_bounds hd).1
  have hgpos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hdpos
  have hset : (oddSquarefreeDivisors z).filter (fun r => r ∣ d ∧ r ∣ e) =
      (Nat.gcd d e).divisors := by
    ext r
    constructor
    · intro hr
      have h := Finset.mem_filter.mp hr
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h.2.1 h.2.2,hgpos.ne'⟩
    · intro hr
      have h := Nat.dvd_of_mem_divisors hr
      have hrd := h.trans (Nat.gcd_dvd_left d e)
      have hre := h.trans (Nat.gcd_dvd_right d e)
      exact Finset.mem_filter.mpr ⟨oddSquarefreeDivisors_downward hd hrd,hrd,hre⟩
  rw [← Finset.sum_filter,hset]
  exact_mod_cast (Nat.sum_totient (Nat.gcd d e))

/-- The finite lcm energy is precisely a weighted sum of squares. -/
theorem oddSquarefree_energy_diagonal (z : ℕ) (w : ℕ → ℝ) :
    finiteSieveEnergy (oddSquarefreeDivisors z) w =
      ∑ r ∈ oddSquarefreeDivisors z, (Nat.totient r : ℝ) *
        (∑ d ∈ oddSquarefreeDivisors z, if r ∣ d then w d/(d : ℝ) else 0)^2 := by
  classical
  let D := oddSquarefreeDivisors z
  let a : ℕ → ℕ → ℝ := fun r d => if r ∣ d then w d/(d : ℝ) else 0
  change (∑ d ∈ D, ∑ e ∈ D, w d*w e/(Nat.lcm d e : ℝ)) =
    ∑ r ∈ D, (Nat.totient r : ℝ)*(∑ d ∈ D,a r d)^2
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ D,
        (Nat.totient r : ℝ)*a r d*a r e := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hd0 : (d : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (mem_oddSquarefreeDivisors_bounds hd).1)
      have he0 : (e : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (mem_oddSquarefreeDivisors_bounds he).1)
      have hmul : (Nat.gcd d e : ℝ)*(Nat.lcm d e : ℝ) = (d : ℝ)*(e : ℝ) := by
        exact_mod_cast (Nat.gcd_mul_lcm d e)
      have hl0 : (Nat.lcm d e : ℝ) ≠ 0 := by
        intro h
        rw [h,mul_zero] at hmul
        exact (mul_ne_zero hd0 he0) hmul.symm
      have hrec : (Nat.lcm d e : ℝ)⁻¹ =
          (Nat.gcd d e : ℝ)/((d : ℝ)*(e : ℝ)) := by
        apply (eq_div_iff (mul_ne_zero hd0 he0)).mpr
        rw [← hmul]
        field_simp [hl0] <;> ring
      calc
        _ = (Nat.gcd d e : ℝ)*(w d/(d : ℝ))*(w e/(e : ℝ)) := by
          rw [div_eq_mul_inv (w d*w e),hrec]
          field_simp [hd0,he0] <;> ring
        _ = (∑ r ∈ D, if r ∣ d ∧ r ∣ e then (Nat.totient r : ℝ) else 0) *
            (w d/(d : ℝ))*(w e/(e : ℝ)) := by
          rw [sieve_gcd_totient_sum z d e hd he]
        _ = _ := by
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro r hr
          by_cases h₁ : r ∣ d <;> by_cases h₂ : r ∣ e <;> simp [a,h₁,h₂]
    _ = ∑ r ∈ D, ∑ d ∈ D, ∑ e ∈ D,
        (Nat.totient r : ℝ)*a r d*a r e := by
      rw [show (∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ D, (Nat.totient r : ℝ)*a r d*a r e) =
          ∑ d ∈ D, ∑ r ∈ D, ∑ e ∈ D, (Nat.totient r : ℝ)*a r d*a r e from
          Finset.sum_congr rfl (fun d _ => Finset.sum_comm)]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      ring

/-- The concrete previously specified sieve weights meet the energy bound.
No unproved energy premise is used by this declaration. -/
theorem native_oddSquarefree_energy (z : ℕ) (hz : 1 ≤ z) :
    finiteSieveEnergy (oddSquarefreeDivisors z) (oddSquarefreeWeight z) ≤
      (oddSquarefreeHarmonic z)⁻¹ := by
  classical
  let G := oddSquarefreeHarmonic z
  have hG : 0 < G := oddSquarefreeHarmonic_pos z hz
  rw [oddSquarefree_energy_diagonal]
  calc
    _ = ∑ r ∈ oddSquarefreeDivisors z, (Nat.totient r : ℝ)*sieveDualCoordinate z r^2 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [sieve_dual_readout z r hz hr]
    _ ≤ ∑ r ∈ oddSquarefreeDivisors z, (r : ℝ)⁻¹/G^2 := by
      apply Finset.sum_le_sum
      intro r hr
      have hr0 : (r : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (mem_oddSquarefreeDivisors_bounds hr).1)
      have hsq : (ArithmeticFunction.moebius r : ℝ)^2 = 1 := by
        exact_mod_cast (ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (Finset.mem_filter.mp hr).2.2)
      have hphi : (Nat.totient r : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast Nat.totient_le r
      calc
        _ ≤ (r : ℝ)*sieveDualCoordinate z r^2 :=
          mul_le_mul_of_nonneg_right hphi (sq_nonneg _)
        _ = _ := by
          unfold sieveDualCoordinate
          rw [div_pow,mul_pow,hsq,one_mul]
          change (r : ℝ)*(((r : ℝ)⁻¹)^2/G^2) = _
          field_simp [hr0,hG.ne'] <;> ring
    _ = _ := by
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      change G*(G^2)⁻¹ = G⁻¹
      field_simp [hG.ne'] <;> ring

/-- The finite square-budget receiver now needs only the CRT row estimate.
This is still a source candidate, not a native work pass. -/
theorem dyadicClassCount_le_energy_closed_budget (X t r z : ℕ) (hz : 1≤z)
    (hrow : ∀ d ∈ oddSquarefreeDivisors z, ∀ e ∈ oddSquarefreeDivisors z,
      |sieveRowCount (dyadicProgression X t r) d e -
        ((X : ℝ)/(2 : ℝ)^t)/(Nat.lcm d e : ℝ)| ≤ 1) :
    (dyadicClassCount X t r : ℝ) ≤
      (z : ℝ)+((X : ℝ)/(2 : ℝ)^t)*(oddSquarefreeHarmonic z)⁻¹+(z : ℝ)^4 :=
  dyadicClassCount_le_square_budget X t r z hz hrow (native_oddSquarefree_energy z hz)

end AttackOnCollatz
