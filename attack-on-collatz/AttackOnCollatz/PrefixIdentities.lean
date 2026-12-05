import AttackOnCollatz.Inputs

set_option autoImplicit false
set_option maxRecDepth 100000
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-!
Native source port of AffinePrefix.lean, ParityBinomial.lean and
HeavyPrefixCount.lean from COLLAtZ_HEAVY_PREFIX_COUNT_LEAN_v0_5_0.
The local step, iterate and oddCount definitions are literal shortcut versions.
No previous binary or audit is inherited by this port.
-/

theorem step_two_mul_add_even (a r : ℕ) (h : r % 2 = 0) :
    step (2 * a + r) = a + step r := by
  unfold step
  have hsum : (2 * a + r) % 2 = 0 := by omega
  rw [if_pos hsum, if_pos h]
  omega

theorem step_two_mul_add_odd (a r : ℕ) (h : r % 2 = 1) :
    step (2 * a + r) = 3 * a + step r := by
  unfold step
  have hsum : ¬ (2 * a + r) % 2 = 0 := by omega
  have hr : ¬ r % 2 = 0 := by omega
  rw [if_neg hsum, if_neg hr]
  omega

theorem step_pow_succ_add_even (m u r : ℕ) (h : r % 2 = 0) :
    step (2 ^ (m + 1) * u + r) = 2 ^ m * u + step r := by
  simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    (step_two_mul_add_even (2 ^ m * u) r h)

theorem step_pow_succ_add_odd (m u r : ℕ) (h : r % 2 = 1) :
    step (2 ^ (m + 1) * u + r) = 2 ^ m * (3 * u) + step r := by
  simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
    (step_two_mul_add_odd (2 ^ m * u) r h)

theorem shortcut_affine_prefix :
    ∀ m u r : ℕ,
      iterate m (2 ^ m * u + r) =
        3 ^ (oddCount m r) * u + iterate m r := by
  intro m
  induction m with
  | zero =>
      intro u r
      simp [iterate, oddCount]
  | succ m ih =>
      intro u r
      by_cases h0 : r % 2 = 0
      · have hnot1 : ¬ r % 2 = 1 := by omega
        calc
          iterate (m + 1) (2 ^ (m + 1) * u + r)
              = iterate m (step (2 ^ (m + 1) * u + r)) := rfl
          _ = iterate m (2 ^ m * u + step r) := by
                rw [step_pow_succ_add_even m u r h0]
          _ = 3 ^ (oddCount m (step r)) * u + iterate m (step r) := ih u (step r)
          _ = 3 ^ (oddCount (m + 1) r) * u + iterate (m + 1) r := by
                simp only [oddCount, if_neg hnot1, Nat.zero_add, iterate]
      · have h1 : r % 2 = 1 := by omega
        calc
          iterate (m + 1) (2 ^ (m + 1) * u + r)
              = iterate m (step (2 ^ (m + 1) * u + r)) := rfl
          _ = iterate m (2 ^ m * (3 * u) + step r) := by
                rw [step_pow_succ_add_odd m u r h1]
          _ = 3 ^ (oddCount m (step r)) * (3 * u) + iterate m (step r) :=
                ih (3 * u) (step r)
          _ = 3 ^ (oddCount (m + 1) r) * u + iterate (m + 1) r := by
                simp only [oddCount, if_pos h1, iterate]
                rw [show 1 + oddCount m (step r) = oddCount m (step r) + 1 by omega]
                rw [pow_succ]
                ring

theorem two_mul_step_even (n : ℕ) (h : n % 2 = 0) :
    2 * step n = n := by
  unfold step
  rw [if_pos h]
  omega

theorem two_mul_step_odd (n : ℕ) (h : n % 2 = 1) :
    2 * step n = 3 * n + 1 := by
  unfold step
  have hne : ¬ n % 2 = 0 := by omega
  rw [if_neg hne]
  omega

theorem modEq_of_two_mul {a b m : ℕ}
    (h : 2 * a ≡ 2 * b [MOD 2 * m]) : a ≡ b [MOD m] := by
  have h1 : 2 * a % (2 * m) = 2 * b % (2 * m) := h
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1

theorem parity_of_modEq (k : ℕ) :
    ∀ n m, n ≡ m [MOD 2 ^ k] → ∀ t, t < k →
      iterate t n % 2 = iterate t m % 2 := by
  induction k with
  | zero => intro n m h t ht; omega
  | succ k ih =>
      intro n m h t ht
      have hpar : n % 2 = m % 2 := by
        have hdvd : (2 : ℕ) ∣ 2 ^ (k + 1) := ⟨2 ^ k, by ring⟩
        exact Nat.ModEq.of_dvd hdvd h
      rcases t with _ | t'
      · exact hpar
      · have hstep : step n ≡ step m [MOD 2 ^ k] := by
          have hsplit : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
          rcases Nat.mod_two_eq_zero_or_one n with hp | hp
          · have hmp : m % 2 = 0 := by omega
            apply modEq_of_two_mul
            rw [two_mul_step_even n hp, two_mul_step_even m hmp, ← hsplit]
            exact h
          · have hmp : m % 2 = 1 := by omega
            apply modEq_of_two_mul
            rw [two_mul_step_odd n hp, two_mul_step_odd m hmp, ← hsplit]
            exact (h.mul_left 3).add_right 1
        exact ih (step n) (step m) hstep t' (by omega)

theorem modEq_of_parity (k : ℕ) :
    ∀ n m, (∀ t, t < k → iterate t n % 2 = iterate t m % 2) →
      n ≡ m [MOD 2 ^ k] := by
  induction k with
  | zero =>
      intro n m h
      simpa using (Nat.modEq_one : n ≡ m [MOD 1])
  | succ k ih =>
      intro n m hv
      have hpar : n % 2 = m % 2 := hv 0 (by omega)
      have hrec : step n ≡ step m [MOD 2 ^ k] :=
        ih (step n) (step m) (fun t ht => hv (t + 1) (by omega))
      have hdouble : 2 * step n ≡ 2 * step m [MOD 2 ^ (k + 1)] := by
        have h2 := Nat.ModEq.mul_left' (c := 2) hrec
        have hsplit : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
        rwa [hsplit] at h2
      rcases Nat.mod_two_eq_zero_or_one n with hp | hp
      · have hmp : m % 2 = 0 := by omega
        rwa [two_mul_step_even n hp, two_mul_step_even m hmp] at hdouble
      · have hmp : m % 2 = 1 := by omega
        rw [two_mul_step_odd n hp, two_mul_step_odd m hmp] at hdouble
        have h3 : 3 * n ≡ 3 * m [MOD 2 ^ (k + 1)] :=
          Nat.ModEq.add_right_cancel' 1 hdouble
        have hco : Nat.Coprime (2 ^ (k + 1)) 3 :=
          Nat.Coprime.pow_left (k + 1) (by norm_num)
        exact Nat.ModEq.cancel_left_of_coprime hco h3

theorem oddCount_eq_sum (k : ℕ) :
    ∀ n, oddCount k n = ∑ t ∈ Finset.range k, iterate t n % 2 := by
  induction k with
  | zero => intro n; simp [oddCount]
  | succ k ih =>
      intro n
      rw [Finset.sum_range_succ']
      have hshift :
          (∑ t ∈ Finset.range k, iterate (t + 1) n % 2) =
            ∑ t ∈ Finset.range k, iterate t (step n) % 2 :=
        Finset.sum_congr rfl (fun t ht => rfl)
      rw [hshift, ← ih (step n)]
      rcases Nat.mod_two_eq_zero_or_one n with hp | hp
      · simp [oddCount, hp, iterate]
      · simp [oddCount, hp, iterate, Nat.add_comm]

def parities (k n : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun t => iterate t n % 2 = 1

theorem oddCount_eq_card (k n : ℕ) :
    oddCount k n = (parities k n).card := by
  unfold parities
  rw [oddCount_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rcases Nat.mod_two_eq_zero_or_one (iterate t n) with h | h <;> simp [h]

theorem parities_inj (k : ℕ) {r s : ℕ}
    (hr : r < 2 ^ k) (hs : s < 2 ^ k) (h : parities k r = parities k s) : r = s := by
  have hpv : ∀ t, t < k → iterate t r % 2 = iterate t s % 2 := by
    intro t ht
    have hmem : (t ∈ parities k r) ↔ (t ∈ parities k s) := by rw [h]
    simp only [parities, Finset.mem_filter, Finset.mem_range] at hmem
    rcases Nat.mod_two_eq_zero_or_one (iterate t r) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (iterate t s) with h2 | h2 <;> omega
  have hmod : r % 2 ^ k = s % 2 ^ k := modEq_of_parity k r s hpv
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hmod

theorem parity_pattern_realized (k : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range k) : ∃ r < 2 ^ k, parities k r = S := by
  have hsurj := Finset.surj_on_of_inj_on_of_card_le
    (s := Finset.range (2 ^ k))
    (t := (Finset.range k).powerset)
    (f := fun r _ => parities k r)
    (hf := fun r _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    (hinj := fun r s hr hs h =>
      parities_inj k (Finset.mem_range.mp hr) (Finset.mem_range.mp hs) h)
    (hst := by rw [Finset.card_powerset, Finset.card_range, Finset.card_range])
  obtain ⟨r, hr, hpr⟩ := hsurj S (Finset.mem_powerset.mpr hS)
  exact ⟨r, Finset.mem_range.mp hr, hpr.symm⟩

theorem card_oddCount (k j : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun r => oddCount k r = j)).card =
      Nat.choose k j := by
  have hcard : ((Finset.range k).powersetCard j).card = Nat.choose k j := by
    rw [Finset.card_powersetCard, Finset.card_range]
  rw [← hcard]
  apply Finset.card_bij (fun r _ => parities k r)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [← oddCount_eq_card]
    exact hr.2
  · intro r hr s hs h
    simp only [Finset.mem_filter, Finset.mem_range] at hr hs
    exact parities_inj k hr.1 hs.1 h
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨r, hr, hpr⟩ := parity_pattern_realized k S hS.1
    refine ⟨r, ?_, hpr⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hr, ?_⟩
    rw [oddCount_eq_card, hpr]
    exact hS.2

theorem oddCount_modEq (k : ℕ) {n m : ℕ}
    (h : n ≡ m [MOD 2 ^ k]) : oddCount k n = oddCount k m := by
  rw [oddCount_eq_sum, oddCount_eq_sum]
  exact Finset.sum_congr rfl
    (fun t ht => parity_of_modEq k n m h t (Finset.mem_range.mp ht))

theorem oddCount_le_depth (m r : ℕ) : oddCount m r ≤ m := by
  rw [oddCount_eq_card]
  have hs : parities m r ⊆ Finset.range m := by
    unfold parities
    exact Finset.filter_subset (fun t : ℕ => iterate t r % 2 = 1) (Finset.range m)
  simpa only [Finset.card_range] using Finset.card_le_card hs

theorem weighted_oddCount_sum (m : ℕ) :
    (∑ r ∈ Finset.range (2 ^ m), 2 ^ oddCount m r) = 3 ^ m := by
  have hmaps : ∀ r ∈ Finset.range (2 ^ m), oddCount m r ∈ Finset.range (m + 1) := by
    intro r hr
    simp only [Finset.mem_range]
    exact Nat.lt_succ_iff.mpr (oddCount_le_depth m r)
  have hfiber :
      (∑ j ∈ Finset.range (m + 1),
          ∑ r ∈ Finset.range (2 ^ m) with oddCount m r = j, 2 ^ j) =
        ∑ r ∈ Finset.range (2 ^ m), 2 ^ oddCount m r :=
    Finset.sum_fiberwise_of_maps_to' hmaps (fun j => 2 ^ j)
  rw [← hfiber]
  have hhist :
      (∑ j ∈ Finset.range (m + 1),
          ∑ r ∈ Finset.range (2 ^ m) with oddCount m r = j, 2 ^ j) =
        ∑ j ∈ Finset.range (m + 1), Nat.choose m j * 2 ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hc := card_oddCount m j
    have hconst :
        (∑ r ∈ (Finset.range (2 ^ m)).filter (fun r => oddCount m r = j), 2 ^ j) =
          ((Finset.range (2 ^ m)).filter (fun r => oddCount m r = j)).card * 2 ^ j := by
      apply Finset.sum_const_nat
      intro x hx
      rfl
    simpa [hconst, hc]
  rw [hhist]
  have hbin := add_pow (2 : ℕ) 1 m
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hbin.symm

/-- All starts, including zero; no probabilistic assumption. -/
theorem iterate_lower (t n : ℕ) : n ≤ 2 ^ t * iterate t n := by
  induction t generalizing n with
  | zero => simp [iterate]
  | succ t ih =>
      have hstep : n ≤ 2 * step n := by
        unfold step
        split <;> omega
      calc
        n ≤ 2 * step n := hstep
        _ ≤ 2 * (2 ^ t * iterate t (step n)) := Nat.mul_le_mul_left 2 (ih (step n))
        _ = 2 ^ (t + 1) * iterate (t + 1) n := by
          simp only [pow_succ, iterate]
          ring

theorem iterate_upper (t n : ℕ) :
    2 ^ t * iterate t n ≤ 3 ^ (oddCount t n) * (n + 2 ^ t) := by
  induction t generalizing n with
  | zero => simp [iterate, oddCount]
  | succ t ih =>
      have hh := Nat.mul_le_mul_left 2 (ih (step n))
      have hleft : 2 ^ (t + 1) * iterate (t + 1) n =
          2 * (2 ^ t * iterate t (step n)) := by
        simp only [pow_succ, iterate]
        ring
      rw [hleft]
      apply hh.trans
      by_cases he : n % 2 = 0
      · have hn : ¬ n % 2 = 1 := by omega
        simp only [oddCount, if_neg hn, Nat.zero_add, pow_succ]
        calc
          2 * (3 ^ oddCount t (step n) * (step n + 2 ^ t)) =
              3 ^ oddCount t (step n) * (2 * step n + 2 ^ t * 2) := by ring
          _ = 3 ^ oddCount t (step n) * (n + 2 ^ t * 2) := by
            rw [two_mul_step_even n he]
          _ ≤ _ := le_rfl
      · have ho : n % 2 = 1 := by omega
        simp only [oddCount, if_pos ho]
        rw [show 1 + oddCount t (step n) = oddCount t (step n) + 1 by omega]
        simp only [pow_succ]
        calc
          2 * (3 ^ oddCount t (step n) * (step n + 2 ^ t)) =
              3 ^ oddCount t (step n) * (2 * step n + 2 ^ t * 2) := by ring
          _ = 3 ^ oddCount t (step n) * (3 * n + 1 + 2 ^ t * 2) := by
            rw [two_mul_step_odd n ho]
          _ ≤ 3 ^ oddCount t (step n) * (3 * (n + 2 ^ t * 2)) := by
            apply Nat.mul_le_mul_left
            have hp : 0 < (2 : ℕ) ^ t := by positivity
            omega
          _ = _ := by ring

/-- Ten-step Markov counting bound using the exact parity moment. -/
theorem heavyResidues_weighted_card (j : ℕ) :
    (heavyResidues j).card * 2 ^ (6 * j + 1) ≤ 3 ^ (10 * j) := by
  have hlower : (heavyResidues j).card * 2 ^ (6 * j + 1) ≤
      ∑ r ∈ heavyResidues j, 2 ^ oddCount (10 * j) r := by
    have hc : (heavyResidues j).card * 2 ^ (6 * j + 1) =
        ∑ r ∈ heavyResidues j, 2 ^ (6 * j + 1) := by
      symm
      exact Finset.sum_const_nat (fun _ _ => rfl)
    rw [hc]
    apply Finset.sum_le_sum
    intro r hr
    have hq : 6 * j < oddCount (10 * j) r := (Finset.mem_filter.mp hr).2
    exact Nat.pow_le_pow_of_le (by omega) (by omega)
  calc
    _ ≤ ∑ r ∈ heavyResidues j, 2 ^ oddCount (10 * j) r := hlower
    _ ≤ ∑ r ∈ Finset.range (2 ^ (10 * j)), 2 ^ oddCount (10 * j) r :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := weighted_oddCount_sum (10 * j)

/-- No prefix premise is needed after this exact source port. -/
theorem native_prefix_input : PrefixInput where
  affine := shortcut_affine_prefix
  oddCount_periodic := fun t n m h => oddCount_modEq t h
  weighted_moment := weighted_oddCount_sum
  lower := iterate_lower
  upper := iterate_upper

end AttackOnCollatz
