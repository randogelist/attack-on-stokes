import CollatzNaturalClock.Spine.Tail

namespace CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 800000

def fairTest (B k z : ℕ) : Prop :=
  0 < oddCount z (2*k) ∧ site z (2*k) % 3 ≠ 0 ∧
  ∀ i : ℕ, i ≤ 97*k/100 → 20 * tailOnes k i z ≤ 21*i + 20*B

noncomputable def fairWords (B k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (4^k)).filter (fairTest B k)

noncomputable def fairMass (B k v : ℕ) : ℕ :=
  ∑ z ∈ fairWords B k, if site z (2*k) % 3^(oddCount z (2*k)) =
    v % 3^(oddCount z (2*k)) then 3^(oddCount z (2*k)) else 0

/-- Each residue class of depth q has at least 3^(n-q) representatives
    among the first 3^n integers. Its mass compensates exactly for its depth. -/
private theorem fair_fiber (s n q : ℕ) (hq : q ≤ n) :
    3^n ≤ ∑ v ∈ Finset.range (3^n), if s % 3^q = v % 3^q then 3^q else 0 := by
  let a := (3 : ℕ)^q
  let b := (3 : ℕ)^(n-q)
  let F := (Finset.range (3^n)).filter (fun v => s % a = v % a)
  have ha : 0 < a := by unfold a; positivity
  have hp : a*b = 3^n := by
    unfold a b
    rw [← pow_add, Nat.add_sub_of_le hq]
  have hc : (Finset.range b).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun i => s % a + a*i) ?_ ?_
    · intro i hi
      have h : i < b := Finset.mem_range.mp hi
      change s % a + a*i ∈ (Finset.range (3^n)).filter (fun v => s % a = v % a)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · change s % a + a*i < 3^n
        rw [← hp]
        have h₁ := Nat.mul_le_mul_left a (show i + 1 ≤ b from h)
        rw [mul_add, mul_one] at h₁
        have h₂ := Nat.mod_lt s ha
        omega
      · change s % a = (s % a + a*i) % a
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt s ha)]
    · intro i _ j _ he
      change s % a + a*i = s % a + a*j at he
      exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel he)
  rw [Finset.card_range] at hc
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  change 3^n ≤ F.card * a
  calc
    _ = b*a := by rw [mul_comm b a, hp]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private theorem fair_zero {B k v : ℕ} (h : v % 3 = 0) : fairMass B k v = 0 := by
  classical
  unfold fairMass
  apply Finset.sum_eq_zero
  intro z hz
  rw [fairWords, Finset.mem_filter] at hz
  obtain ⟨hq, hu, _⟩ := hz.2
  apply if_neg
  intro he
  have hd : 3 ∣ 3^oddCount z (2*k) := by
    refine ⟨3^(oddCount z (2*k) - 1), ?_⟩
    rw [mul_comm (3 : ℕ) (3^(oddCount z (2*k) - 1)), ← pow_succ,
      Nat.sub_add_cancel (show 1 ≤ oddCount z (2*k) from hq)]
  have hc := congrArg (fun x : ℕ => x % 3) he
  simp only [Nat.mod_mod_of_dvd (site z (2*k)) hd, Nat.mod_mod_of_dvd v hd] at hc
  exact hu (hc.trans h)

/-- Averaging the weighted fair words yields a unit anchor. -/
theorem fair_anchor {B k C : ℕ} (h : 4^k ≤ C * (fairWords B k).card) :
    ∃ v : ℕ, v % 3 ≠ 0 ∧ 4^k ≤ C * fairMass B k v := by
  let D := (3 : ℕ)^(2*k)
  have hD : 0 < D := by unfold D; positivity
  have hs : (fairWords B k).card * D ≤ ∑ v ∈ Finset.range D, fairMass B k v := by
    unfold fairMass
    rw [Finset.sum_comm]
    calc
      _ = ∑ _z ∈ fairWords B k, D := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z _
        have hq : oddCount z (2*k) ≤ 2*k := by
          simpa only [show oddCount z 0 = 0 by rfl, zero_add, Nat.sub_zero] using
            odd_lip z (show 0 ≤ 2*k by omega)
        exact fair_fiber (site z (2*k)) (2*k) _ hq
  by_contra hn
  have hu (v : ℕ) : C * fairMass B k v < 4^k := by
    by_cases hv : v % 3 = 0
    · rw [fair_zero hv, mul_zero]
      positivity
    · exact lt_of_not_ge (fun hge => hn ⟨v, hv, hge⟩)
  have hlt : (∑ v ∈ Finset.range D, C * fairMass B k v) <
      ∑ _v ∈ Finset.range D, 4^k :=
    Finset.sum_lt_sum (fun v _ => (hu v).le) ⟨0, Finset.mem_range.mpr hD, hu 0⟩
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, Finset.card_range] at hlt
  refine (not_lt_of_ge ?_) hlt
  calc
    D * 4^k = 4^k * D := mul_comm _ _
    _ ≤ C * (fairWords B k).card * D := Nat.mul_le_mul_right _ h
    _ = C * ((fairWords B k).card * D) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hs

end CollatzNaturalClock.BX106
