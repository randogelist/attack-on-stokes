import AttackOnCollatz.DynamicsClosure

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- At a fixed time j, translating both starts by a multiple of 2^j
preserves the *balanced* merging event, not arbitrary orbit merging. -/
theorem balancedAt_add_multiple (j d u r : ℕ) :
    (iterate j (2^j * u + r) = iterate j (2^j * u + r + d) ∧
      oddCount j (2^j * u + r) = oddCount j (2^j * u + r + d)) ↔
    (iterate j r = iterate j (r + d) ∧
      oddCount j r = oddCount j (r + d)) := by
  have hadd : 2^j * u + r + d = 2^j * u + (r + d) := by omega
  have hcount₁ : oddCount j (2^j * u + r) = oddCount j r :=
    oddCount_modEq j (Nat.modulus_mul_add : 2^j * u + r ≡ r [MOD 2^j])
  have hcount₂ : oddCount j (2^j * u + r + d) = oddCount j (r + d) := by
    rw [hadd]
    exact oddCount_modEq j
      (Nat.modulus_mul_add : 2^j * u + (r + d) ≡ r + d [MOD 2^j])
  have hiter₁ := shortcut_affine_prefix j u r
  have hiter₂ : iterate j (2^j * u + r + d) =
      3^(oddCount j (r+d)) * u + iterate j (r+d) := by
    rw [hadd]
    exact shortcut_affine_prefix j u (r+d)
  rw [hcount₁, hcount₂, hiter₁, hiter₂]
  constructor
  · rintro ⟨he, hc⟩
    rw [hc] at he
    exact ⟨Nat.add_left_cancel he, hc⟩
  · rintro ⟨he, hc⟩
    rw [hc, he]
    exact ⟨rfl, rfl⟩

/-- Lift the fixed-time event to existence of a balanced merge by time t. -/
theorem balancedMerge_add_pow (t d u r : ℕ) :
    balancedMerge t d (2^t * u + r) ↔ balancedMerge t d r := by
  have hlocal : ∀ j : ℕ, j ≤ t →
      (iterate j (2^t * u + r) = iterate j (2^t * u + r + d) ∧
        oddCount j (2^t * u + r) = oddCount j (2^t * u + r + d)) ↔
      (iterate j r = iterate j (r+d) ∧ oddCount j r = oddCount j (r+d)) := by
    intro j hj
    have hsplit : j + (t-j) = t := by omega
    have hpow : 2^j * (2^(t-j) * u) = 2^t * u := by
      rw [← Nat.mul_assoc, ← pow_add, hsplit]
    simpa only [hpow] using balancedAt_add_multiple j d (2^(t-j)*u) r
  constructor
  · rintro ⟨j, hj, he, hc⟩
    obtain ⟨he', hc'⟩ := (hlocal j hj).mp ⟨he, hc⟩
    exact ⟨j, hj, he', hc'⟩
  · rintro ⟨j, hj, he, hc⟩
    obtain ⟨he', hc'⟩ := (hlocal j hj).mpr ⟨he, hc⟩
    exact ⟨j, hj, he', hc'⟩

theorem balancedMerge_mod (t d n : ℕ) :
    balancedMerge t d n ↔ balancedMerge t d (n % 2^t) := by
  have h := balancedMerge_add_pow t d (n / 2^t) (n % 2^t)
  have he : 2^t * (n / 2^t) + n % 2^t = n := by
    rw [Nat.add_comm]
    exact Nat.mod_add_div n (2^t)
  rw [he] at h
  exact h

theorem native_balanced_residue_periodic (t d n : ℕ) :
    (¬ balancedMerge t d n ↔ n % (2^t) ∈ badCoalescenceResidues t d) := by
  classical
  have hr : n % (2^t) < 2^t := Nat.mod_lt _ (by positivity)
  rw [balancedMerge_mod t d n]
  simp [badCoalescenceResidues, hr]

/-- Only the quantitative 2026 estimate, with the exact local residue test.
No periodicity hypothesis is left in this input. -/
def BalancedCoalescenceEstimate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ t d : ℕ, 0 < t → 0 < d →
    ((badCoalescenceResidues t d).card : ℝ) / (2 : ℝ)^t ≤
      K * Real.sqrt ((1 + Real.log (2 + (d : ℝ))) / ((t : ℝ) + 1))

theorem coalescence2026_of_estimate (h : BalancedCoalescenceEstimate) :
    Coalescence2026 where
  periodic := fun t d n _ => native_balanced_residue_periodic t d n
  estimate := h

theorem shiftDisagreement_of_quantitative_coalescence
    (hScale : DynamicsScaleAbsorption)
    (hCoal : BalancedCoalescenceEstimate) (hSieve : PrimeResidueUpper)
    (hCount : PrimeCountLower) :
    ShiftDisagreementControl :=
  shiftDisagreement_of_scale hScale (coalescence2026_of_estimate hCoal)
    hSieve hCount

end AttackOnCollatz
