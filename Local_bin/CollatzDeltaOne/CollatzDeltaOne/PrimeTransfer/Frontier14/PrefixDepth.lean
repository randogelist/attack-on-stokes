import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixRange

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Clear the denominators before filtering any candidate. -/
def Within (u : ℕ) (w : List ℕ) : Prop :=
  marks w ≤ 6881 ∧ (2:ℕ)^w.length ≤ 2^u * 3^(20410+marks w) ∧
  (3:ℕ)^(20410+marks w) ≤ 2^(55+w.length)

instance (u : ℕ) (w : List ℕ) : Decidable (Within u w) := by
  unfold Within
  infer_instance

theorem limits_iff (u : ℕ) (w : List ℕ) : Limits u w ↔ Within u w := by
  have hoff : 1 ≤ 2^u * 3^20410 * weight w ↔
      (2:ℕ)^w.length ≤ 2^u * 3^(20410+marks w) := by
    rw [weight, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, mul_assoc,
        ← pow_add]
    norm_cast
  have hcap : 3^20410 * weight w ≤ 2^55 ↔
      (3:ℕ)^(20410+marks w) ≤ 2^(55+w.length) := by
    rw [weight, ← mul_div_assoc, div_le_iff₀ (by positivity), ← pow_add, ← pow_add]
    norm_cast
  exact ⟨fun h => ⟨h.count,hoff.mp h.lo,hcap.mp h.hi⟩,
    fun h => ⟨h.1,hoff.mpr h.2.1,hcap.mpr h.2.2⟩⟩

/-- For fixed k only the binary exponent of one odd power is needed. -/
def level (k : ℕ) := Nat.log 2 (3^(20410+k))

theorem bracket (k : ℕ) :
    2^level k < 3^(20410+k) ∧ 3^(20410+k) < 2^(level k+1) := by
  refine ⟨?_,Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩
  have hn : 0 < 3^(20410+k) := by positivity
  have hl : 2^level k ≤ 3^(20410+k) := Nat.pow_log_le_self _ hn.ne'
  apply lt_of_le_of_ne hl
  intro he
  have hp : 1 ≤ level k := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    exact (by decide : (2:ℕ)^1 ≤ 3^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : 2 ∣ 3^(20410+k) := by
    rw [← he]
    exact dvd_pow_self 2 (by omega : level k ≠ 0)
  have oddPower (m : ℕ) : 3^m % 2 = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ]; omega
  have hc := Nat.mod_eq_zero_of_dvd hd
  rw [oddPower] at hc
  exact (by decide : (1:ℕ) ≠ 0) hc

/- Block decompositions avoid normalizing the full 3^27291. -/
set_option exponentiation.threshold 1100 in
private theorem extremes : (2:ℕ)^32349 ≤ 3^20410 ∧ (3:ℕ)^27291 < 2^43256 := by
  constructor
  · have a : (2:ℕ)^1054 ≤ 3^665 := by norm_num
    have b : (2:ℕ)^729 ≤ 3^460 := by norm_num
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left a 30) b
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h
    exact h
  · have a : (3:ℕ)^306 ≤ 2^485 := by norm_num
    have b : (3:ℕ)^57 < 2^91 := by norm_num
    have h := (Nat.mul_le_mul_right ((3:ℕ)^57) (Nat.pow_le_pow_left a 89)).trans_lt
      (Nat.mul_lt_mul_of_pos_left b (by positivity))
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h
    exact h

theorem level_min (k : ℕ) : 32349 ≤ level k :=
  Nat.le_log_of_pow_le (by decide : 1 < 2)
    (extremes.1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))

theorem level_max {k : ℕ} (hk : k ≤ 6881) : level k ≤ 43255 := by
  by_contra! h
  have u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 43256 ≤ level k by omega)
  have v := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 20410+k ≤ 27291 by omega)
  exact extremes.2.not_ge ((u.trans (bracket k).1.le).trans v)

def depths (u k : ℕ) := Icc (level k - 54) (level k + u)

theorem depth_count (u k : ℕ) : (depths u k).card = u+55 := by
  have := level_min k
  rw [depths, Nat.card_Icc]
  omega

theorem within_depths (u : ℕ) (w : List ℕ) :
    Within u w ↔ marks w ≤ 6881 ∧ w.length ∈ depths u (marks w) := by
  have h := bracket (marks w)
  rw [Within, depths, mem_Icc]
  constructor
  · rintro ⟨hm,hl,hr⟩
    refine ⟨hm,?_,?_⟩
    · by_contra! e
      exact h.1.not_ge (hr.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    · by_contra! e
      have hh := hl.trans_lt (Nat.mul_lt_mul_of_pos_left h.2 (Nat.two_pow_pos u))
      rw [← pow_add] at hh
      exact hh.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  · rintro ⟨hm,hl,hr⟩
    refine ⟨hm,?_,?_⟩
    · have hq := Nat.mul_le_mul_left (2^u) h.1.le
      rw [← pow_add] at hq
      exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hq
    · exact h.2.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem coarse {u : ℕ} {w : List ℕ} (h : Within u w) :
    32295 ≤ w.length ∧ w.length ≤ 43255+u := by
  obtain ⟨hm,hd⟩ := (within_depths u w).mp h
  rw [depths,mem_Icc] at hd
  have hmax := level_max hm
  have hmin := level_min (marks w)
  omega

end CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
end
