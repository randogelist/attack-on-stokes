import McCranieP2Q2R.Spine.BX28
import Mathlib.Data.Finset.Sort

/-! BX29. Prove (73) by a divisibility identity for three terms of a progression.
The bounds in (72) are unconditional and are independent of the CX argument.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace McCranieP2Q2R

variable {p q a b c d : ℕ}

theorem E_gt_cube (h : Admissible p q) : p ^ 3 < E p q := by
  calc
    p ^ 3 = p * p ^ 2 := by ring
    _ ≤ p * q ^ 2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_left h.lt.le 2)
    _ < E p q := E_large p q

theorem candidate_modEq (ha : a ∈ candidates p q) (hb : b ∈ candidates p q) :
    Nat.ModEq (2 * E p q) a b := by
  have ha' := (mem_candidates.mp ha).2.2.2
  have hb' := (mem_candidates.mp hb).2.2.2
  exact Nat.ModEq.add_right_cancel' (E p q) (ha'.trans hb'.symm)

theorem candidate_coprime (h : Admissible p q) (hd : d ∈ candidates p q) :
    Nat.Coprime d (2 * E p q) := by
  have hp5 := h.five
  have hpq := h.lt
  have hp := h.hp.odd_of_ne_two (by omega)
  have hq := h.hq.odd_of_ne_two (by omega)
  have hs : Odd (S p q) :=
    ((hp.pow (n := 2)).add_odd hp).add_one.mul ((hq.pow (n := 2)).add_odd hq).add_one
  have hs' := Nat.odd_iff.mp hs
  have he : E p q + N p q = S p q := Nat.sub_add_cancel (N_le_S p q)
  have hm := (mem_candidates.mp hd).2.2.2.of_dvd (Nat.dvd_mul_right 2 (E p q))
  change (d + E p q) % 2 = N p q % 2 at hm
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have hc := coprime_E_of_split h (BX28 h hd).2.2.splitN
  exact (Nat.coprime_two_right.mpr ho).mul_right hc

/-- Cancel the cube of the common step after expanding the alternating product.
All expressions are natural numbers, so no truncated difference occurs. -/
theorem triple_dvd {T M u v : ℕ}
    (ha : a ∣ T) (hb : b ∣ T) (hc : c ∣ T)
    (ca : a.Coprime M) (cb : b.Coprime M) (cc : c.Coprime M)
    (hu : b = a + M * u) (hv : c = b + M * v) :
    a * b * c ∣ T * u * v * (u + v) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  obtain ⟨C, hC⟩ := hc
  have aux (x y z : ℕ) :
      a * b * c * (A * x + B * y + C * z) =
        T * (b * c * x + a * c * y + a * b * z) := by
    calc
      _ = (a * A) * (b * c * x) + (b * B) * (a * c * y) + (c * C) * (a * b * z) := by
        ring
      _ = _ := by
        rw [← hA, ← hB, ← hC]
        ring
  have he :
      M ^ 3 * (T * u * v * (u + v)) + a * b * c * (A * b + B * c + C * a) =
        a * b * c * (A * c + B * a + C * b) := by
    rw [aux b c a, aux c a b, hv, hu]
    ring
  have co := ((ca.mul_left cb).mul_left cc).pow_right 3
  apply co.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left
    (Nat.dvd_mul_right (a * b * c) (A * b + B * c + C * a))).mpr
  rw [he]
  exact ⟨_, rfl⟩

theorem triple_step_bound {T M : ℕ} (ht : 0 < T) (hpos : 0 < a)
    (hab : a < b) (hbc : b < c)
    (ha : a ∣ T) (hb : b ∣ T) (hc : c ∣ T)
    (ca : a.Coprime M) (cb : b.Coprime M) (cc : c.Coprime M)
    (mab : Nat.ModEq M a b) (mbc : Nat.ModEq M b c) :
    M ^ 3 * a < T * c := by
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add hab.le).mp mab
  obtain ⟨v, hv⟩ := (Nat.modEq_iff_exists_eq_add hbc.le).mp mbc
  have pu : 0 < u := by
    by_contra hn
    rw [show u = 0 by omega, mul_zero, add_zero] at hu
    omega
  have pv : 0 < v := by
    by_contra hn
    rw [show v = 0 by omega, mul_zero, add_zero] at hv
    omega
  have hd := triple_dvd ha hb hc ca cb cc hu hv
  have hl := Nat.le_of_dvd (by positivity : 0 < T * u * v * (u + v)) hd
  have cu : M * u < b := by omega
  have cv : M * v ≤ c := by omega
  have cuv : M * (u + v) ≤ c := by rw [mul_add]; omega
  have pc : 0 < c := by omega
  have hlt : M ^ 3 * a * (b * c) < T * c * (b * c) := by
    calc
      _ = M ^ 3 * (a * b * c) := by ring
      _ ≤ M ^ 3 * (T * u * v * (u + v)) := Nat.mul_le_mul_left _ hl
      _ = T * (M * u) * (M * v * (M * (u + v))) := by ring
      _ < T * b * (c * c) := Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left cu ht) (Nat.mul_le_mul cv cuv) (Nat.mul_pos pc pc)
      _ = _ := by ring
  by_contra hn
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_right (b * c) (Nat.le_of_not_gt hn))

/-- The size test on c alone implies E < N and hence H < 2 N². -/
theorem H_bound_of_mem (hc : c ∈ candidates p q) :
    H p q < 2 * N p q ^ 2 := by
  obtain ⟨hc0, _, hs, _⟩ := mem_candidates.mp hc
  have he : E p q + N p q = S p q := Nat.sub_add_cancel (N_le_S p q)
  have hf : F p q + 1 ≤ 2 * N p q := by unfold F; omega
  unfold H
  calc
    _ < N p q * F p q + N p q := Nat.add_lt_add_left (by omega : E p q < N p q) _
    _ = N p q * (F p q + 1) := by ring
    _ ≤ N p q * (2 * N p q) := Nat.mul_le_mul_left _ hf
    _ = _ := by ring

/-- (73) in denominator-free form. -/
theorem BX29_triple (h : Admissible p q)
    (ha : a ∈ candidates p q) (hb : b ∈ candidates p q) (hc : c ∈ candidates p q)
    (hab : a < b) (hbc : b < c) : 4 * a < p ^ 3 := by
  obtain ⟨ha0, haH, _, _⟩ := mem_candidates.mp ha
  have hbH := (mem_candidates.mp hb).2.1
  obtain ⟨hc0, hcH, hs, _⟩ := mem_candidates.mp hc
  have he := E_pos p q
  have ht : 0 < H p q := by unfold H; omega
  have hstep := triple_step_bound ht ha0 hab hbc haH hbH hcH
    (candidate_coprime h ha) (candidate_coprime h hb) (candidate_coprime h hc)
    (candidate_modEq ha hb) (candidate_modEq hb hc)
  have hpow := Nat.pow_lt_pow_left (N_lt_mul_E h.hp.pos q) (by decide : 3 ≠ (0 : ℕ))
  have hl : 4 * a * (2 * E p q ^ 3) < p ^ 3 * (2 * E p q ^ 3) := by
    calc
      _ = (2 * E p q) ^ 3 * a := by ring
      _ < H p q * c := hstep
      _ < 2 * N p q ^ 2 * c := Nat.mul_lt_mul_of_pos_right (H_bound_of_mem hc) hc0
      _ ≤ 2 * N p q ^ 2 * N p q := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * N p q ^ 3 := by ring
      _ < 2 * (p * E p q) ^ 3 := Nat.mul_lt_mul_of_pos_left hpow (by decide)
      _ = _ := by ring
  by_contra hn
  exact (not_le_of_gt hl) (Nat.mul_le_mul_right _ (Nat.le_of_not_gt hn))

/-- If three divisors occur then the first lies in the first modulus interval. -/
theorem BX29_first (h : Admissible p q)
    (ha : a ∈ candidates p q) (hb : b ∈ candidates p q) (hc : c ∈ candidates p q)
    (hab : a < b) (hbc : b < c) : 0 < a ∧ a < 2 * E p q := by
  have ht := BX29_triple h ha hb hc hab hbc
  have he := E_gt_cube h
  exact ⟨(mem_candidates.mp ha).1, by omega⟩

theorem BX29_card (h : Admissible p q) : (candidates p q).card ≤ 3 := by
  by_contra hn
  have h4 : 4 ≤ (candidates p q).card := by omega
  let e := (candidates p q).orderEmbOfCardLe h4
  have hm : ∀ i : Fin 4, e i ∈ candidates p q := (candidates p q).orderEmbOfCardLe_mem h4
  have hg := (candidate_modEq (hm 0) (hm 1)).add_le_of_lt
    (e.strictMono (by decide : (0 : Fin 4) < 1))
  have hl := (BX29_first h (hm 1) (hm 2) (hm 3)
    (e.strictMono (by decide : (1 : Fin 4) < 2))
    (e.strictMono (by decide : (2 : Fin 4) < 3))).2
  omega

/-- A stronger lower bound than required for the large-q case. -/
theorem BX29_large_lower (h : Admissible p q) (hq : p ^ 2 ≤ q)
    (hd : d ∈ candidates p q) : p ^ 3 ≤ d := by
  obtain ⟨ho, _, f⟩ := BX28 h hd
  have hp5 := h.five
  have hp := Nat.odd_iff.mp (h.hp.odd_of_ne_two (by omega))
  have hk := Nat.odd_iff.mp ho
  have hlt := f.k_lt_p h.hp.pos
  have hkp : K p q d + 2 ≤ p := by omega
  have h1 : K p q d * (p + 1) + (p + 2) ≤ p ^ 2 := by
    have hm := Nat.mul_le_mul_right (p + 1) hkp
    have hL : (K p q d + 2) * (p + 1) = K p q d * (p + 1) + 2 * p + 2 := by ring
    have hR : p * (p + 1) = p ^ 2 + p := by ring
    rw [hL, hR] at hm
    omega
  have h2 : K p q d * (p ^ 2 + p + 1) ≤ p ^ 3 := by
    have hm := Nat.mul_le_mul_right (p ^ 2 + p + 1) hkp
    have hR : p * (p ^ 2 + p + 1) = p ^ 3 + p ^ 2 + p := by ring
    rw [add_mul, hR] at hm
    omega
  have h3 : p ^ 3 * q ≤ p * q ^ 2 := by
    calc
      _ = p * q * p ^ 2 := by ring
      _ ≤ p * q * q := Nat.mul_le_mul_left _ hq
      _ = _ := by ring
  have h4 : p ^ 3 ≤ q ^ 2 := by
    calc
      _ = p * p ^ 2 := by ring
      _ ≤ q * q := Nat.mul_le_mul h.lt.le hq
      _ = _ := by ring
  have hlow :
      K p q d * (p + 1) * q ^ 2 + (p * q ^ 2 + 2 * q ^ 2) ≤ N p q := by
    calc
      _ = (K p q d * (p + 1) + (p + 2)) * q ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  have hhigh :
      K p q d * (p ^ 2 + p + 1) * (q + 1) ≤ p * q ^ 2 + q ^ 2 := by
    calc
      _ ≤ p ^ 3 * (q + 1) := Nat.mul_le_mul_right _ h2
      _ = p ^ 3 * q + p ^ 3 := by ring
      _ ≤ _ := Nat.add_le_add h3 h4
  have hsplit := f.splitN
  have he : K p q d * E p q =
      K p q d * (p + 1) * q ^ 2 + K p q d * (p ^ 2 + p + 1) * (q + 1) := by
    rw [E_expand]
    ring
  omega

theorem BX29_large_card (h : Admissible p q) (hq : p ^ 2 ≤ q) :
    (candidates p q).card ≤ 2 := by
  by_contra hn
  have h3 : 3 ≤ (candidates p q).card := by omega
  let e := (candidates p q).orderEmbOfCardLe h3
  have hm : ∀ i : Fin 3, e i ∈ candidates p q := (candidates p q).orderEmbOfCardLe_mem h3
  have ht := BX29_triple h (hm 0) (hm 1) (hm 2)
    (e.strictMono (by decide : (0 : Fin 3) < 1))
    (e.strictMono (by decide : (1 : Fin 3) < 2))
  have hl := BX29_large_lower h hq (hm 0)
  omega

/-- Both bounds in (72). -/
theorem BX29 (h : Admissible p q) :
    (candidates p q).card ≤ 3 ∧ (p ^ 2 ≤ q → (candidates p q).card ≤ 2) :=
  ⟨BX29_card h, BX29_large_card h⟩

end McCranieP2Q2R
