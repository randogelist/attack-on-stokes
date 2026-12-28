import CollatzNaturalClock.Spine.Offset
import CollatzNaturalClock.Spine.Lift

namespace CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem no_wrap {u v a : ℕ} (hc : u % a = v % a)
    (hlt : u < v + a) : u ≤ v := by
  have hu := Nat.mod_add_div u a
  have hv := Nat.mod_add_div v a
  by_cases h : u/a ≤ v/a
  · have := Nat.mul_le_mul_left a h
    omega
  · have hm := Nat.mul_le_mul_left a (show v/a + 1 ≤ u/a by omega)
    rw [mul_add, mul_one] at hm
    omega

private theorem low_site {e B m d z : ℕ} (ht : test e B m d m z)
    (hz : z < 4^m) (hv : 32 * cap B ≤ 2^e) : site z (2*m) ≤ 2^e := by
  have hc : site z (2*m) % 3^(oddCount z (2*m)) = 2^e % 3^(oddCount z (2*m)) := by
    simpa only [tailOnes, Nat.sub_self, mul_zero, show oddCount z 0 = 0 by rfl,
      Nat.sub_zero] using ht.2.2.2
  have hoff := offset_bound (show TailCap z (2*m) (cap B) from tail_bound ht)
  have he : (2:ℕ)^(2*m) = 4^m := pow_mul (2:ℕ) 2 m
  rw [he] at hoff
  apply no_wrap hc
  by_contra! h
  have h₁ := Nat.mul_le_mul_left (4^m) h
  have h₂ := Nat.mul_lt_mul_of_pos_left hz
    (show 0 < (3:ℕ)^oddCount z (2*m) by positivity)
  have h₃ := Nat.mul_le_mul_right (4^m)
    ((Nat.mul_le_mul_right (cap B) (by decide : 8 ≤ 32)).trans hv)
  linarith only [hoff,h₁,h₂,h₃]

private theorem row_from_tail {e B m d x : ℕ} (hd : d < m)
    (hv : 32 * cap B ≤ 2^e) (ht : TailCap x (2*m) (cap B))
    (hsite : site x (2*m) = 2^e) (ho : oddCount x (2*m) = m-d)
    (hp : ∀ i : ℕ, i ≤ m → oddCount x (2*i) ≤ i) : Row e m d x := by
  have he : (2:ℕ)^(2*m) = 4^m := pow_mul (2:ℕ) 2 m
  have hoff := offset_bound ht
  rw [he, hsite, ho] at hoff
  have hl := Nat.mul_le_mul_right (4^m) hv
  have hlo : 3 * (4^m * 2^e) ≤ 4 * (3^(m-d)*x) := by
    linarith only [hoff, hl]
  refine ⟨hsite, ho, ?_, ?_, hlo, ?_⟩
  · intro i hi
    by_contra! h
    have hu := Nat.mul_le_mul_left (coeff x (2*m) i) h
    rw [mul_one] at hu
    have hu' := hu.trans (coeff_bound ht i hi)
    have hg := energy_growth x (2*m) i hi
    rw [ho] at hg
    unfold energy at hg
    rw [he] at hu'
    have hpos : 0 < cap B * 4^m := by unfold cap; positivity
    have hnat : 0 ≤ oddCount x i := Nat.zero_le _
    linarith only [hg, hu', hl, hlo, hpos, hnat]
  · intro i hi
    have h := hp (i/2) (by omega)
    have h' := odd_lip x (show 2*(i/2) ≤ i by omega)
    omega
  · have h := energy_growth x (2*m) (2*m) le_rfl
    rw [energy_end, he, hsite, ho] at h
    exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hd)) h

/-- Each final-cut representative has a legal lift in its own dyadic class. -/
theorem lift_row {e B m d z : ℕ} (hd : d < m) (hv : 32 * cap B ≤ 2^e)
    (hw : z ∈ words e B m d m) : ∃ x ∈ rows e m d, x % 4^m = z := by
  classical
  rw [words, Finset.mem_filter, Finset.mem_range] at hw
  obtain ⟨hz, ht⟩ := hw
  obtain ⟨t, hsite⟩ := lift_exists ht (low_site ht hz hv)
  let x := z + 2^(2*m)*t
  have hx (i : ℕ) (hi : i ≤ 2*m) : oddCount x i = oddCount z i :=
    (lift_sites z t (2*m) hi).1
  have hc : TailCap x (2*m) (cap B) := by
    intro i hi
    rw [hx (2*m) le_rfl, hx i hi]
    exact tail_bound ht i hi
  refine ⟨x, row_mem.mpr (row_from_tail hd hv hc hsite ((hx (2*m) le_rfl).trans ht.1) ?_), ?_⟩
  · intro i hi
    rw [hx (2*i) (by omega)]
    exact ht.2.1 i hi
  · unfold x
    rw [show (2:ℕ)^(2*m) = 4^m from pow_mul (2:ℕ) 2 m,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]

/-- At the final cut every selected parity word has the same weight. -/
theorem terminal_mass {e B m d : ℕ} (hd : d < m) (hv : 32 * cap B ≤ 2^e) :
    mass e B m d m ≤ 3^(m-d) * (rows e m d).card := by
  classical
  have hc : (words e B m d m).card ≤ (rows e m d).card := by
    apply Finset.card_le_card_of_surjOn (fun x => x % 4^m)
    intro z hz
    exact lift_row hd hv hz
  calc
    _ = ∑ _z ∈ words e B m d m, 3^(m-d) := by
      unfold mass
      apply Finset.sum_congr rfl
      intro z hz
      rw [words, Finset.mem_filter] at hz
      simp only [tailOnes, Nat.sub_self, mul_zero, show oddCount z 0 = 0 by rfl,
        Nat.sub_zero, hz.2.1]
    _ = 3^(m-d) * (words e B m d m).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hc

/-- BX106 at the power-of-two anchor, from the two finite word estimates. -/
theorem local_mass (h : Control) : LocalMass := by
  obtain ⟨e,B,A,K,M,hA,hKM,hM₀,hv,hall⟩ := h
  refine ⟨e,A,M,hA,?_⟩
  intro m d hM hc
  have hd : d < m := by
    by_contra! hdm
    have h₁ := Nat.pow_le_pow_left hdm 2
    have h₂ := hc.2.1
    have h₃ := Nat.mul_lt_mul_of_pos_right (show 4 < m by omega)
      (show 0 < m by omega)
    rw [pow_two m] at h₁
    exact (not_lt_of_ge (h₁.trans h₂)) h₃
  obtain ⟨seed, drop⟩ := hall m d hM hc
  have htel := telescope (K := K) (m := m) (A := A) (V := 4^m)
    (fun k => A*m*mass e B m d k) (by omega) seed drop
  exact htel.trans (by
    rw [mul_assoc (A*m)]
    exact Nat.mul_le_mul_left _ (terminal_mass hd hv))

end CollatzNaturalClock.BX106
