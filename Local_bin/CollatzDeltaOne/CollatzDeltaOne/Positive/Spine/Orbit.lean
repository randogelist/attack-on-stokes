import CollatzDeltaOne.Positive.Spine.Base

/-!
Powers of two through 4 meet every unit class modulo 3^t. Each legal word
at that node gives an actual predecessor, with the exact geometric weight.
-/

noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem lift_four (j : ℕ) :
    ∃ v : ℕ, 4 ^ (3 ^ j) = 1 + 3 ^ (j+1) * (1 + 3*v) := by
  induction j with
  | zero => exact ⟨0, by decide⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v + 3^j * (1+3*v)^2 + (3^j)^2 * (1+3*v)^3, ?_⟩
    rw [pow_succ (3:ℕ) j, pow_mul (4:ℕ), hv,
      pow_succ (3:ℕ) (j+1), pow_succ (3:ℕ) j]
    ring

private theorem lift_digit (j c : ℕ) :
    ∃ v : ℕ, 4 ^ (3 ^ j * c) = 1 + 3 ^ (j+1) * (c + 3*v) := by
  obtain ⟨w,hw⟩ := lift_four j
  induction c with
  | zero => exact ⟨0, by simp⟩
  | succ c ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v + w + 3^j * (c+3*v) * (1+3*w), ?_⟩
    rw [Nat.mul_succ, pow_add, hv, hw, pow_succ (3:ℕ) j]
    ring

private theorem next_digit {a y m : ℕ} (ha : a % 3 ≠ 0) (h : a ≡ y [MOD m]) :
    ∃ c : ℕ, a + m*(a*c) ≡ y [MOD m*3] := by
  have hd : ∃ c : ℕ, a/m + a*c ≡ y/m [MOD 3] := by
    by_cases h₀ : a/m % 3 = y/m % 3
    · exact ⟨0, by simpa [Nat.ModEq] using h₀⟩
    by_cases h₁ : (a/m + a) % 3 = y/m % 3
    · exact ⟨1, by simpa [Nat.ModEq] using h₁⟩
    refine ⟨2, ?_⟩
    change (a/m + a*2) % 3 = y/m % 3
    rw [Nat.add_mod (a/m) a 3] at h₁
    rw [Nat.add_mod (a/m) (a*2) 3, Nat.mul_mod a 2 3]
    rcases (show a % 3 = 1 ∨ a % 3 = 2 by omega) with ha' | ha' <;>
      rcases (show a/m % 3 = 0 ∨ a/m % 3 = 1 ∨ a/m % 3 = 2 by omega) with hq | hq | hq <;>
      rw [ha', hq] at h₁ ⊢ <;> omega
  obtain ⟨c,hc⟩ := hd
  refine ⟨c, ?_⟩
  have he : a % m ≡ a % m [MOD m*3] := Nat.ModEq.rfl
  have hh := he.add (hc.mul_left' m)
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div,
    show a % m = y % m from h, Nat.mod_add_div] at hh
  exact hh

private theorem unit_four (k : ℕ) : (4 * 2^k : ℕ) % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, ← Nat.mul_assoc]; omega

private theorem reach_succ {y : ℕ} (hy : y % 3 ≠ 0) (j : ℕ) :
    ∃ k : ℕ, 4 * 2^k ≡ y [MOD 3^(j+1)] := by
  induction j with
  | zero =>
    by_cases h : y % 3 = 1
    · exact ⟨0, by change 1 = y % 3; omega⟩
    · exact ⟨1, by change 2 = y % 3; omega⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨c,hc⟩ := next_digit (unit_four k) hk
    obtain ⟨v,hv⟩ := lift_digit j c
    refine ⟨k + 2*(3^j*c), ?_⟩
    rw [pow_add (2:ℕ) k, pow_mul (2:ℕ) 2, show (2:ℕ)^2 = 4 by decide, hv,
      pow_succ (3:ℕ) (j+1)]
    rw [show 4 * (2^k * (1 + 3^(j+1)*(c+3*v))) =
        4 * 2^k + 3^(j+1)*(4*2^k*c) + (3^(j+1)*3)*(4*2^k*v) by ring,
      Nat.add_modulus_mul_modEq_iff]
    exact hc

theorem reach {y : ℕ} (hy : y % 3 ≠ 0) (t : ℕ) :
    ∃ k : ℕ, 4 * 2^k ≡ y [MOD 3^t] := by
  cases t with
  | zero => exact ⟨0, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ j => exact reach_succ hy j

/-- Every admissible residue is reached within a single period. -/
theorem reach_bounded {y : ℕ} (hy : y % 3 ≠ 0) (t : ℕ) :
    ∃ k : ℕ, k < 2 * 3^(t-1) ∧ 4 * 2^k ≡ y [MOD 3^t] := by
  cases t with
  | zero => exact ⟨0, by decide, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ j =>
    obtain ⟨k,hk⟩ := reach_succ hy j
    let m := 2 * 3^j
    obtain ⟨v,hv⟩ := lift_four j
    have hu : 2^m ≡ 1 [MOD 3^(j+1)] := by
      unfold m
      rw [pow_mul, show (2:ℕ)^2 = 4 by decide, hv, Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl
    have hc : 2^(k % m) ≡ 2^k [MOD 3^(j+1)] := by
      have hh := (hu.pow (k/m)).mul_left (2^(k%m))
      rw [one_pow, Nat.mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at hh
      exact hh.symm
    exact ⟨k % m, Nat.mod_lt _ (by unfold m; positivity : 0 < m), (hc.mul_left 4).trans hk⟩

private theorem odds_first (t n : ℕ) :
    Inverse.odds (t+1) n = Inverse.odds t (H n) + n % 2 := by
  have h : Inverse.odds 1 n = n % 2 := by simp [Inverse.odds]
  rw [Inverse.odds_cut t 1, h] <;> rfl

private theorem predecessor (n : ℕ) (b : Bool)
    (h : 2*n ≡ b.toNat [MOD 3^b.toNat]) :
    ∃ m : ℕ, H m = n ∧ m % 2 = b.toNat ∧ 2*n = 3^b.toNat*m + b.toNat := by
  cases b with
  | false =>
    have hf : 2*n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right 2 n)
    refine ⟨2*n, ?_, hf, ?_⟩
    · rw [H, if_pos hf, Nat.mul_comm 2 n, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    · simp [Bool.toNat_false]
  | true =>
    change (2*n) % 3 = 1 at h
    refine ⟨(2*n-1)/3, ?_⟩
    simp only [H, Bool.toNat_true, pow_one]
    split <;> omega

private theorem realize {t : ℕ} (y : ℕ) (w : Word t) (h : Legal y w) :
    ∃ n : ℕ, orbit t n = y ∧ Inverse.odds t n = wt w ∧
      2^t*y = 3^wt w*n + offset w := by
  induction t with
  | zero => exact ⟨y, by simp [Inverse.odds, wt, offset]⟩
  | succ t ih =>
    obtain ⟨⟨b,v⟩,rfl⟩ := (firstBit t).surjective w
    rw [Legal, wt_head, offset_head, pow_add (3:ℕ) (wt v) b.toNat, pow_succ (2:ℕ) t,
      show 2^t * 2 * y = 2 * (2^t * y) by ring] at h
    have hv : Legal y v := by
      have hh := (h.of_dvd (dvd_mul_right (3^wt v) (3^b.toNat))).symm
      rw [Nat.add_modulus_mul_modEq_iff] at hh
      have hc : Nat.Coprime (3^wt v) 2 :=
        (show Nat.Coprime 3 2 by decide).pow_left _
      exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hh.symm
    obtain ⟨n,ho,hw,ha⟩ := ih v hv
    have hb : 2*n ≡ b.toNat [MOD 3^b.toNat] := by
      have hh : 3^wt v*(2*n) + 2*offset v ≡ 3^wt v*b.toNat + 2*offset v
          [MOD 3^wt v * 3^b.toNat] := by
        rw [ha, show 2 * (3^wt v * n + offset v) =
          3^wt v * (2*n) + 2*offset v by ring, Nat.add_comm (2*offset v)] at h
        exact h
      exact Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^wt v ≠ 0)
        (Nat.ModEq.add_right_cancel' _ hh)
    obtain ⟨m,hm,hp,he⟩ := predecessor n b hb
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [orbit_succ_first, hm, ho]
    · rw [odds_first, hm, hw, hp, wt_head]
    · rw [wt_head, offset_head, pow_add (3:ℕ) (wt v) b.toNat, pow_succ (2:ℕ) t,
        show 2^t * 2 * y = 2 * (2^t * y) by ring, ha]
      calc
        _ = 3^wt v * (2*n) + 2*offset v := by ring
        _ = _ := by rw [he]; ring

private theorem even_chain (k : ℕ) :
    orbit k (4*2^k) = 4 ∧ Inverse.odds k (4*2^k) = 0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have h : H (4*2^(k+1)) = 4*2^k := by
      rw [H, pow_succ, ← Nat.mul_assoc]
      split <;> omega
    have hp : (4*2^(k+1) : ℕ) % 2 = 0 := by omega
    rw [orbit_succ_first, odds_first, h, hp, Nat.add_zero]
    exact ih

theorem mass_le_weight {t : ℕ} (S : Finset (Word t)) (k : ℕ) :
    mass S (4*2^k) ≤ (2:ℝ)^k * Inverse.weight (k+t) := by
  let y := 4 * 2^k
  let T := S.filter (Legal y)
  have ex (w : Word t) : ∃ n : ℕ, Legal y w →
      orbit t n = y ∧ Inverse.odds t n = wt w ∧ 2^t*y = 3^wt w*n + offset w := by
    by_cases h : Legal y w
    · obtain ⟨n,hn⟩ := realize y w h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using ex
  have hs (w : Word t) (hw : w ∈ T) := hf w (mem_filter.mp hw).2
  have hi : Set.InjOn f (↑T : Set (Word t)) := by
    intro w hw v hv he
    obtain ⟨_,ho,ha⟩ := hs w hw
    obtain ⟨_,hp,hb⟩ := hs v hv
    have heq : wt w = wt v := by rw [← ho, ← hp, he]
    rw [heq, he] at ha
    exact offset_injective w v heq (Nat.add_left_cancel (ha.symm.trans hb))
  obtain ⟨ho,hw⟩ := even_chain k
  have hsub : T.image f ⊆ Inverse.layer (k+t) := by
    intro n hn
    obtain ⟨w,h,rfl⟩ := mem_image.mp hn
    rw [Inverse.mem_layer_iff, orbit_add, (hs w h).1]
    exact ho
  calc
    mass S (4*2^k) = ∑ w ∈ T, (3:ℝ)^wt w / 2^t := by
      unfold mass
      rw [← sum_filter]
    _ = ∑ n ∈ T.image f, (2:ℝ)^k * Inverse.factor (k+t) n := by
      rw [sum_image hi]
      refine sum_congr rfl ?_
      intro w h
      obtain ⟨he,hp,_⟩ := hs w h
      change Inverse.odds k y = 0 at hw
      rw [Inverse.factor, Inverse.odds_cut, he, hw, hp, Nat.zero_add, pow_add]
      field_simp <;> ring
    _ ≤ ∑ n ∈ Inverse.layer (k+t), (2:ℝ)^k * Inverse.factor (k+t) n :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => mul_nonneg (by positivity) (Inverse.factor_nonneg _ _))
    _ = _ := by rw [← mul_sum] <;> rfl

end CollatzDeltaOne.Positive
end
