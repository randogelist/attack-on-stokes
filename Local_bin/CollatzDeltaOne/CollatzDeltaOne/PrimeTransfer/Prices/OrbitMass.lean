import CollatzDeltaOne.Positive.Spine.Orbit

/-!
Bound the mass at any node that reaches 4, allowing odd steps on the
path from the node to 4. The realization lemmas in Spine.Orbit are private.
-/

noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem orbitMass_odds_first (t n : ℕ) :
    Inverse.odds (t+1) n = Inverse.odds t (H n) + n % 2 := by
  have h : Inverse.odds 1 n = n % 2 := by simp [Inverse.odds]
  rw [Inverse.odds_cut t 1, h] <;> rfl

private theorem orbitMass_predecessor (n : ℕ) (b : Bool)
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

private theorem orbitMass_realize {t : ℕ} (y : ℕ) (w : Word t) (h : Legal y w) :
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
    obtain ⟨m,hm,hp,he⟩ := orbitMass_predecessor n b hb
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [orbit_succ_first, hm, ho]
    · rw [orbitMass_odds_first, hm, hw, hp, wt_head]
    · rw [wt_head, offset_head, pow_add (3:ℕ) (wt v) b.toNat, pow_succ (2:ℕ) t,
        show 2^t * 2 * y = 2 * (2^t * y) by ring, ha]
      calc
        _ = 3^wt v * (2*n) + 2*offset v := by ring
        _ = _ := by rw [he]; ring

/-- Every legal word at y extends to a predecessor of 4. The odd steps
between y and 4 can only increase the numerator of its weight. -/
theorem mass_le_orbit {t : ℕ} (S : Finset (Word t)) {k y : ℕ} (ho : orbit k y = 4) :
    mass S y ≤ (2:ℝ)^k * Inverse.weight (k+t) := by
  let T := S.filter (Legal y)
  have ex (w : Word t) : ∃ n : ℕ, Legal y w →
      orbit t n = y ∧ Inverse.odds t n = wt w ∧ 2^t*y = 3^wt w*n + offset w := by
    by_cases h : Legal y w
    · obtain ⟨n,hn⟩ := orbitMass_realize y w h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using ex
  have hs (w : Word t) (hw : w ∈ T) := hf w (mem_filter.mp hw).2
  have hi : Set.InjOn f (↑T : Set (Word t)) := by
    intro w hw v hv he
    obtain ⟨_,hwo,ha⟩ := hs w hw
    obtain ⟨_,hp,hb⟩ := hs v hv
    have heq : wt w = wt v := by rw [← hwo, ← hp, he]
    rw [heq, he] at ha
    exact offset_injective w v heq (Nat.add_left_cancel (ha.symm.trans hb))
  have hsub : T.image f ⊆ Inverse.layer (k+t) := by
    intro n hn
    obtain ⟨w,h,rfl⟩ := mem_image.mp hn
    rw [Inverse.mem_layer_iff, orbit_add, (hs w h).1]
    exact ho
  calc
    mass S y = ∑ w ∈ T, (3:ℝ)^wt w / 2^t := by
      unfold mass
      rw [← sum_filter]
    _ ≤ ∑ n ∈ T.image f, (2:ℝ)^k * Inverse.factor (k+t) n := by
      rw [sum_image hi]
      refine sum_le_sum ?_
      intro w h
      obtain ⟨he,hp,_⟩ := hs w h
      calc
        (3:ℝ)^wt w / 2^t ≤ (3:ℝ)^(Inverse.odds k y) * ((3:ℝ)^wt w / 2^t) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ = (2:ℝ)^k * Inverse.factor (k+t) (f w) := by
          rw [Inverse.factor, Inverse.odds_cut, he, hp, pow_add (3:ℝ), pow_add (2:ℝ) k t]
          field_simp <;> ring
    _ ≤ ∑ n ∈ Inverse.layer (k+t), (2:ℝ)^k * Inverse.factor (k+t) n :=
      sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => mul_nonneg (by positivity) (Inverse.factor_nonneg _ _))
    _ = _ := by rw [← mul_sum] <;> rfl

end CollatzDeltaOne.Positive
end
