import CollatzDeltaOne.Positive.Spine.Orbit

/-! Legal words at distinct intermediate nodes contribute disjointly to
the inverse weight. The last step of the proof uses the exact layer cut. -/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows
open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- These helpers are private in Positive.Spine.Orbit.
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

/-- The inverse mass of legal words is bounded by the actual predecessor
weight at any positive node. -/
theorem mass_le_atNode (t y : ℕ) (hy : 0 < y) :
    mass (univ : Finset (Word t)) y ≤ Inverse.atNode t y := by
  let T := (univ : Finset (Word t)).filter (Legal y)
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
  have hsub : T.image f ⊆ (Icc 1 (y * 2 ^ t)).filter (fun n => orbit t n = y) := by
    intro n hn
    obtain ⟨w,h,rfl⟩ := mem_image.mp hn
    obtain ⟨ho,_,ha⟩ := hs w h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ho⟩
    · by_contra hzero
      have hz : f w = 0 := by omega
      rw [hz, CollatzDensity.orbit_zero_input] at ho
      omega
    · have hpow : 0 < (3 : ℕ) ^ wt w := by positivity
      calc
        f w = 1 * f w := (one_mul _).symm
        _ ≤ 3 ^ wt w * f w := Nat.mul_le_mul_right _ hpow
        _ ≤ 3 ^ wt w * f w + offset w := Nat.le_add_right _ _
        _ = 2 ^ t * y := ha.symm
        _ = y * 2 ^ t := Nat.mul_comm _ _
  calc
    mass (univ : Finset (Word t)) y = ∑ w ∈ T, (3:ℝ)^wt w / 2^t := by
      unfold mass
      rw [← sum_filter]
    _ = ∑ n ∈ T.image f, Inverse.factor t n := by
      rw [sum_image hi]
      refine sum_congr rfl ?_
      intro w hw
      rw [Inverse.factor, (hs w hw).2.1]
    _ ≤ Inverse.atNode t y := by
      unfold Inverse.atNode
      exact sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => Inverse.factor_nonneg _ _)

/-- Project any finite collection of nodes with a common return length
and odd count into the inverse layer at 4. -/
theorem projection (t D k : ℕ) (S : Finset ℕ)
    (hS : ∀ y ∈ S, 0 < y ∧ orbit D y = 4 ∧ Inverse.odds D y = k) :
    (∑ y ∈ S, mass (univ : Finset (Word t)) y) * (3 : ℝ)^k / 2^D ≤
      Inverse.weight (t+D) := by
  have hsub : S ⊆ Inverse.layer D := by
    intro y hy
    exact (Inverse.mem_layer_iff D y).mpr (hS y hy).2.1
  rw [Nat.add_comm t D, Inverse.cut, mul_div_assoc, mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ y ∈ S, Inverse.factor D y * Inverse.atNode t y := by
      refine sum_le_sum ?_
      intro y hy
      obtain ⟨hp,_,hk⟩ := hS y hy
      rw [Inverse.factor, hk]
      exact mul_le_mul_of_nonneg_left (mass_le_atNode t y hp) (by positivity)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg hsub ?_
      intro y _ _
      apply mul_nonneg (Inverse.factor_nonneg _ _)
      unfold Inverse.atNode
      exact sum_nonneg fun n _ => Inverse.factor_nonneg _ _

end CollatzDeltaOne.Positive.Windows
end
