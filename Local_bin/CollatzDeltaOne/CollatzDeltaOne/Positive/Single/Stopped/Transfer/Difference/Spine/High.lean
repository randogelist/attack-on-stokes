import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Lift
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Segment
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Units

namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem window_aux {b h : ℕ} (hh : b+220 ≤ h) :
    24578 + 2*3^b + 2*3^(b+210) ≤ 3^h := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hh
  rw [pow_add (3:ℕ) b 220] at hp
  rw [pow_add (3:ℕ) b 210]
  have hpos : 0 < (3:ℕ)^b := by positivity
  omega

theorem window : 24578 + 2*3^chunk + 2*3^(chunk+210) ≤ L :=
  window_aux (b := chunk) (h := 2^34) (by unfold chunk; decide)

theorem low_window : 2*3^(rankLen+chunk)+2 ≤ L := by
  have h := window_aux (b := rankLen+chunk) (h := 2^34)
    (by unfold rankLen blockLen chunk; decide)
  change 2*3^(rankLen+chunk)+2 ≤ 3^(2^34:ℕ)
  omega

private def stretch (r : ℕ) := 2 * 3^(r-1)

private theorem active {p : ℕ} {a : Fin p → ℕ} {r e : ℕ}
    (ha : StrictAnti a) (hb : ∀ i, a i ≤ 3^210)
    (hr : r < chunk) (he : e < 2*3^chunk+2) (t f : ℕ) :
    Segment t p (f+12288) (f+(L-12288))
      ((3:ℤ)^t * 2^(f+12288+e) *
        ∑ i, (3:ℤ)^i.val * ((4:ℤ)^((3:ℕ)^(r-1)))^(a i)) := by
  let g (i : Fin p) := f+12288+e+stretch r * a i
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i
    have hu : stretch r * a i ≤ 2*3^(chunk+210) := by
      unfold stretch
      rw [pow_add (3:ℕ) chunk 210,← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right
        (by decide : 0 < (3:ℕ)) (by omega : r-1 ≤ chunk))) (hb i)
    have hw := window
    unfold g
    omega
  · intro i j hij
    have hp : 0 < stretch r := by unfold stretch; positivity
    have h := Nat.mul_lt_mul_of_pos_left (ha hij) hp
    unfold g
    omega
  · rw [mul_sum]
    refine sum_congr rfl ?_
    intro i _
    unfold g stretch
    rw [pow_add (3:ℤ) t, pow_add (2:ℤ) (f+12288+e),
      pow_mul (2:ℤ) (2*3^(r-1)) (a i), pow_mul (2:ℤ) 2,
      show (2:ℤ)^2 = 4 by decide]
    ring

private theorem pad_group {t f j : ℕ} {x y : ℤ} (hj : j+4096 ≤ 12288)
    (hx : Segment (t+j) 4096 (f+12288) (f+(L-12288)) x)
    (hy : Segment (t+j) 4096 (f+12288) (f+(L-12288)) y) :
    ∃ a b : ℤ, Segment t 12288 f (f+L) a ∧ Segment t 12288 f (f+L) b ∧
      a-b = x-y := by
  have hw := window
  let l := 12288-(j+4096)
  obtain ⟨u,hu⟩ := plain (t := t) (n := j) (lo := f+(L-12288)) (hi := f+L) (by omega)
  obtain ⟨v,hv⟩ := plain (t := t+(j+4096)) (n := l) (lo := f) (hi := f+12288)
    (by unfold l; omega)
  have he : j+4096+l = 12288 := by unfold l; omega
  have aux {w : ℤ} (h : Segment (t+j) 4096 (f+12288) (f+(L-12288)) w) :
      Segment t 12288 f (f+L) (u+w+v) := by
    have ha := hu.join h (by omega) (by omega)
    have hb := ha.join hv (by omega) (by omega)
    rwa [he] at hb
  exact ⟨_,_,aux hx,aux hy,by ring⟩

private theorem nonzero_chunk {t v f : ℕ} {u : ℤ}
    (hl : t+chunk ≤ v) (hu : v < rankLen+69*chunk) (hz : u % 3 ≠ 0) :
    ∃ a b : ℤ, Segment t 12288 f (f+L) a ∧ Segment t 12288 f (f+L) b ∧
      a-b ≡ (3:ℤ)^v*u [ZMOD (3:ℤ)^(v+chunk)] := by
  obtain ⟨a,b,c,d,ha,hb,hA,hB,hc,hd,hd',ht⟩ := lift_pair
  obtain ⟨j,r,hj,hcr,hr,hv⟩ := locate hl hu hc hd hd'
  obtain ⟨w,hw,hF⟩ := ht r hcr
  obtain ⟨e,he,hE⟩ := twist hw hz (f+12288) chunk
  obtain ⟨x,y,hx,hy,hxy⟩ := pad_group hj (active ha hA hr he (t+j) f)
    (active hb hB hr he (t+j) f)
  refine ⟨x,y,hx,hy,?_⟩
  have hf : x-y = (3:ℤ)^(t+j) * 2^(f+12288+e) *
      evalDiff a b ((4:ℤ)^((3:ℕ)^(r-1))) := by
    rw [hxy,← mul_sub]
    simp only [evalDiff,mul_sub,sum_sub_distrib]
  rw [hf,hF,show (3:ℤ)^(t+j) * 2^(f+12288+e) * ((3:ℤ)^(c+d*r)*w) =
      (3:ℤ)^v * (2^(f+12288+e)*w) by rw [← hv,pow_add (3:ℤ) (t+j)]; ring,
      pow_add (3:ℤ) v chunk]
  exact hE.mul_left'

private theorem factor_between {z : ℤ} {i j : ℕ}
    (hl : (3:ℤ)^i ∣ z) (hu : ¬ (3:ℤ)^j ∣ z) :
    ∃ v : ℕ, i ≤ v ∧ v < j ∧ ∃ u : ℤ, u % 3 ≠ 0 ∧ z = (3:ℤ)^v * u := by
  classical
  have h : ∃ k : ℕ, ¬ (3:ℤ)^k ∣ z := ⟨j,hu⟩
  let k := Nat.find h
  have hn : ¬ (3:ℤ)^k ∣ z := Nat.find_spec h
  have hk : i < k := lt_of_not_ge fun h' => hn ((pow_dvd_pow _ h').trans hl)
  have hj : k ≤ j := Nat.find_min' h hu
  have hv : (3:ℤ)^(k-1) ∣ z := by
    by_contra ht
    have he : k ≤ k-1 := Nat.find_min' h ht
    omega
  obtain ⟨u,he⟩ := hv
  refine ⟨k-1,by omega,by omega,u,?_,he⟩
  intro hd
  apply hn
  obtain ⟨w,hw⟩ := Int.dvd_of_emod_eq_zero hd
  refine ⟨w,?_⟩
  rw [he,hw,← mul_assoc,← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]

theorem highDiff {t k f : ℕ} {z : ℤ} (ht : t ≤ rankLen) (hk : 1 ≤ k)
    (hk' : k ≤ 68) (hz : (3:ℤ)^(rankLen+k*chunk) ∣ z) :
    ∃ a b : ℤ, Segment t 12288 f (f+L) a ∧ Segment t 12288 f (f+L) b ∧
      a-b ≡ z [ZMOD (3:ℤ)^(rankLen+(k+1)*chunk)] := by
  by_cases h : (3:ℤ)^(rankLen+(k+1)*chunk) ∣ z
  · have hw := window
    obtain ⟨a,ha⟩ := plain (t := t) (n := 12288) (lo := f) (hi := f+L) (by omega)
    exact ⟨a,a,ha,ha,by rw [sub_self]; exact h.zero_modEq_int⟩
  obtain ⟨v,hv,hv',u,hu,he⟩ := factor_between hz h
  have hl : t+chunk ≤ v := by
    have h₀ := Nat.mul_le_mul_right chunk hk
    rw [one_mul] at h₀
    omega
  have hr : v < rankLen+69*chunk := by
    have := Nat.mul_le_mul_right chunk (by omega : k+1 ≤ 69)
    omega
  obtain ⟨a,b,ha,hb,hab⟩ := nonzero_chunk (f := f) hl hr hu
  refine ⟨a,b,ha,hb,?_⟩
  rw [he]
  exact hab.of_dvd (pow_dvd_pow _ (by rw [Nat.succ_mul]; omega))

end CollatzDeltaOne.Positive.Single.Steering
