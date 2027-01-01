import CollatzDeltaOne.Positive.Windows.Dyadic.Density

/-!
The sampled frequencies are odd multiples of one dyadic residue.
A common translation changes the sign of their characters. Subtract
the translate to double the transform on the sampled set. Reflection
provides a second disjoint set with the same energy.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Adaptive
open Finset CollatzUniformPrefixBound
open CollatzDeltaOne.Positive.Windows.Dyadic (model)
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

private theorem residues (a : ℤ) (p : ℕ) :
    (a*3^p)%16 = a%16 ∨ (a*3^p)%16 = (a*3)%16 ∨
    (a*3^p)%16 = (a*9)%16 ∨ (a*3^p)%16 = (a*27)%16 := by
  have he : (a*3^p)%16 = (a*3^(p%4))%16 :=
    CollatzDeltaOne.Positive.TowardOne.Fan.initial_residue a p
  have hp := Nat.mod_lt p (by decide : 0 < 4)
  rw [he]
  interval_cases p%4 <;> norm_num

private theorem no_opposite16 {a : ℤ} (ha : ¬ (4:ℤ) ∣ a) (p q : ℕ) :
    ¬ (16:ℤ) ∣ a*3^p + a*3^q := by
  have hp := residues a p
  have hq := residues a q
  omega

private theorem separated {g : ℕ} (hg : 2 ≤ g) (f : ℕ → ZMod (2^(2*g)))
    (hf : ∀ p : ℕ, f p = f 0 * 3^p)
    (hne : (4:ℤ) ∣ ((f 0).val:ℤ) → False) (p q : ℕ) :
    f p ≠ -(f q) := by
  intro he
  let a : ℤ := (f 0).val
  have ha : (a : ZMod (2^(2*g))) = f 0 := by
    unfold a
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hd : ((2^(2*g):ℕ):ℤ) ∣ a*3^p + a*3^q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ha]
    rw [← hf p, ← hf q, he, neg_add_cancel]
  rw [Nat.cast_pow, Nat.cast_ofNat] at hd
  have h16 : (16:ℤ) ∣ (2:ℤ)^(2*g) := by
    rw [show (16:ℤ) = 2^4 by norm_num]
    exact pow_dvd_pow _ (by omega)
  exact no_opposite16 (a := a) hne p q (h16.trans hd)

/-- Take the last nonzero double of the initial frequency. Its order
is two, so multiplication by any power of three fixes it. -/
private theorem common_shift {d : ℕ} (a : ZMod (2^d)) (ha : a ≠ 0) :
    ∃ t : ZMod (2^d), ∀ p : ℕ, ZMod.stdAddChar (-((a*3^p)*t)) = -1 := by
  have hex : ∃ n : ℕ, a * 2^n = 0 := by
    have hzero : (2 : ZMod (2^d))^d = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^d)
    exact ⟨d, by rw [hzero, mul_zero]⟩
  let n := Nat.find hex
  have hn : a * 2^n = 0 := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro e
    rw [e, pow_zero, mul_one] at hn
    exact ha hn
  let t := (2 : ZMod (2^d))^(n-1)
  have ht : a*t ≠ 0 := Nat.find_min hex (show n-1 < n by omega)
  have htwo : a*t + a*t = 0 := by
    rw [show n = n-1+1 by omega, pow_succ, ← mul_assoc, mul_two] at hn
    exact hn
  have hthree : a*t*3 = a*t := by
    calc
      _ = (a*t + a*t) + a*t := by ring
      _ = _ := by rw [htwo, zero_add]
  have hpow (p : ℕ) : (a*3^p)*t = a*t := by
    induction p with
    | zero => rw [pow_zero, mul_one]
    | succ p ih =>
      calc
        _ = ((a*3^p)*t)*3 := by rw [pow_succ]; ring
        _ = _ := by rw [ih, hthree]
  let z := ZMod.stdAddChar (-(a*t))
  have hz : z ≠ 1 := by
    intro he
    have hu : ZMod.stdAddChar (-(a*t)) = ZMod.stdAddChar (0 : ZMod (2^d)) :=
      he.trans (AddChar.map_zero_eq_one _).symm
    exact ht (neg_eq_zero.mp (ZMod.injective_stdAddChar hu))
  have hsq : z*z = 1 := by
    have he : -(a*t) + -(a*t) = 0 := by
      calc
        _ = -(a*t + a*t) := by ring
        _ = _ := by rw [htwo, neg_zero]
    unfold z
    rw [← AddChar.map_add_eq_mul, he, AddChar.map_zero_eq_one]
  have hmul : (z-1)*(z+1) = 0 := by
    calc
      _ = z*z-1 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  have hneg : z+1 = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz)
  refine ⟨t, fun p => ?_⟩
  rw [hpow]
  change z = -1
  calc
    _ = (z+1)-1 := by ring
    _ = _ := by rw [hneg, zero_sub]

section Cyclic

variable {D : ℕ} [NeZero D]

private theorem even_norm (G : ZMod D → ℝ) (u : ZMod D) :
    ‖cyclicFT G (-u)‖ = ‖cyclicFT G u‖ := by
  have hc (x : ZMod D) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
      ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]
  have he : conj (cyclicFT G u) = cyclicFT G (-u) := by
    unfold cyclicFT
    rw [map_sum]
    refine sum_congr rfl ?_
    intro x _
    rw [map_mul (starRingEnd ℂ) (G x : ℂ) (ZMod.stdAddChar (u*x)),
      Complex.conj_ofReal, hc, neg_mul]
  rw [← he, Complex.norm_conj]

private theorem reflect_energy (G : ZMod D → ℝ) (A : Finset (ZMod D))
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ -v) :
    2 * (∑ u ∈ A, ‖cyclicFT G u‖^2) ≤ ∑ u, ‖cyclicFT G u‖^2 := by
  let B := A.image (fun u => -u)
  have hdis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hb
    obtain ⟨v,hv,he⟩ := mem_image.mp hb
    exact hA u hu v hv he.symm
  have hin : Set.InjOn (fun u : ZMod D => -u) ↑A := by
    intro u _ v _ h
    change -u = -v at h
    simpa using congrArg (fun x : ZMod D => -x) h
  have hB : (∑ u ∈ B, ‖cyclicFT G u‖^2) = ∑ u ∈ A, ‖cyclicFT G u‖^2 := by
    unfold B
    rw [sum_image hin]
    refine sum_congr rfl ?_
    intro u _
    rw [even_norm]
  calc
    _ = ∑ u ∈ A ∪ B, ‖cyclicFT G u‖^2 := by rw [sum_union hdis, hB, two_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)

private theorem difference_energy (G : ZMod D → ℝ) (hG : ∀ x, 0 ≤ G x)
    (A : Finset (ZMod D)) (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ -v)
    (t : ZMod D) (ht : ∀ u ∈ A, ZMod.stdAddChar (-(u*t)) = -1) :
    4 * (∑ u ∈ A, ‖cyclicFT G u‖^2) ≤ ∑ u, ‖cyclicFT G u‖^2 := by
  let H : ZMod D → ℝ := fun x => G x - G (x+t)
  have hnorm : (∑ x, H x ^ 2) ≤ 2 * ∑ x, G x ^ 2 := by
    have hshift : (∑ x, G (x+t) ^ 2) = ∑ x, G x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight t) (fun x => G x ^ 2)
    calc
      _ ≤ ∑ x, (G x ^ 2 + G (x+t) ^ 2) := by
        refine sum_le_sum ?_
        intro x _
        unfold H
        nlinarith only [mul_nonneg (hG x) (hG (x+t))]
      _ = _ := by rw [sum_add_distrib, hshift, two_mul]
  have htotal : (∑ u, ‖cyclicFT H u‖^2) ≤ 2 * ∑ u, ‖cyclicFT G u‖^2 := by
    rw [cyclicFT_parseval, cyclicFT_parseval, mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg D)
  have hfreq : (∑ u ∈ A, ‖cyclicFT H u‖^2) = 4 * ∑ u ∈ A, ‖cyclicFT G u‖^2 := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro u hu
    have he : cyclicFT H u = cyclicFT G u - cyclicFT (fun x => G (x+t)) u := by
      simp only [cyclicFT, H, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    have hm : cyclicFT H u = 2 * cyclicFT G u := by
      rw [he, cyclicFT_translate, ht u hu]
      ring
    rw [hm, norm_mul, Complex.norm_two, mul_pow]
    norm_num
  have hboth := (reflect_energy H A hA).trans htotal
  rw [hfreq] at hboth
  linarith only [hboth]

end Cyclic

/-- Only one quarter of the total Parseval budget is needed for the
dyadic keys reached by a fixed initial residue and varying weights. -/
theorem restricted {g : ℕ} (hg : 2 ≤ g) (f : ℕ → ZMod (2^(2*g)))
    (hf : ∀ p : ℕ, f p = f 0 * 3^p)
    (hne : (4:ℤ) ∣ ((f 0).val:ℤ) → False) (S : Finset ℕ) (k : ℕ) :
    4 * (∑ u ∈ S.image f, ‖model (2*g) u k‖^2) ≤
      (2:ℝ)^(2*g) * ((CollatzUniformPrefixBound.slice (2*g) k).card:ℝ) := by
  have hsep := separated hg f hf hne
  have h0 : f 0 ≠ 0 := by
    intro he
    exact hsep 0 0 (by rw [he, neg_zero])
  obtain ⟨t,ht⟩ := common_shift (f 0) h0
  let A := S.image f
  have hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ -v := by
    intro u hu v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    obtain ⟨q,_,rfl⟩ := mem_image.mp hv
    exact hsep p q
  have htA : ∀ u ∈ A, ZMod.stdAddChar (-(u*t)) = -1 := by
    intro u hu
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    rw [hf p]
    exact ht p
  let G : ZMod (2^(2*g)) → ℝ := fun x =>
    ∑ w ∈ CollatzUniformPrefixBound.slice (2*g) k,
      if (offset w : ZMod (2^(2*g))) = x then (1:ℝ) else 0
  have hG : ∀ x, 0 ≤ G x := by
    intro x
    unfold G
    refine sum_nonneg ?_
    intro w _
    split <;> norm_num
  have hm (u : ZMod (2^(2*g))) : cyclicFT G u = model (2*g) u k := by
    unfold cyclicFT G model
    simp only [Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro w _
    rw [sum_eq_single (offset w : ZMod (2^(2*g)))]
    · simp
    · intro x _ hne'
      rw [if_neg (Ne.symm hne'), Complex.ofReal_zero, zero_mul]
    · simp
  have hb := difference_energy G hG A hA t htA
  simp_rw [hm] at hb
  exact hb.trans (CollatzDeltaOne.Positive.Windows.Dyadic.parseval (2*g) k)

end CollatzDeltaOne.Positive.Windows.Adaptive
end
