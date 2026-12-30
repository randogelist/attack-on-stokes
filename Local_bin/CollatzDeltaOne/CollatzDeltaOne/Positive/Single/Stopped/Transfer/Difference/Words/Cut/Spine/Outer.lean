import CollatzDeltaOne.Positive.Single.Stopped.Spine.Law
import CollatzDeltaOne.Positive.Single.Stopped.Spine.Pairing
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Scale

/-!
For a fixed length and count, an outer inverse word has one integer
offset. The pair barrier gives a uniform bound for the offset. In a
fixed quotient residue the distinct offsets are spaced by 3^(s+q).
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem safe_growth {n : ℕ} (w : Word (2*n)) (h : PairSafe w) :
    (3:ℝ)^wt w ≤ (16/5:ℝ)^n := by
  have hw : 20 * wt w ≤ 21*n := by
    have hh := h n le_rfl
    rwa [suffixOnes,Nat.sub_self,ones_zero,Nat.sub_zero] at hh
  have hp : ((3:ℝ)^wt w)^20 ≤ ((16/5:ℝ)^n)^20 := by
    calc
      _ = (3:ℝ)^(20*wt w) := by rw [← pow_mul,Nat.mul_comm]
      _ ≤ (3:ℝ)^(21*n) := pow_le_pow_right₀ (by norm_num) hw
      _ = ((3:ℝ)^21)^n := pow_mul _ _ _
      _ ≤ ((16/5:ℝ)^20)^n := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm 20 n]
  exact le_of_not_gt fun h' => hp.not_gt (pow_lt_pow_left₀ h' (by positivity) (by decide))

private theorem two_bits {n : ℕ} (a b : Bool) (w : Word n) :
    offset (firstBit (n+1) (a, firstBit n (b,w))) ≤
      4 * offset w + 5 * 3^wt w := by
  rw [offset_head,offset_head,wt_head,pow_add]
  cases a <;> cases b <;>
    simp only [Bool.toNat_false,Bool.toNat_true,pow_zero,pow_one,mul_zero,mul_one] <;> omega

private theorem safe_even (n : ℕ) : ∀ w : Word (2*n), PairSafe w →
    (offset w : ℝ) ≤ 25/4 * ((2:ℝ)^(2*n) - (16/5:ℝ)^n) := by
  induction n with
  | zero =>
    intro w _
    norm_num [offset]
  | succ n ih =>
    rw [Nat.mul_succ]
    intro w
    obtain ⟨⟨a,u⟩,rfl⟩ := (firstBit (2*n+1)).surjective w
    obtain ⟨⟨b,v⟩,rfl⟩ := (firstBit (2*n)).surjective u
    intro hw
    have hv := pairSafe_tail b v (pairSafe_tail a (firstBit (2*n) (b,v)) hw)
    have ht : (offset (firstBit (2*n+1) (a,firstBit (2*n) (b,v))) : ℝ) ≤
        4 * (offset v : ℝ) + 5 * (3:ℝ)^wt v := by
      exact_mod_cast two_bits a b v
    rw [pow_add (2:ℝ) (2*n) 2,pow_succ (16/5:ℝ) n]
    linarith only [ht, ih v hv, safe_growth v hv]

theorem safe_offset {ℓ : ℕ} (w : Word ℓ) (h : PairSafe w) :
    (offset w : ℝ) ≤ 25/4 * (2:ℝ)^ℓ := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ℓ = 2*n ∨ ℓ = 2*n+1 := ⟨ℓ/2, by omega⟩
  rcases hn with rfl | rfl
  · linarith only [safe_even n w h,show (0:ℝ) ≤ (16/5:ℝ)^n by positivity]
  · obtain ⟨⟨b,v⟩,rfl⟩ := (firstBit (2*n)).surjective w
    have hv := pairSafe_tail b v h
    have ht : (offset (firstBit (2*n) (b,v)) : ℝ) ≤
        2 * (offset v : ℝ) + (3:ℝ)^wt v := by
      have hh : offset (firstBit (2*n) (b,v)) ≤ 2 * offset v + 3^wt v := by
        rw [offset_head]
        cases b <;> simp
      exact_mod_cast hh
    rw [pow_succ (2:ℝ) (2*n)]
    linarith only [ht, safe_even n v hv, safe_growth v hv,
      show (0:ℝ) ≤ (16/5:ℝ)^n by positivity]

def outerWords {ℓ : ℕ} (s q y : ℕ) (keep : Word ℓ → Prop) (z : Fin (3^q)) :
    Finset (Word ℓ) :=
  univ.filter fun w => PairSafe w ∧ wt w = s ∧ keep w ∧
    offset w + 3^s * z.val ≡ 2^ℓ * y [MOD 3^(s+q)]

def outerWeight {ℓ : ℕ} (s q y : ℕ) (keep : Word ℓ → Prop) (p : Word ℓ → ℝ)
    (z : Fin (3^q)) : ℝ :=
  ((3:ℝ)^(s+q) / 2^ℓ) * ∑ w ∈ outerWords s q y keep z, p w

theorem outer_card {ℓ s q y : ℕ} (keep : Word ℓ → Prop) (z : Fin (3^q)) :
    3^(s+q) * (outerWords s q y keep z).card ≤ 7 * 2^ℓ + 3^(s+q) := by
  let m := 3^(s+q)
  let A := outerWords s q y keep z
  let f (w : Word ℓ) := offset w / m
  have hi : Set.InjOn f (↑A : Set (Word ℓ)) := by
    intro v hv w hw he
    have hv' := (mem_filter.mp (show v ∈ outerWords s q y keep z from hv)).2
    have hw' := (mem_filter.mp (show w ∈ outerWords s q y keep z from hw)).2
    have hc : offset v % m = offset w % m :=
      Nat.ModEq.add_right_cancel' _ (hv'.2.2.2.trans hw'.2.2.2.symm)
    apply offset_injective v w (hv'.2.1.trans hw'.2.1.symm)
    change offset v / m = offset w / m at he
    have hh := Nat.mod_add_div (offset v) m
    rw [hc,he,Nat.mod_add_div] at hh
    exact hh.symm
  have hs : A.image f ⊆ range (7 * 2^ℓ / m + 1) := by
    intro i hi'
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hi'
    have hb := (mem_filter.mp (show w ∈ outerWords s q y keep z from hw)).2.1
    have he : offset w ≤ 7 * 2^ℓ := by
      exact_mod_cast (show (offset w : ℝ) ≤ 7 * (2:ℝ)^ℓ by
        linarith only [safe_offset w hb,show (0:ℝ) ≤ (2:ℝ)^ℓ by positivity])
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right he))
  have hcard := card_le_card hs
  rw [card_image_of_injOn hi,card_range] at hcard
  refine (Nat.mul_le_mul_left m hcard).trans ?_
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le (7 * 2^ℓ) m) _

theorem outer_bound {ℓ s q y : ℕ} (keep : Word ℓ → Prop) (p : Word ℓ → ℝ)
    (hp : ∀ w, 0 ≤ p w ∧ p w ≤ 1) (hlen : 3^(s+q) ≤ 2^ℓ) (z : Fin (3^q)) :
    0 ≤ outerWeight s q y keep p z ∧ outerWeight s q y keep p z ≤ 8 := by
  have hcard : 3^(s+q) * (outerWords s q y keep z).card ≤ 8 * 2^ℓ := by
    have hh := outer_card (s := s) (y := y) keep z
    omega
  have hr : (3:ℝ)^(s+q) * ((outerWords s q y keep z).card : ℝ) ≤ 8 * (2:ℝ)^ℓ := by
    exact_mod_cast hcard
  unfold outerWeight
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun w _ => (hp w).1),?_⟩
  calc
    _ ≤ ((3:ℝ)^(s+q) / 2^ℓ) * ∑ _w ∈ outerWords s q y keep z, (1:ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => (hp w).2) (by positivity)
    _ ≤ 8 := by
      rw [sum_const,nsmul_eq_mul,mul_one,div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr hr

theorem outer_length {r t ℓ : ℕ} (hrt : r ≤ t) (htr : 100*t ≤ 101*r)
    (hℓ : 321*r ≤ 200*ℓ) : 3^(805*r/1000+remaining r t) ≤ 2^ℓ := by
  rw [show 805*r/1000+remaining r t = t by unfold remaining; omega]
  have h : 397*t ≤ 250*ℓ := by omega
  have hp : ((3:ℕ)^t)^250 ≤ (2^ℓ)^250 := by
    calc
      _ = ((3:ℕ)^250)^t := by rw [← pow_mul,← pow_mul,Nat.mul_comm t 250]
      _ ≤ ((2:ℕ)^397)^t := Nat.pow_le_pow_left (by norm_num) _
      _ = (2:ℕ)^(397*t) := (pow_mul _ _ _).symm
      _ ≤ (2:ℕ)^(250*ℓ) := Nat.pow_le_pow_right (by decide) h
      _ = _ := by rw [Nat.mul_comm 250 ℓ,pow_mul]
  exact le_of_not_gt fun h' => hp.not_gt (pow_lt_pow_left₀ h' (Nat.zero_le _) (by decide))

#print axioms safe_offset
#print axioms outer_bound
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end

noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem outer_lift {s q x c : ℕ} (h : x ≡ c [MOD 3^s]) :
    ∃! z : Fin (3^q), c + 3^s*z.val ≡ x [MOD 3^(s+q)] := by
  let m := 3^s
  let f : Fin (3^q) → Fin (3^q) := fun z =>
    ⟨(z.val + c/m) % 3^q, Nat.mod_lt _ (by positivity)⟩
  have hi : Function.Injective f := by
    intro v w he
    have hh : v.val + c/m ≡ w.val + c/m [MOD 3^q] := congrArg Fin.val he
    have he' : v.val ≡ w.val [MOD 3^q] := Nat.ModEq.add_right_cancel' _ hh
    exact Fin.ext (he'.eq_of_lt_of_lt v.isLt w.isLt)
  obtain ⟨z,hz⟩ := (Finite.injective_iff_bijective.mp hi).2
    ⟨(x/m) % 3^q, Nat.mod_lt _ (by positivity)⟩
  have he : z.val + c/m ≡ x/m [MOD 3^q] := congrArg Fin.val hz
  have hc : c + 3^s * z.val ≡ x [MOD 3^(s+q)] := by
    have hg := (he.mul_left' m).add_left (c % m)
    have hm : c % m = x % m := h.symm
    rw [show c % m + m * (z.val + c/m) = c + m*z.val by
      rw [Nat.mul_add,Nat.add_comm (m*z.val),← Nat.add_assoc,Nat.mod_add_div],
      hm,Nat.mod_add_div] at hg
    rw [pow_add]
    exact hg
  refine ⟨z,hc,?_⟩
  intro u hu
  have hh := hu.trans hc.symm
  rw [pow_add,Nat.add_comm c (3^s*u.val),Nat.add_comm c (3^s*z.val)] at hh
  have he' : u.val ≡ z.val [MOD 3^q] :=
    Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^s ≠ 0)
      (Nat.ModEq.add_right_cancel' _ hh)
  exact Fin.ext (he'.eq_of_lt_of_lt u.isLt z.isLt)

private theorem outer_restrict {s q x c : ℕ} {z : Fin (3^q)}
    (h : c + 3^s*z.val ≡ x [MOD 3^(s+q)]) : x ≡ c [MOD 3^s] := by
  rw [pow_add] at h
  have hs := (h.of_dvd (dvd_mul_right (3^s) (3^q))).symm
  rwa [Nat.modEq_add_modulus_mul_iff] at hs

theorem outer_mean {ℓ s q y : ℕ} (keep : Word ℓ → Prop) (p : Word ℓ → ℝ) :
    residueMean (outerWeight s q y keep p) =
      ((3:ℝ)^s / 2^ℓ) * ∑ w ∈ univ.filter (fun w : Word ℓ =>
        PairSafe w ∧ wt w = s ∧ keep w ∧ OnClass s y w), p w := by
  have hh : (∑ z : Fin (3^q), ∑ w ∈ outerWords s q y keep z, p w) =
      ∑ w ∈ univ.filter (fun w : Word ℓ =>
        PairSafe w ∧ wt w = s ∧ keep w ∧ OnClass s y w), p w := by
    simp only [outerWords,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro w _
    by_cases hw : PairSafe w ∧ wt w = s ∧ keep w ∧ OnClass s y w
    · obtain ⟨z,hz,hu⟩ := outer_lift (q := q) (show 2^ℓ*y ≡ offset w [MOD 3^s] from hw.2.2.2)
      rw [if_pos hw, sum_eq_single_of_mem z (mem_univ z)]
      · exact if_pos ⟨hw.1,hw.2.1,hw.2.2.1,hz⟩
      · intro u _ hne
        exact if_neg (fun h => hne (hu u h.2.2.2))
    · rw [if_neg hw]
      refine sum_eq_zero fun z _ => if_neg ?_
      exact fun h => hw ⟨h.1,h.2.1,h.2.2.1,outer_restrict (z := z) h.2.2.2⟩
  unfold residueMean outerWeight
  rw [← mul_sum,hh,Nat.cast_pow,Nat.cast_ofNat,pow_add (3:ℝ)]
  field_simp <;> ring

theorem outer_mean_le {ℓ s q y : ℕ} (keep : Word ℓ → Prop) (p : Word ℓ → ℝ)
    (_hp : ∀ w, 0 ≤ p w) :
    residueMean (outerWeight s q y keep p) ≤
      ((3:ℝ)^s / 2^ℓ) * ∑ w ∈ univ.filter (fun w : Word ℓ =>
        PairSafe w ∧ wt w = s ∧ keep w ∧ OnClass s y w), p w :=
  (outer_mean keep p).le

#print axioms outer_mean
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
