import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Boundary
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Join
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Transport

/-!
Comparison with exact terminal payments, at any fixed horizon.
The outer first hit, the two aligned blocks and the remaining word
use the same bit order throughout.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {r t ℓ d n h q j y s : ℕ}

theorem grow_plus (j y m k : ℕ) {ℓ : ℕ} (a : Word ℓ) :
    grow j y (m+k) a = ∑ u : Word m, grow j y k (attachWord u a) := by
  induction m generalizing ℓ with
  | zero =>
    rw [Nat.zero_add]
    simp [attachWord,Word,Fintype.card_fun]
  | succ m ih =>
    rw [Nat.succ_add,grow,ih,ih,CollatzUniformPrefixBound.sum_cons]
    simp only [attach_cons,sum_add_distrib]

private theorem grow_three (j y h n d : ℕ) (a : Word ℓ) :
    grow j y (d+(n+h)) a =
      ∑ u : Word n, ∑ v : Word h, ∑ w : Word d,
        exactPay j y (attachWord w (attachWord u (attachWord v a))) := by
  rw [show d+(n+h) = h+(n+(d+0)) by omega,grow_plus]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [grow_plus]
  refine sum_congr rfl fun u _ => ?_
  rw [grow_plus]
  exact sum_congr rfl fun _ _ => by rw [grow]

theorem outer_class {m : ℕ} (a : Word ℓ) (v : Word m) (hs : s ≤ wt a)
    (he : OnClass (s+j) y (attachWord v a)) : OnClass s y a := by
  have hh : 2^(ℓ+m)*y ≡ offset (attachWord v a) [MOD 3^s] :=
    Nat.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_add_right s j)) he
  rw [attach_offset,pow_add (2:ℕ),show 2^ℓ * 2^m * y = 2^m * (2^ℓ*y) by ring] at hh
  have hz : 3^wt a * offset v ≡ 0 [MOD 3^s] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 3 hs) _)
  have hc := hh.trans (hz.add_left (2^m * offset a))
  rw [Nat.add_zero] at hc
  exact Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left s).pow_right m).gcd_eq_one hc

private theorem outer_zero (a : Word ℓ) (hs : wt a = s)
    (ha : ¬(PairSafe a ∧ OnClass s y a)) (j k : ℕ) : grow (s+j) y k a = 0 := by
  rw [← Nat.add_zero k, grow_plus]
  refine sum_eq_zero fun w _ => ?_
  rw [grow,exactPay]
  exact if_neg fun he => ha ⟨((attach_safe w a).mp he.1).1,outer_class a w hs.ge he.2⟩

def blockOffset (u : Word n) (v : Word h) (w : Word d) :=
  2^d * jointCode u v + 3^(wt u + wt v) * offset w

def downTo (j : ℕ) (z : Fin (3^q)) : Fin (3^j) :=
  ⟨z.val % 3^j,Nat.mod_lt _ (by positivity)⟩

private theorem terminal_class (a : Word ℓ) (hs : wt a = s) (hc : OnClass s y a)
    (hj : j ≤ q) (u : Word n) (v : Word h) (w : Word d) :
    OnClass (s+j) y (attachWord w (attachWord u (attachWord v a))) ↔
      blockOffset u v w % 3^j =
        (downTo j (phasePerm q (d+(n+h)) (endpoint s q y a))).val := by
  change _ ↔ blockOffset u v w % 3^j = (phasePerm q (d+(n+h)) (endpoint s q y a)).val % 3^j
  rw [endpoint_matches (D := d+(n+h)) hc hj]
  unfold OnClass blockOffset
  rw [attach_row_offset,hs,show ℓ+h+n+d = ℓ+(d+(n+h)) by omega]

/-- The factor 3^s/2^ℓ is outside the normalized suffix density. -/
theorem row_payment (A : Aligned r t ℓ) (a : Word ℓ) (ha : PairSafe a)
    (hs : wt a = 805*r/1000) (hc : OnClass (805*r/1000) y a)
    (hj : j ≤ remaining r t) (d : ℕ) :
    grow (805*r/1000+j) y (d+rowBits r t ℓ) a =
    (3:ℝ)^(805*r/1000) / 2^ℓ * densityAt A d j
      (downTo j (phasePerm (remaining r t) (d+rowBits r t ℓ)
        (endpoint (805*r/1000) (remaining r t) y a))) := by
  unfold densityAt rawDensity rowBits
  rw [grow_three, Nat.cast_pow, Nat.cast_ofNat]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  let z := downTo j (phasePerm (remaining r t) (d+rowBits r t ℓ)
    (endpoint (805*r/1000) (remaining r t) y a))
  have ht := terminal_class a hs hc hj u v w
  rw [attach_row_pay A a u v w ha hs]
  simp only [Fin.ext_iff]
  let full := attachWord w (attachWord u (attachWord v a))
  have eqv : OnClass (805*r/1000+j) y full ↔ blockOffset u v w % 3^j = z.val := ht
  change exactPay (805*r/1000+j) y full =
    (3:ℝ)^(805*r/1000) / 2^ℓ * ((3:ℝ)^j *
      (if blockOffset u v w % 3^j = z.val then
        (if PairSafe full then 1 / 2^(d + rowBits r t ℓ) else 0) else 0))
  rw [exactPay]
  by_cases h₁ : PairSafe full
  · by_cases h₂ : OnClass (805*r/1000+j) y full
    · rw [if_pos ⟨h₁,h₂⟩,if_pos (eqv.mp h₂),if_pos h₁]
      unfold rowBits
      simp only [pow_add]
      field_simp <;> ring
    · rw [if_neg (fun h => h₂ h.2),if_neg (mt eqv.mpr h₂),mul_zero,mul_zero]
  · simp [h₁]

private theorem hit_weight {s ℓ : ℕ} (a : Word ℓ) (hh : firstHit s a) : wt a = s := by
  cases ℓ with
  | zero => exact (show False from hh).elim
  | succ ℓ => exact hh.1

theorem price_first_hit (A : Aligned r t ℓ) {N : ℕ} (hN : origin r t ℓ ≤ N)
    (hj : j ≤ remaining r t) (y : ℕ) :
    let d := N-origin r t ℓ
    residueMean (fun z => outerAt r t y ℓ d z * densityAt A d j (downTo j z)) =
      newly (805*r/1000) (805*r/1000+j) y N ℓ := by
  let d := N-origin r t ℓ
  have he : N-ℓ = d+rowBits r t ℓ := by
    unfold d
    unfold origin at hN ⊢
    omega
  change residueMean (fun z => outerAt r t y ℓ d z * densityAt A d j (downTo j z)) = _
  unfold outerAt
  rw [transport (D := d+rowBits r t ℓ) (firstHit (ℓ := ℓ) (805*r/1000))
      (fun z => densityAt A d j (downTo j z)), mul_sum, newly,he]
  refine sum_congr rfl fun a _ => ?_
  by_cases hh : firstHit (805*r/1000) a
  · have hs := hit_weight a hh
    rw [if_pos hh]
    by_cases h : PairSafe a ∧ OnClass (805*r/1000) y a
    · rw [if_pos ⟨h.1,hs,hh,h.2⟩]
      exact (row_payment A a h.1 hs h.2 hj d).symm
    · rw [if_neg (fun hw => h ⟨hw.1,hw.2.2.2⟩),mul_zero,outer_zero a hs h]
  · simp [hh]

#print axioms row_payment
#print axioms price_first_hit
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
