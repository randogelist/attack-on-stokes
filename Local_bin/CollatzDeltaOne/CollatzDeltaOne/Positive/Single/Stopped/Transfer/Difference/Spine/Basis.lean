import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Assemble
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Chain
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Low
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.High

namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem slot_limits {t n r : ℕ} (ht : t+(2+n) ≤ r) :
    t+1+1+n ≤ r ∧ t+1 < r ∧ t < r := by omega

private theorem slot_top (f H : ℕ) : f+68*H+H+H = f+70*H := by omega

theorem difference_block {t f : ℕ} (ht : t+blockLen ≤ rankLen)
    {u : ℤ} (hu : u % 3 ≠ 0) (z : ℤ) :
    ∃ a b : ℤ, Segment t blockLen f (f+70*L) a ∧ Segment t blockLen f (f+70*L) b ∧
      a ≡ (3:ℤ)^t*u [ZMOD (3:ℤ)^rankLen] ∧
      a-b ≡ (3:ℤ)^rankLen*z [ZMOD (3:ℤ)^(rankLen+Q)] := by
  have limits := slot_limits (t := t) (n := 68*12288) (r := rankLen) ht
  have ht' := limits.1
  obtain ⟨x,y,hx,hy,hxy⟩ :=
    lowDiff (t := t+1) (f := f+68*L) (m := rankLen) (b := chunk) (H := L)
      limits.2.1 low_window z
  have hz := Int.modEq_iff_dvd.mp hxy
  obtain ⟨a,b,ha,hb,hab⟩ := chainDiff (t := t+1+1) (f := f) (H := L) (chunk := chunk)
    (rankLen := rankLen) (@highDiff) ht' hz
  have h₀ : f ≤ f+68*L := Nat.le_add_right _ _
  have h₁ : f+68*L ≤ f+68*L+L := Nat.le_add_right _ _
  have hs : 2*3^rankLen+2 ≤ L := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (Nat.le_add_right rankLen chunk)
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 hp) (Nat.le_refl 2)).trans low_window
  obtain ⟨c,hc,hd,he⟩ := control (t := t) (m := rankLen) (H := L)
    (lo := f) (f := f+68*L+L) (n := 1+68*12288) limits.2.2 hs (h₀.trans h₁) hu
    (hx.join ha h₀ h₁) (hy.join hb h₀ h₁)
  rw [slot_top f L, ← Nat.add_assoc 1 1 (68*12288)] at hc hd
  refine ⟨_,_,hc,hd,he,?_⟩
  have hq : Q ≤ 69*chunk := by unfold Q chunk; decide
  apply Int.modEq_iff_dvd.mpr
  rw [show (3:ℤ)^rankLen*z - (c+(x+a)-(c+(y+b))) =
    (3:ℤ)^rankLen*z - (x-y) - (a-b) by abel]
  exact (pow_dvd_pow (3:ℤ) (Nat.add_le_add (Nat.le_refl rankLen) hq)).trans
    (Int.modEq_iff_dvd.mp hab)

private theorem size_power {q n : ℕ} (h : 2*q < n) :
    (3:ℕ)^q < 2^n := by
  refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

/-- All but the first target are multiples of 3. The first target is
whatever is still needed, and is a unit. -/
private theorem split_target {x : ℤ} (hx : x % 3 ≠ 0) :
    ∃ T : ℕ → ℤ, (∑ i ∈ range 100, T i) = x ∧
      ∀ i < 100, ∃ u : ℤ, u % 3 ≠ 0 ∧ T i = (3:ℤ)^(i*blockLen)*u := by
  let S := (range 100).erase 0
  let g (i : ℕ) := (3:ℤ)^(i*blockLen)
  let a := ∑ i ∈ S, g i
  have h₃ : (3:ℤ) ∣ a := by
    refine dvd_sum fun i hi => dvd_pow_self 3
      (Nat.mul_ne_zero (mem_erase.mp hi).1 (by unfold blockLen; decide))
  let T (i : ℕ) := if i = 0 then x-a else g i
  refine ⟨T,?_,?_⟩
  · have hh : ∑ i ∈ S, T i = a := by
      exact sum_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
    rw [← add_sum_erase _ _ (mem_range.mpr (by decide : 0 < 100))]
    change x-a+(∑ i ∈ S, T i) = x
    rw [hh,sub_add_cancel]
  · intro i _
    by_cases h : i = 0
    · subst i
      obtain ⟨w,hw⟩ := h₃
      refine ⟨x-a,by rw [hw]; omega,?_⟩
      simp only [T,if_true,Nat.zero_mul,pow_zero,one_mul]
    · exact ⟨1,by decide,by simp only [T,if_neg h,g,mul_one]⟩

theorem unit_segment {x : ℤ} (hx : x % 3 ≠ 0) :
    ∃ a : ℤ, Segment 0 rankLen 0 (100*(70*L)) a ∧
      a ≡ x [ZMOD (3:ℤ)^(rankLen+Q)] := by
  obtain ⟨T,hT,ht⟩ := split_target hx
  have size := size_power (q := Q) (n := 2^50) (by unfold Q; decide)
  have hb (i : ℕ) (hi : i < 100) (z : ℤ) :
      ∃ a b : ℤ, Segment (i*blockLen) blockLen ((99-i)*(70*L)) ((100-i)*(70*L)) a ∧
        Segment (i*blockLen) blockLen ((99-i)*(70*L)) ((100-i)*(70*L)) b ∧
        a ≡ T i [ZMOD (3:ℤ)^rankLen] ∧
        a-b ≡ (3:ℤ)^rankLen*z [ZMOD (3:ℤ)^(rankLen+Q)] := by
    obtain ⟨u,hu,he⟩ := ht i hi
    have hlo : i*blockLen+blockLen ≤ rankLen := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right blockLen (show i+1 ≤ 100 from hi)
    rw [he,show (100-i)*(70*L) = (99-i)*(70*L)+70*L by
      rw [show 100-i = 99-i+1 by omega,Nat.succ_mul]]
    exact difference_block (t := i*blockLen) (f := (99-i)*(70*L)) hlo hu z
  obtain ⟨a,ha,he⟩ := assemble (M := blockLen) (H := 70*L) (m := rankLen) (q := Q) size T hb
  rw [hT] at he
  exact ⟨a,ha,he⟩

private theorem target_unit (s r : ℕ) (hr : 0 < r) (z : ℤ) :
    ((2:ℤ)^s * 4 - 3^r*z) % 3 ≠ 0 := by
  have h₃ : (3:ℤ) ∣ 3^r*z := dvd_mul_of_dvd_left (dvd_pow_self 3 hr.ne') _
  have hu : (2:ℤ)^s % 3 ≠ 0 := by
    induction s with
    | zero => decide
    | succ s ih => rw [pow_succ]; omega
  obtain ⟨w,hw⟩ := h₃
  rw [hw]
  omega

private theorem undo_residue {x y m a : ℕ} {z : ℤ}
    (h : z ≡ (x:ℤ) - y [ZMOD (m:ℤ)]) (ha : (a:ℤ) = z) :
    x ≡ y + a [MOD m] := by
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_add,ha]
  have hh := h.symm.add_left (y:ℤ)
  rw [show (y:ℤ) + ((x:ℤ)-(y:ℤ)) = (x:ℤ) by abel] at hh
  exact hh

private theorem match_residue {s r q w a : ℕ} {z : ℤ}
    (h : z ≡ (2:ℤ)^s*4 - 3^r*w [ZMOD (3:ℤ)^(r+q)]) (ha : (a:ℤ) = z) :
    2^s*4 ≡ 3^r*w + a [MOD 3^(r+q)] := by
  refine undo_residue (z := z) ?_ ha
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

/-- The finite word cover has no row, support, or collision premise. -/
theorem difference_cover : GoodPaths.Schedule.WordCover Q (Q*L) := by
  intro w
  have hr : 0 < rankLen := by unfold rankLen blockLen; decide
  obtain ⟨z,hz,he⟩ := unit_segment (target_unit (Q*L) rankLen hr w.val)
  obtain ⟨a,ha,hd,hz'⟩ := hz.natValue
  have hsize : 100*(70*L) ≤ Q*L := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right L (show 100*70 ≤ Q by unfold Q; decide)
  obtain ⟨v,hv,ho,hpol⟩ := encode a (fun i => (ha i).trans_le hsize) hd
  refine ⟨v,hv,?_⟩
  unfold GoodPaths.Schedule.Matches
  rw [hv,ho,hpol]
  change 2^(Q*L)*4 ≡ 3^rankLen*w.val + polynomial a [MOD 3^(rankLen+Q)]
  exact match_residue (s := Q*L) (r := rankLen) (q := Q) (w := w.val) he hz'

end CollatzDeltaOne.Positive.Single.Steering
