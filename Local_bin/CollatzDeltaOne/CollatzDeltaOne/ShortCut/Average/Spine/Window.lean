import CollatzDeltaOne.ShortCut.Average.Spine.Suffix
import CollatzDeltaOne.ShortCut.Average.Spine.Seed

/-! A fixed length word certifies a seed whenever the two time
checks, the terminal count check and the full offset check succeed. -/
namespace CollatzDeltaOne.ShortCut.Average
open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem first_cross_at {n k u : ℕ} (w : Word n) (hk : 0 < k)
    (ht : k ≤ u) (hn : u ≤ n) (hw : k ≤ wt (suffix w u))
    (hm : ∀ i, i < u → wt (suffix w i) < k) : suffix w u ∈ hitWords u k := by
  cases u with
  | zero => omega
  | succ u =>
    let v := suffix w (u+1)
    have htail : Fin.tail v = suffix w u := by
      have hh' (x : Word (u+1)) : Fin.tail x = suffix x u := by
        obtain ⟨⟨b,z⟩,rfl⟩ := (firstBit u).surjective x
        have he : Fin.tail (firstBit u (b,z)) = z :=
          congrArg Prod.snd ((firstBit u).symm_apply_apply (b,z))
        exact he.trans ((suffix_cons b z le_rfl).trans (suffix_self z)).symm
      exact (hh' v).trans (suffix_suffix w (Nat.le_succ u) hn)
    have hprev : wt (Fin.tail v) < k := by rw [htail]; exact hm u (Nat.lt_succ_self u)
    change k ≤ wt v at hw
    have hv : wt v = wt (Fin.tail v) + (v 0).toNat := by rw [wt]
    have hb : v 0 = true := by
      cases he' : v 0 with
      | false => rw [he', Bool.toNat_false] at hv; omega
      | true => rfl
    rw [hb, Bool.toNat_true] at hv
    have heq : wt v = k := by omega
    exact mem_filter.mpr ⟨mem_univ _,heq,0,rfl,hb⟩

private theorem first_cross {n k : ℕ} (w : Word n) (hk : 0 < k) (h : k ≤ wt w) :
    ∃ t, k ≤ t ∧ t ≤ n ∧ suffix w t ∈ hitWords t k := by
  have hh : ∃ t, t ≤ n ∧ k ≤ wt (suffix w t) :=
    ⟨n,le_rfl,by rw [suffix_self]; exact h⟩
  let t := Nat.find hh
  have hs : t ≤ n ∧ k ≤ wt (suffix w t) := Nat.find_spec hh
  have ht := hs.2.trans (wt_le (suffix w t))
  have hm : ∀ i, i < t → wt (suffix w i) < k := by
    intro i hi
    exact lt_of_not_ge fun hg => Nat.find_min hh hi ⟨hi.le.trans hs.1,hg⟩
  exact ⟨t,ht,hs.1,first_cross_at w hk ht hs.1 hs.2 hm⟩

theorem window_hit {n b k l u : ℕ} (w : Word n) (hb : b ≤ k) (hk : 0 < k)
    (hl : l ≤ n) (hu : u ≤ n) (hdl : 2*b ≤ l + radius) (hdu : u ≤ 2*b + radius)
    (hlo : wt (suffix w l) < b) (hhi : b ≤ wt (suffix w u))
    (hfull : k ≤ wt w) (hz : offset w ≤ 8*2^n) :
    ∃ t ∈ Ico k (n+1), suffix w t ∈ seedWords b k t := by
  obtain ⟨t,hkt,ht,hw⟩ := first_cross w hk hfull
  have hwk : wt (suffix w t) = k := (mem_filter.mp hw).2.1
  have hh : ∃ p, p ≤ n ∧ b ≤ wt (suffix w p) := ⟨u,hu,hhi⟩
  let p := Nat.find hh
  have hp : p ≤ n ∧ b ≤ wt (suffix w p) := Nat.find_spec hh
  have hpu : p ≤ u := Nat.find_min' hh ⟨hu,hhi⟩
  have hpt : p ≤ t := Nat.find_min' hh ⟨ht,by rw [hwk]; exact hb⟩
  have hlp : l < p := by
    exact lt_of_not_ge fun h => (not_lt_of_ge
      (hp.2.trans (suffix_wt_mono w h hl))) hlo
  obtain ⟨a,ha,he⟩ := word_start (suffix w t)
  have heq (i : ℕ) (hi : i ≤ t) :
      parityWord i (orbit (t-i) a) = suffix w i := by
    rw [← suffix_parity a hi, he, suffix_suffix w hi ht]
  have hwc (i : ℕ) (hi : i ≤ t) :
      reverseCount t a i = wt (suffix w i) := by
    unfold reverseCount
    rw [eq_record, ← parityWord_wt, heq i hi]
  refine ⟨t,mem_Ico.mpr ⟨hkt,Nat.lt_succ_of_le ht⟩,mem_filter.mpr
    ⟨hw,a,ha,he,p,mem_range.mpr (Nat.lt_succ_of_le hpt),?_,?_,hpu.trans hdu,?_,?_⟩⟩
  · rw [hwc p hpt]
    exact hp.2
  · intro i hi
    have hip : i < p := mem_range.mp hi
    rw [hwc i (hip.le.trans hpt)]
    exact lt_of_not_ge fun hg => Nat.find_min hh hip ⟨hip.le.trans hp.1,hg⟩
  · exact hdl.trans (Nat.add_le_add_right hlp.le _)
  · rw [heq p hpt]
    exact suffix_offset w hp.1 hz

/-- Summing over the unused forward head bits simply multiplies the mass. -/
theorem sum_suffix {p n : ℕ} (hp : p ≤ n) (f : Word p → ℝ) :
    (∑ w : Word n, f (suffix w p)) = (2:ℝ)^(n-p) * ∑ v : Word p, f v := by
  induction n, hp using Nat.le_induction with
  | base => simp [suffix_self]
  | succ n h ih =>
    rw [CollatzUniformPrefixBound.sum_cons n]
    simp only [suffix_cons _ _ h, sum_add_distrib, ih]
    rw [show n+1-p = n-p+1 by omega, pow_succ]
    ring

end
end CollatzDeltaOne.ShortCut.Average
