import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
The Farey minimum (1) and the anchor equivalence (65).
The supplied rational readouts are indexed by the cap index j, so a schedule
of determinant orders is composed with the readout before applying BX32.
-/

namespace KThetaAnchor.Anchor
noncomputable section

/-- Admissible integer errors, scaled by the cap. -/
def errors (B : ℤ) (x : ℝ) : Set ℝ :=
  {y | ∃ p q : ℤ, 1 ≤ q ∧ q ≤ B ∧ y = (B : ℝ) * |(q : ℝ) * x - (p : ℝ)|}

def score (B : ℤ) (x : ℝ) : ℝ := sInf (errors B x)

structure Pair (B : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  hb : 1 ≤ b
  hd : 1 ≤ d
  hbB : b ≤ B
  hdB : d ≤ B
  gap : B < b + d
  det : b*c - a*d = 1

variable {B : ℤ} {x : ℝ}

def Pair.left (F : Pair B) (x : ℝ) : ℝ := (F.b : ℝ) * x - F.a

def Pair.right (F : Pair B) (x : ℝ) : ℝ := (F.c : ℝ) - F.d * x

def Pair.Inside (F : Pair B) (x : ℝ) : Prop := 0 < F.left x ∧ 0 < F.right x

theorem Pair.normalize (F : Pair B) (x : ℝ) :
    (F.b : ℝ) * F.right x + (F.d : ℝ) * F.left x = 1 := by
  have h : (F.b : ℝ) * F.c - (F.a : ℝ) * F.d = 1 := by exact_mod_cast F.det
  unfold Pair.left Pair.right
  linear_combination h

private theorem mixed_signs (F : Pair B) {p q : ℤ} (hq : 1 ≤ q) (hqB : q ≤ B) :
    (1 ≤ F.c*q - F.d*p ∧ F.b*p - F.a*q ≤ 0) ∨
    (F.c*q - F.d*p ≤ 0 ∧ 1 ≤ F.b*p - F.a*q) := by
  let s := F.c*q - F.d*p
  let t := F.b*p - F.a*q
  have hsum : F.b*s + F.d*t = q := by
    dsimp [s,t]
    linear_combination q * F.det
  change (1 ≤ s ∧ t ≤ 0) ∨ (s ≤ 0 ∧ 1 ≤ t)
  have hb : 0 ≤ F.b := le_trans (by decide : (0 : ℤ) ≤ 1) F.hb
  have hd : 0 ≤ F.d := le_trans (by decide : (0 : ℤ) ≤ 1) F.hd
  by_cases hs : 1 ≤ s
  · left
    refine ⟨hs, ?_⟩
    by_contra ht
    have ht' : 1 ≤ t := by omega
    linarith only [hsum, hqB, F.gap, mul_le_mul_of_nonneg_left hs hb,
      mul_le_mul_of_nonneg_left ht' hd]
  · right
    have hs' : s ≤ 0 := by omega
    refine ⟨hs', ?_⟩
    by_contra ht
    have ht' : t ≤ 0 := by omega
    linarith only [hsum, hq, mul_nonpos_of_nonneg_of_nonpos hb hs',
      mul_nonpos_of_nonneg_of_nonpos hd ht']

theorem Pair.lower (F : Pair B) (hi : F.Inside x) {p q : ℤ}
    (hq : 1 ≤ q) (hqB : q ≤ B) :
    min (F.left x) (F.right x) ≤ |(q : ℝ) * x - (p : ℝ)| := by
  let s : ℝ := (F.c : ℝ)*q - (F.d : ℝ)*p
  let t : ℝ := (F.b : ℝ)*p - (F.a : ℝ)*q
  have he : (q : ℝ) * x - p = s*F.left x - t*F.right x := by
    have h : (F.b : ℝ) * F.c - (F.a : ℝ) * F.d = 1 := by exact_mod_cast F.det
    dsimp [s,t,Pair.left,Pair.right]
    linear_combination ((p : ℝ) - (q : ℝ)*x) * h
  rw [he]
  rcases mixed_signs F (p := p) hq hqB with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · have hs' : 1 ≤ s := by dsimp [s]; exact_mod_cast hs
    have ht' : t ≤ 0 := by dsimp [t]; exact_mod_cast ht
    refine (min_le_left _ _).trans (le_trans ?_ (le_abs_self _))
    linarith only [mul_le_mul_of_nonneg_right hs' hi.1.le,
      mul_nonpos_of_nonpos_of_nonneg ht' hi.2.le]
  · have hs' : s ≤ 0 := by dsimp [s]; exact_mod_cast hs
    have ht' : 1 ≤ t := by dsimp [t]; exact_mod_cast ht
    refine (min_le_right _ _).trans (le_trans ?_ (neg_le_abs _))
    linarith only [mul_le_mul_of_nonneg_right ht' hi.2.le,
      mul_nonpos_of_nonpos_of_nonneg hs' hi.1.le]

private theorem score_le {p q : ℤ} (hq : 1 ≤ q) (hqB : q ≤ B) (x : ℝ) :
    score B x ≤ (B : ℝ) * |(q : ℝ) * x - p| := by
  have hB : 0 ≤ (B : ℝ) := by exact_mod_cast (show 0 ≤ B by omega)
  apply csInf_le _ (show (B : ℝ) * |(q : ℝ) * x - p| ∈ errors B x from
    ⟨p,q,hq,hqB,rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨p',q',_,_,rfl⟩
  exact mul_nonneg hB (abs_nonneg _)

/-- BX01, formula (1). Both endpoints attain their respective errors. -/
theorem BX01_min (F : Pair B) (hi : F.Inside x) :
    score B x = (B : ℝ) * min (F.left x) (F.right x) := by
  have hB : 0 ≤ (B : ℝ) := by
    exact_mod_cast ((show (0 : ℤ) ≤ 1 by decide).trans (F.hb.trans F.hbB))
  apply le_antisymm
  · have hl := score_le (p := F.a) F.hb F.hbB x
    have hr := score_le (p := F.c) F.hd F.hdB x
    rw [abs_of_pos (show 0 < (F.b : ℝ) * x - F.a from hi.1)] at hl
    rw [abs_sub_comm, abs_of_pos (show 0 < (F.c : ℝ) - F.d * x from hi.2)] at hr
    rcases le_total (F.left x) (F.right x) with h | h
    · rw [min_eq_left h]; exact hl
    · rw [min_eq_right h]; exact hr
  · apply le_csInf
    · exact ⟨_, F.a, F.b, F.hb, F.hbB, rfl⟩
    · rintro _ ⟨p,q,hq,hqB,rfl⟩
      exact mul_le_mul_of_nonneg_left (F.lower hi (p := p) hq hqB) hB

/-- Inserting a mediant increases the denominator sum by at least one.
The induction variable bounds the outstanding increase. -/
private theorem bracket_aux (hx : 0 < score B x) (k : ℕ) (a b c d : ℤ)
    (hb : 1 ≤ b) (hd : 1 ≤ d) (hbB : b ≤ B) (hdB : d ≤ B)
    (hdet : b*c-a*d=1) (hl : (a : ℝ) < b*x) (hr : (d : ℝ)*x < c)
    (hk : B < b+d+(k : ℤ)) : ∃ F : Pair B, F.Inside x := by
  induction k generalizing a b c d with
  | zero =>
    exact ⟨⟨a,b,c,d,hb,hd,hbB,hdB,by omega,hdet⟩, sub_pos.mpr hl, sub_pos.mpr hr⟩
  | succ k ih =>
    by_cases h : B < b+d
    · exact ⟨⟨a,b,c,d,hb,hd,hbB,hdB,h,hdet⟩, sub_pos.mpr hl, sub_pos.mpr hr⟩
    have hsum : 1 ≤ b+d := by omega
    have hcap : b+d ≤ B := le_of_not_gt h
    have hne : ((b+d : ℤ) : ℝ)*x ≠ ((a+c : ℤ) : ℝ) := by
      intro he
      have hh := hx.trans_le (score_le (p := a+c) hsum hcap x)
      rw [he, sub_self, abs_zero, mul_zero] at hh
      exact lt_irrefl _ hh
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact ih a b (a+c) (b+d) hb hsum hbB hcap
        (by linear_combination hdet) hl hh (by omega)
    · exact ih (a+c) (b+d) c d hsum hd hcap hdB
        (by linear_combination hdet) hh hr (by omega)

theorem bracket_of_positive (hB : 1 ≤ B) (hx : 0 < score B x) :
    ∃ F : Pair B, F.Inside x := by
  have hh : ((⌊x⌋ : ℤ) : ℝ) < x := by
    refine lt_of_le_of_ne (Int.floor_le x) ?_
    intro he
    have ht := hx.trans_le (score_le (p := ⌊x⌋) (q := 1) le_rfl hB x)
    rw [Int.cast_one, one_mul, he, sub_self, abs_zero, mul_zero] at ht
    exact lt_irrefl _ ht
  exact bracket_aux hx B.toNat ⌊x⌋ 1 (⌊x⌋+1) 1 le_rfl le_rfl hB hB
    (by ring) (by simpa using hh) (by simpa using Int.lt_floor_add_one x) (by omega)

def cap (j : ℕ) : ℤ := 144 * 4^j

theorem cap_ge_one (j : ℕ) : 1 ≤ cap j := by
  have hp : (0 : ℤ) < cap j := by unfold cap; positivity
  omega

/-- The uniform positive margin formulation of (H). -/
def H3 (x : ℝ) : Prop :=
  ∃ t : ℝ, 1/3 < t ∧ ∀ J : ℕ, ∃ j ≥ J, t < score (cap j) x

/-- An arithmetic test using only rational numbers. -/
def test (F : Pair B) (h : ℕ) (l u : ℚ) : Prop :=
  1/3 + 1/(h : ℚ) < (B : ℚ) * ((F.b : ℚ)*l - F.a) ∧
  1/3 + 1/(h : ℚ) < (B : ℚ) * ((F.c : ℚ) - F.d*u)

def Witnesses (l u : ℕ → ℚ) : Prop :=
  ∃ h : ℕ, 7 ≤ h ∧ ∀ J : ℕ, ∃ j ≥ J, ∃ F : Pair (cap j), test F h (l j) (u j)

def Close (B : ℤ) (x : ℝ) (l u : ℚ) (ε : ℝ) : Prop :=
  (l : ℝ) ≤ x ∧ x ≤ (u : ℝ) ∧ (B : ℝ)^2 * (x-l) < ε ∧ (B : ℝ)^2 * (u-x) < ε

/-- The input from the determinant need only provide a shrinking enclosure
on the scale of the square of the cap. -/
def Readout (x : ℝ) (l u : ℕ → ℚ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, Close (cap j) x (l j) (u j) ε

/-- The explicit late error in section 32 suffices for the shrinking
enclosure hypothesis. -/
theorem readout_of_square_bound {l u : ℕ → ℚ}
    (h : ∃ J : ℕ, ∀ j ≥ J, Close (cap j) x (l j) (u j) (1 / ((j : ℝ)+2)^2)) :
    Readout x l u := by
  obtain ⟨J,hJ⟩ := h
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max J N, ?_⟩
  intro j hj
  obtain ⟨hl,hu,hl',hu'⟩ := hJ j ((le_max_left _ _).trans hj)
  have hn : (N : ℝ) ≤ j := by exact_mod_cast ((le_max_right J N).trans hj)
  have hj' : (j : ℝ) < ((j : ℝ)+2)^2 := by
    linarith only [sq_nonneg (j : ℝ), (show (0 : ℝ) ≤ j by positivity)]
  have hsmall : 1 / ((j : ℝ)+2)^2 < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < ((j : ℝ)+2)^2)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp ((hN.trans_le hn).trans hj')
  exact ⟨hl,hu,hl'.trans hsmall,hu'.trans hsmall⟩

def threshold (h : ℕ) : ℝ := 1/3 + 1/(h : ℝ)

theorem test_real (F : Pair B) (h : ℕ) (l u : ℚ) :
    test F h l u ↔ threshold h < (B : ℝ)*F.left l ∧
      threshold h < (B : ℝ)*F.right u := by
  unfold test threshold Pair.left Pair.right
  have hcast (a b : ℚ) : a < b ↔ (a : ℝ) < (b : ℝ) := by
    constructor <;> intro ha <;> exact_mod_cast ha
  rw [hcast, hcast]
  push_cast <;> rfl

private theorem threshold_gt {h : ℕ} (hh : 7 ≤ h) : 1/3 < threshold h := by
  have hp : 0 < h := by omega
  unfold threshold
  exact lt_add_of_pos_right _ (by positivity)

private theorem threshold_below {t : ℝ} (ht : 1/3 < t) :
    ∃ h : ℕ, 7 ≤ h ∧ threshold h < t := by
  have ht' : 0 < t - 1/3 := sub_pos.mpr ht
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (t - 1/3))
  let h := k + 7
  have hh : 7 ≤ h := by dsimp [h]; omega
  have hp : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have he : 1 / (t - 1/3) < (h : ℝ) :=
    hk.trans_le (by exact_mod_cast (show k ≤ h by dsimp [h]; omega))
  have hs : 1 / (h : ℝ) < t - 1/3 := by
    apply (div_lt_iff₀ hp).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ ht').mp he
  exact ⟨h,hh,by unfold threshold; linarith only [hs]⟩

theorem score_of_test {h : ℕ} {l u : ℚ} (F : Pair B) (hh : 7 ≤ h)
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) (ht : test F h l u) :
    threshold h < score B x := by
  have hB : 0 < (B : ℝ) := by
    exact_mod_cast ((show (0 : ℤ) < 1 by decide).trans_le (F.hb.trans F.hbB))
  have hb : 0 ≤ (F.b : ℝ) := by
    exact_mod_cast ((show (0 : ℤ) ≤ 1 by decide).trans F.hb)
  have hd : 0 ≤ (F.d : ℝ) := by
    exact_mod_cast ((show (0 : ℤ) ≤ 1 by decide).trans F.hd)
  obtain ⟨hl',hu'⟩ := (test_real F h l u).mp ht
  have hleft : threshold h < (B : ℝ)*F.left x :=
    hl'.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left hl hb) le_rfl) hB.le)
  have hright : threshold h < (B : ℝ)*F.right x :=
    hu'.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hu hd)) hB.le)
  have hpos : 0 < threshold h := (by norm_num : (0 : ℝ) < 1/3).trans (threshold_gt hh)
  have hi : F.Inside x := by
    constructor
    · by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hB.le (le_of_not_gt hn)))
        (hpos.trans hleft)
    · by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hB.le (le_of_not_gt hn)))
        (hpos.trans hright)
  rw [BX01_min F hi]
  rcases le_total (F.left x) (F.right x) with hle | hle
  · rw [min_eq_left hle]; exact hleft
  · rw [min_eq_right hle]; exact hright

private theorem test_of_score {h : ℕ} {l u : ℚ} {t : ℝ} (hB : 1 ≤ B)
    (ht : 0 < t) (hx : t < score B x) (hc : Close B x l u (t - threshold h)) :
    ∃ F : Pair B, test F h l u := by
  obtain ⟨F,hi⟩ := bracket_of_positive hB (ht.trans hx)
  have hp : 0 ≤ (B : ℝ) := by exact_mod_cast (show 0 ≤ B by omega)
  have hb : (F.b : ℝ) ≤ B := by exact_mod_cast F.hbB
  have hd : (F.d : ℝ) ≤ B := by exact_mod_cast F.hdB
  obtain ⟨hl,hu,hl',hu'⟩ := hc
  rw [BX01_min F hi] at hx
  refine ⟨F, (test_real F h l u).mpr ⟨?_,?_⟩⟩
  · have hs : t < (B : ℝ)*F.left x :=
      hx.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)
    have hbound := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hl)) hp
    unfold Pair.left at hs ⊢
    linear_combination hs + hl' + hbound
  · have hs : t < (B : ℝ)*F.right x :=
      hx.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)
    have hbound := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hu)) hp
    unfold Pair.right at hs ⊢
    linear_combination hs + hu' + hbound

/-- BX32. Both directions use one fixed margin on a cofinal set.
The theorem does not assert that the margin occurs. -/
theorem BX32 {l u : ℕ → ℚ} (hr : Readout x l u) : H3 x ↔ Witnesses l u := by
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨h,hh,hlt⟩ := threshold_below ht
    obtain ⟨J₀,hc⟩ := hr (t - threshold h) (sub_pos.mpr hlt)
    refine ⟨h,hh,?_⟩
    intro J
    obtain ⟨j,hj,hscore⟩ := hs (max J J₀)
    exact ⟨j,(le_max_left _ _).trans hj,
      test_of_score (cap_ge_one j) ((by norm_num : (0 : ℝ) < 1/3).trans ht)
        hscore (hc j ((le_max_right _ _).trans hj))⟩
  · rintro ⟨h,hh,hs⟩
    obtain ⟨J₀,hc⟩ := hr 1 one_pos
    refine ⟨threshold h,threshold_gt hh,?_⟩
    intro J
    obtain ⟨j,hj,F,hF⟩ := hs (max J J₀)
    obtain ⟨hl,hu,_⟩ := hc j ((le_max_right _ _).trans hj)
    exact ⟨j,(le_max_left _ _).trans hj,score_of_test F hh hl hu hF⟩

end
end KThetaAnchor.Anchor
