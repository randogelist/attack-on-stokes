import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Farey

/-!
BX08. An integer determinant gives a strict dichotomy at the two
prescribed anchors. The cofinal input is precisely the quarter bound
of BX06. No distribution or independence assumption is used.
-/
namespace KThetaAnchor.TwoAnchors
open KThetaAnchor.Anchor
noncomputable section

def capFour (j : ℕ) : ℤ := 256 * 4^j

theorem caps (j : ℕ) : cap j ≤ capFour j ∧ capFour j ≤ cap (j+1) := by
  have h : (0 : ℤ) < 4^j := by positivity
  unfold capFour cap
  rw [pow_succ]
  constructor <;> linarith only [h]

theorem scale (j : ℕ) : (capFour j : ℝ) = (16/9 : ℝ) * (cap j : ℝ) := by
  unfold capFour cap
  push_cast
  ring

structure Best (x : ℝ) (B : ℤ) where
  p : ℤ
  q : ℤ
  hq : 1 ≤ q
  upper : q ≤ B
  err : ℝ
  pos : 0 < err
  exactErr : |(q : ℝ)*x - p| = err
  score_eq : score B x = (B : ℝ)*err
  lower : ∀ a b : ℤ, 1 ≤ b → b ≤ B → err ≤ |(b : ℝ)*x - a|

variable {x : ℝ} {B : ℤ}

theorem best_exists (hb : 1 ≤ B) (h : 0 < score B x) : Nonempty (Best x B) := by
  obtain ⟨F,hi⟩ := bracket_of_positive hb h
  have hs := BX01_min F hi
  rcases le_total (F.left x) (F.right x) with hl | hr
  · rw [min_eq_left hl] at hs
    refine ⟨⟨F.a, F.b, F.hb, F.hbB, F.left x, hi.1, abs_of_pos hi.1, hs, ?_⟩⟩
    intro a b hb' hB
    simpa only [min_eq_left hl] using F.lower hi (p := a) hb' hB
  · rw [min_eq_right hr] at hs
    refine ⟨⟨F.c, F.d, F.hd, F.hdB, F.right x, hi.2, ?_, hs, ?_⟩⟩
    · rw [abs_sub_comm]
      exact abs_of_pos hi.2
    · intro a b hb' hB
      simpa only [min_eq_right hr] using F.lower hi (p := a) hb' hB

private theorem strict_change {j : ℕ} (P : Best x (cap j)) (Q : Best x (capFour j))
    (h : Q.err < P.err) :
    1 < (capFour j : ℝ)*P.err + (cap j : ℝ)*Q.err := by
  have hq : P.q < Q.q := by
    by_contra hn
    have hc := P.lower Q.p Q.q Q.hq ((le_of_not_gt hn).trans P.upper)
    rw [Q.exactErr] at hc
    exact (not_lt.mpr hc) h
  have hp : (0 : ℝ) < P.q := by exact_mod_cast (show 0 < P.q from P.hq)
  have hq' : (P.q : ℝ) < Q.q := by exact_mod_cast hq
  have hq₀ := hp.trans hq'
  let Δ := P.q*Q.p - Q.q*P.p
  have he : (Δ : ℝ) = (Q.q : ℝ)*((P.q : ℝ)*x - P.p) -
      (P.q : ℝ)*((Q.q : ℝ)*x - Q.p) := by
    dsimp [Δ]
    push_cast
    ring
  have hd : Δ ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at he
    have hl := congrArg (fun y : ℝ => |y|) (sub_eq_zero.mp he.symm)
    simp only [abs_mul, abs_of_pos hq₀, abs_of_pos hp, P.exactErr, Q.exactErr] at hl
    linarith only [hl, mul_lt_mul_of_pos_right hq' P.pos, mul_lt_mul_of_pos_left h hp]
  have hu : |(Δ : ℝ)| ≤ (Q.q : ℝ)*P.err + (P.q : ℝ)*Q.err := by
    rw [he, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_neg, abs_mul, abs_of_pos hq₀, abs_of_pos hp, P.exactErr, Q.exactErr, le_refl]
  have hδ : (1 : ℝ) ≤ |(Δ : ℝ)| := by
    have hδ' : (1 : ℤ) ≤ |Δ| := by
      have hh := abs_pos.mpr hd
      omega
    exact_mod_cast hδ'
  have huP : (P.q : ℝ) ≤ cap j := by exact_mod_cast P.upper
  have huQ : (Q.q : ℝ) ≤ capFour j := by exact_mod_cast Q.upper
  have hP := mul_le_mul_of_nonneg_right huP Q.pos.le
  have hQ := mul_le_mul_of_nonneg_right huQ P.pos.le
  by_contra hn
  have hc : (capFour j : ℝ)*P.err + (cap j : ℝ)*Q.err ≤ 1 := le_of_not_gt hn
  have h₁ : P.q = cap j := by
    by_contra hne
    have ht : (P.q : ℝ) < cap j := by exact_mod_cast lt_of_le_of_ne P.upper hne
    linarith only [hc, hu, hδ, hQ, mul_lt_mul_of_pos_right ht Q.pos]
  have h₂ : Q.q = capFour j := by
    by_contra hne
    have ht : (Q.q : ℝ) < capFour j := by exact_mod_cast lt_of_le_of_ne Q.upper hne
    linarith only [hc, hu, hδ, hP, mul_lt_mul_of_pos_right ht P.pos]
  have ha : |(Δ : ℝ)| ≤ 1 := by linarith only [hc,hu,hP,hQ]
  have ha' : |Δ| ≤ (1 : ℤ) := by exact_mod_cast ha
  have hmul : Δ = 2 * (72 * (4 : ℤ)^j * Q.p - 128 * (4 : ℤ)^j * P.p) := by
    dsimp [Δ]
    rw [h₁,h₂]
    unfold cap capFour
    ring
  obtain ⟨hl,hr⟩ := abs_le.mp ha'
  omega

/-- Either the minimum error is unchanged or the scores satisfy a
strict determinant bound. The integer 337 comes from 256 + 81. -/
theorem dichotomy {j : ℕ} (ha : 0 < score (cap j) x)
    (hc : 0 < score (capFour j) x) :
    score (capFour j) x = 16/9 * score (cap j) x ∨
    (score (capFour j) x < 16/9 * score (cap j) x ∧
     144 < 256 * score (cap j) x + 81 * score (capFour j) x) := by
  obtain ⟨P⟩ := best_exists (cap_ge_one j) ha
  obtain ⟨Q⟩ := best_exists ((cap_ge_one j).trans (caps j).1) hc
  have hle := Q.lower P.p P.q P.hq (P.upper.trans (caps j).1)
  rw [P.exactErr] at hle
  rw [P.score_eq, Q.score_eq, scale]
  rcases hle.eq_or_lt with he|hl
  · left
    rw [he]
    ring
  · have hs := strict_change P Q hl
    rw [scale] at hs
    have hp : (0 : ℝ) < cap j := by exact_mod_cast (show 0 < cap j from cap_ge_one j)
    right
    constructor
    · linear_combination (16 / 9) * (mul_lt_mul_of_pos_left hl hp)
    · linear_combination 144 * hs

theorem local_alternative {j : ℕ} (ha : 1/4 < score (cap j) x)
    (hc : 0 < score (capFour j) x) :
    144/337 < max (score (cap j) x) (score (capFour j) x) := by
  rcases dichotomy (by linarith only [ha] : 0 < score (cap j) x) hc with he|⟨_,hs⟩
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    linarith only [ha,he]
  · by_cases h : 144/337 < score (cap j) x
    · exact h.trans_le (le_max_left _ _)
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      linarith only [hs, le_of_not_gt h]

theorem unchanged {j : ℕ} (ha : 0 < score (cap j) x)
    (hc : 0 < score (capFour j) x) (hl : score (cap j) x ≤ 9/25) :
    score (capFour j) x = 16/9 * score (cap j) x := by
  rcases dichotomy ha hc with he|⟨ht,hs⟩
  · exact he
  · linarith only [ht,hs,hl]

def Quarter (x : ℝ) : Prop := ∀ J : ℕ, ∃ j ≥ J, 1/4 < score (cap j) x

def H4 (x : ℝ) : Prop :=
  ∃ t : ℝ, 1/3 < t ∧ ∀ J : ℕ, ∃ j ≥ J, t < score (capFour j) x

theorem positive_caps (h : Quarter x) (j : ℕ) :
    0 < score (cap j) x ∧ 0 < score (capFour j) x := by
  obtain ⟨k,hk,hk'⟩ := h (j+1)
  obtain ⟨G,hG⟩ := bracket_of_positive (cap_ge_one k)
    (by linarith only [hk'] : 0 < score (cap k) x)
  have hm : Monotone cap := by
    apply monotone_nat_of_le_succ
    intro i
    have hh := cap_ge_one i
    unfold cap at hh ⊢
    rw [pow_succ]
    linarith only [hh]
  have hC := (caps j).2.trans (hm hk)
  exact ⟨Farey.score_positive_below G hG (cap_ge_one j) ((caps j).1.trans hC),
    Farey.score_positive_below G hG ((cap_ge_one j).trans (caps j).1) hC⟩

theorem BX08 (h : Quarter x) :
    ∀ J : ℕ, ∃ j ≥ J, 144/337 < max (score (cap j) x) (score (capFour j) x) := by
  intro J
  obtain ⟨j,hj,hj'⟩ := h J
  exact ⟨j,hj,local_alternative hj' (positive_caps h j).2⟩

theorem failure_tail (h : Quarter x) (hn : ¬ H3 x) :
    ∃ J : ℕ, ∀ j ≥ J, score (capFour j) x = 16/9 * score (cap j) x := by
  have hneg : ¬ ∀ J : ℕ, ∃ j ≥ J, 9/25 < score (cap j) x :=
    fun ht => hn ⟨9/25, by norm_num, ht⟩
  by_contra ht
  apply hneg
  intro J
  by_contra hJ
  apply ht
  refine ⟨J, ?_⟩
  intro j hj
  apply unchanged (positive_caps h j).1 (positive_caps h j).2
  exact le_of_not_gt (fun hl => hJ ⟨j,hj,hl⟩)

theorem change_criterion (h : Quarter x)
    (hc : ∀ J : ℕ, ∃ j ≥ J, score (capFour j) x ≠ 16/9 * score (cap j) x) :
    ∀ J : ℕ, ∃ j ≥ J, 9/25 < score (cap j) x := by
  intro J
  obtain ⟨j,hj,hj'⟩ := hc J
  exact ⟨j,hj,lt_of_not_ge (fun hl =>
    hj' (unchanged (positive_caps h j).1 (positive_caps h j).2 hl))⟩

/-- Repeated strict improvement at capFour forces a positive step at
the original anchor via the margin 9/25. -/
theorem prescribed_transition (h : Quarter x)
    (hc : ∀ J : ℕ, ∃ j ≥ J, score (capFour j) x ≠ 16/9 * score (cap j) x) :
    H3 x ∧ Farey.P3 x := by
  have ha : H3 x := ⟨9/25, by norm_num, change_criterion h hc⟩
  exact ⟨ha,Farey.H3_to_P3 ha⟩

/-- All strict cofinal thresholds transform by the factor 16/9.
This is the cut formulation of the limsup scaling in (18). -/
theorem cofinal_iff (h : Quarter x) (hn : ¬ H3 x) (t : ℝ) :
    (∀ J : ℕ, ∃ j ≥ J, t < score (cap j) x) ↔
      (∀ J : ℕ, ∃ j ≥ J, 16/9 * t < score (capFour j) x) := by
  obtain ⟨J₀,h₀⟩ := failure_tail h hn
  constructor
  · intro hs J
    obtain ⟨j,hj,hj'⟩ := hs (max J J₀)
    refine ⟨j,(le_max_left _ _).trans hj, ?_⟩
    rw [h₀ j ((le_max_right _ _).trans hj)]
    exact mul_lt_mul_of_pos_left hj' (by norm_num)
  · intro hs J
    obtain ⟨j,hj,hj'⟩ := hs (max J J₀)
    refine ⟨j,(le_max_left _ _).trans hj, ?_⟩
    rw [h₀ j ((le_max_right _ _).trans hj)] at hj'
    linarith only [hj']

theorem anchor_alternative (h : Quarter x) : H3 x ∨ H4 x := by
  by_cases hn : H3 x
  · exact Or.inl hn
  right
  obtain ⟨J₀,h₀⟩ := failure_tail h hn
  refine ⟨4/9, by norm_num, ?_⟩
  intro J
  obtain ⟨j,hj,hj'⟩ := h (max J J₀)
  refine ⟨j,(le_max_left _ _).trans hj, ?_⟩
  rw [h₀ j ((le_max_right _ _).trans hj)]
  linarith only [hj']

end
end KThetaAnchor.TwoAnchors
