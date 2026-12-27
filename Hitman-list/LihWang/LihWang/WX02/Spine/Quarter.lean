import LihWang.WX02.Spine.ComparisonCritical

/-!
The midpoint test propagates along the same ray. A negative minimum
of the quotient on the half interval must then occur past one quarter.
It forces a second, distinct critical point before the doubled parameter.
-/

noncomputable section
namespace LihWang.WX02
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def MidpointSign (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  line B (1/2) ≤ (1-1/2) * d n + (1/2) * B.permanent

def QuarterTest (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  MidpointSign B ∧
  ∀ x ∈ (chordQuot B).derivative.roots, 1/4 < x → x < 1/2 →
    (chordQuot B).eval (2*x) < (chordQuot B).eval x →
    (∃ y ∈ (chordQuot B).derivative.roots, x < y ∧ y < 2*x ∧
      (chordQuot B).eval (1/2) ≤ (chordQuot B).eval y) →
    0 ≤ (chordQuot B).eval x

theorem quarter_of_halfChord (h : HalfChord A) : QuarterTest A := by
  refine ⟨h _ (by norm_num) le_rfl, ?_⟩
  intro x _ hl hu _ _
  have hx : 0 < x := by linarith
  have he := sub_nonneg.mpr (h x hx.le hu.le)
  rw [chordQuot_identity] at he
  exact nonneg_of_mul_nonneg_right he (mul_pos hx (by linarith))

private theorem double_drop {x : ℝ} (hx : 0 < x) (hu : x < 1/2)
    (hm : MidpointSign (blend A (2*x))) (h : (chordQuot A).eval x < 0) :
    (chordQuot A).eval (2*x) < (chordQuot A).eval x := by
  unfold MidpointSign at hm
  rw [line_blend, show 2*x*(1/2) = x by ring] at hm
  change line A x ≤ (1-1/2)*d n + (1/2)*line A (2*x) at hm
  have he : x*(1-2*x)*(chordQuot A).eval (2*x) ≤ x*(1-x)*(chordQuot A).eval x := by
    linarith only [hm, chordQuot_identity A x, chordQuot_identity A (2*x)]
  apply lt_of_mul_lt_mul_left _ (mul_pos hx (show 0 < 1-2*x by linarith)).le
  exact he.trans_lt (mul_lt_mul_of_neg_right (by nlinarith [sq_pos_of_pos hx]) h)

theorem halfChord_of_quarter (hn : 1 ≤ n) (hA : DS A) (h : QuarterTest A)
    (hm : ∀ s : ℝ, 0 < s → s < 1 → MidpointSign (blend A s)) : HalfChord A := by
  let p := chordQuot A
  have hc : Continuous (fun x : ℝ => p.eval x) :=
    continuous_iff_continuousAt.mpr (fun x => (p.hasDerivAt x).continuousAt)
  have he : 0 ≤ p.eval (1/2) := by
    have hh := sub_nonneg.mpr h.1
    rw [chordQuot_identity] at hh
    exact nonneg_of_mul_nonneg_right hh (by norm_num)
  intro t ht hu
  apply sub_nonneg.mp
  rw [chordQuot_identity]
  refine mul_nonneg (mul_nonneg ht (by linarith)) ?_
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0 : ℝ) (1/2)).Nonempty from ⟨t,ht,hu⟩) hc.continuousOn
  have hxt : p.eval x ≤ p.eval t := isMinOn_iff.mp hmin t ⟨ht,hu⟩
  refine le_trans ?_ hxt
  by_contra! hneg
  rcases hx.1.eq_or_lt with hzero | hx0
  · subst x
    exact hneg.not_ge (chordQuot_zero hn hA)
  rcases hx.2.eq_or_lt with hhalf | hx1
  · subst x
    exact hneg.not_ge he
  have hdrop : p.eval (2*x) < p.eval x :=
    double_drop hx0 hx1 (hm _ (by linarith) (by linarith)) hneg
  have h4 : 1/4 < x := by
    by_contra! h4
    exact hdrop.not_ge (isMinOn_iff.mp hmin (2*x) ⟨by linarith, by linarith⟩)
  have hz : p.derivative ≠ 0 := by
    intro hz
    rw [Polynomial.eq_C_of_derivative_eq_zero hz, Polynomial.eval_C, Polynomial.eval_C] at hdrop
    exact lt_irrefl _ hdrop
  have hroot : x ∈ p.derivative.roots := (Polynomial.mem_roots hz).mpr
    ((hmin.isLocalMin (Icc_mem_nhds hx0 hx1)).hasDerivAt_eq_zero (p.hasDerivAt x))
  apply hneg.not_ge
  apply h.2 x hroot h4 hx1 hdrop
  have hm2 : (1/2 : ℝ) ∈ Set.Icc x (2*x) := ⟨hx1.le, by linarith⟩
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc x (2*x)).Nonempty from ⟨_,hm2⟩) hc.continuousOn
  have htop : p.eval (1/2) ≤ p.eval y := isMaxOn_iff.mp hmax _ hm2
  have hy0 : x < y := hy.1.lt_of_ne (by
    intro e
    rw [← e] at htop
    exact hneg.not_ge (he.trans htop))
  have hy1 : y < 2*x := hy.2.lt_of_ne (by
    intro e
    rw [e] at htop
    exact (hdrop.trans hneg).not_ge (he.trans htop))
  have hroot' : y ∈ p.derivative.roots := (Polynomial.mem_roots hz).mpr
    ((hmax.isLocalMax (Icc_mem_nhds hy0 hy1)).hasDerivAt_eq_zero (p.hasDerivAt y))
  exact ⟨y,hroot',hy0,hy1,htop⟩

private theorem support_unblend {r : ℕ} {s : ℝ} (hs : 0 < s)
    (h : RowSupport (blend A s) r ∨ RowSupport (blend A s).transpose r) :
    RowSupport A r ∨ RowSupport A.transpose r := by
  rcases h with ⟨I,hI,he⟩ | ⟨I,hI,he⟩
  · exact Or.inl ⟨I,hI,fun i hi j => (blend_uniform_iff A hs.ne' i j).mp (he i hi j)⟩
  · exact Or.inr ⟨I,hI,fun i hi j => (blend_uniform_iff A hs.ne' j i).mp (he i hi j)⟩

def ResidualQuarter : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ), 7 ≤ k+1 →
    DS B → Positive B → ¬ SixActive B → ¬ TwelveRange B → QuarterTest B

theorem comparisonInputs_iff_quarter : ComparisonInputs ↔ ResidualQuarter := by
  rw [comparisonInputs_iff_residual]
  constructor
  · intro h k B hk hB hp h6 h12
    exact quarter_of_halfChord (h k B hk hB hp h6 h12)
  · intro h k B hk hB hp h6 h12
    have hn := Nat.succ_pos k
    apply halfChord_of_quarter hn hB (h k B hk hB hp h6 h12)
    intro s hs hu
    have h6' : ¬ SixActive (blend B s) := fun h' => h6 (support_unblend hs h')
    have h12' : ¬ TwelveRange (blend B s) := by
      rintro ⟨r,hr,hd⟩
      exact h12 ⟨r,support_unblend hs hr,hd⟩
    exact (h k _ hk (blend_ds hn hB hs.le hu) (blend_positive hn hB hs.le hu) h6' h12').1

end LihWang.WX02
end
