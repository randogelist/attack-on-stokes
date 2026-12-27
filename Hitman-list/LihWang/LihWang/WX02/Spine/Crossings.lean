import LihWang.WX02.Spine.Quarter
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
The half, quarter and doubled-parameter tests force four crossings
of a single horizontal level by the same radial polynomial. Rolle's
theorem then gives three distinct positive zeros of the drift.
-/
noncomputable section
namespace LihWang.WX02
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def FourCrossings (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ c a b u v : ℝ, 1/4 < a ∧ a < b ∧ b < 1/2 ∧ 1/2 < u ∧ u < v ∧ v < 1 ∧
    radial B a = c ∧ radial B b = c ∧ radial B u = c ∧ radial B v = c

def ThreeDriftZeros (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ a b c : ℝ, 1/4 < a ∧ a < b ∧ b < c ∧ c < 1 ∧ a < 1/2 ∧ 1/2 < c ∧
    drift B a = 0 ∧ drift B b = 0 ∧ drift B c = 0

def RayMidpoints (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  MidpointSign B ∧ ∀ s : ℝ, 0 < s → s < 1 → MidpointSign (blend B s)

private theorem radial_cont {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (radial A) (Set.Icc a b) := by
  intro t ht
  exact (hasDerivAt_radial A (ha.trans_le ht.1)).continuousAt.continuousWithinAt

private theorem upward {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (hl : f a < c) (hu : c < f b) :
    ∃ x ∈ Set.Ioo a b, f x = c := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab.le hc
    (show c ∈ Set.Icc (f a) (f b) from ⟨hl.le, hu.le⟩)
  exact ⟨x, ⟨hx.1.lt_of_ne (by intro h; subst x; exact hl.ne he),
    hx.2.lt_of_ne (by intro h; subst x; exact hu.ne he.symm)⟩, he⟩

private theorem downward {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (hl : c < f a) (hu : f b < c) :
    ∃ x ∈ Set.Ioo a b, f x = c := by
  obtain ⟨x,hx,he⟩ := upward (f := fun t => -f t) (c := -c) hab hc.neg
    (neg_lt_neg hl) (neg_lt_neg hu)
  refine ⟨x,hx,?_⟩
  change -f x = -c at he
  linarith only [he]

theorem radial_double (hm : RayMidpoints A) {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    radial A x ≤ radial A (2*x) := by
  have hh := hm.2 (2*x) (by linarith) (by linarith)
  unfold MidpointSign at hh
  rw [line_blend, show 2*x*(1/2) = x by ring] at hh
  change line A x ≤ (1-1/2)*d n + (1/2)*line A (2*x) at hh
  unfold radial
  rw [div_le_div_iff₀ hx (by linarith : 0 < 2*x)]
  nlinarith only [mul_le_mul_of_nonneg_right hh hx.le]

theorem crossings_of_negative (hm : RayMidpoints A) {x : ℝ} (hl : 1/4 < x) (hu : x < 1/2)
    (hneg : (chordQuot A).eval x < 0) : FourCrossings A := by
  have hx : 0 < x := by linarith
  have h1 : radial A 1 < radial A x := by
    have hg : (1-x) * d n + x * A.permanent - line A x < 0 := by
      rw [chordQuot_identity]
      exact mul_neg_of_pos_of_neg (mul_pos hx (by linarith)) hneg
    unfold radial
    rw [line_one, div_one, lt_div_iff₀ hx]
    linarith only [hg]
  have h2 : radial A (1/2) ≤ radial A 1 := by
    have he := hm.1
    unfold MidpointSign at he
    unfold radial
    rw [line_one, div_one, div_le_iff₀ (by norm_num : (0 : ℝ) < 1/2)]
    linarith only [he]
  have h3 : radial A (1/4) ≤ radial A (1/2) := by
    have hd := radial_double hm (x := 1/4) (by norm_num) (by norm_num)
    rwa [show (2 : ℝ)*(1/4) = 1/2 by norm_num] at hd
  obtain ⟨c,hc1,hcx⟩ := exists_between h1
  have hh := h2.trans_lt hc1
  have hd := hcx.trans_le (radial_double hm hx hu)
  obtain ⟨a,ha,ea⟩ := upward hl (radial_cont (A := A) (by norm_num)) (h3.trans_lt hh) hcx
  obtain ⟨b,hb,eb⟩ := downward hu (radial_cont (A := A) hx) hcx hh
  obtain ⟨u,hu',eu⟩ := upward (show 1/2 < 2*x by linarith)
    (radial_cont (A := A) (by norm_num)) hh hd
  obtain ⟨v,hv,ev⟩ := downward (show 2*x < 1 by linarith)
    (radial_cont (A := A) (by linarith)) hd hc1
  exact ⟨c,a,b,u,v,ha.1,ha.2.trans hb.1,hb.2,hu'.1,hu'.2.trans hv.1,hv.2,ea,eb,eu,ev⟩

private theorem drift_zero {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (he : radial A a = radial A b) : ∃ t ∈ Set.Ioo a b, drift A t = 0 := by
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_zero (f' := fun t => drift A t / t^2)
    hab (radial_cont (A := A) ha) he (fun _ hx => hasDerivAt_radial A (ha.trans hx.1))
  have hp := ha.trans ht.1
  change drift A t / t^2 = 0 at ht'
  refine ⟨t,ht,?_⟩
  rw [← div_mul_cancel₀ (drift A t) (pow_ne_zero 2 hp.ne'), ht', zero_mul]

theorem FourCrossings.three (h : FourCrossings A) : ThreeDriftZeros A := by
  obtain ⟨c,a,b,u,v,ha,hab,hb,hu,huv,hv,ea,eb,eu,ev⟩ := h
  have ha0 : 0 < a := by linarith
  obtain ⟨r,hr,er⟩ := drift_zero ha0 hab (ea.trans eb.symm)
  obtain ⟨s,hs,es⟩ := drift_zero (ha0.trans hab) (hb.trans hu) (eb.trans eu.symm)
  obtain ⟨t,ht,et⟩ := drift_zero (by linarith) huv (eu.trans ev.symm)
  exact ⟨r,s,t,ha.trans hr.1,hr.2.trans hs.1,hs.2.trans ht.1,ht.2.trans hv,
    hr.2.trans hb,hu.trans ht.1,er,es,et⟩

/-- Midpoints along one ray already suffice if the drift has too few
zeros, or if no horizontal level crosses the indicated two intervals twice. -/
theorem ray_criterion (hn : 1 ≤ n) (hA : DS A) (hm : RayMidpoints A)
    (test : FourCrossings A → ThreeDriftZeros A → QuarterTest A) : HalfChord A := by
  refine halfChord_of_quarter hn hA ⟨hm.1, ?_⟩ hm.2
  intro x hx hl hu hd hy
  by_contra! hneg
  have hc := crossings_of_negative hm hl hu hneg
  exact hneg.not_ge ((test hc hc.three).2 x hx hl hu hd hy)

def ResidualCrossings : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ), 7 ≤ k+1 →
    DS B → Positive B → ¬ SixActive B → ¬ TwelveRange B →
      MidpointSign B ∧ (FourCrossings B → ThreeDriftZeros B → QuarterTest B)

theorem comparisonInputs_iff_crossings : ComparisonInputs ↔ ResidualCrossings := by
  rw [comparisonInputs_iff_residual]
  constructor
  · intro h k B hk hB hp h6 h12
    have hh := quarter_of_halfChord (h k B hk hB hp h6 h12)
    exact ⟨hh.1,fun _ _ => hh⟩
  · intro h k B hk hB hp h6 h12
    obtain ⟨hmid,ht⟩ := h k B hk hB hp h6 h12
    have hn := Nat.succ_pos k
    refine ray_criterion hn hB ⟨hmid, ?_⟩ ht
    intro s hs hu
    have back {r : ℕ} (hh : RowSupport (blend B s) r ∨ RowSupport (blend B s).transpose r) :
        RowSupport B r ∨ RowSupport B.transpose r := by
      rcases hh with ⟨I,hI,he⟩ | ⟨I,hI,he⟩
      · exact Or.inl ⟨I,hI,fun i hi j => (blend_uniform_iff B hs.ne' i j).mp (he i hi j)⟩
      · exact Or.inr ⟨I,hI,fun i hi j => (blend_uniform_iff B hs.ne' j i).mp (he i hi j)⟩
    have h6' : ¬ SixActive (blend B s) := fun h' => h6 (back h')
    have h12' : ¬ TwelveRange (blend B s) := by
      rintro ⟨r,hr,hd⟩
      exact h12 ⟨r,back hr,hd⟩
    exact (h k _ hk (blend_ds hn hB hs.le hu) (blend_positive hn hB hs.le hu) h6' h12').1

end LihWang.WX02
end
