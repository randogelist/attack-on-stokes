import MMSMPhysical.LocalNative.Deterministic.Spine.ProductsMoments

/-! Uniform inverse moments from ball growth. Truncate away the origin,
halve the cutoff recursively and use monotone convergence. -/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

namespace ProductIntegral

def Growth (μ : Measure Ω) (f : Ω → ℝ) (d : ℕ) : Prop :=
  ∃ V : ℝ, 0 ≤ V ∧ ∀ t : ℝ, 0 < t →
    μ {w | 0 < f w ∧ f w ≤ t} ≤ ENNReal.ofReal (V*t^d)

private def strip (p q n : ℕ) (t a : ℝ) : ℝ≥0∞ :=
  if t < a * 2^n then ENNReal.ofReal (cut p q t a) else 0

private theorem strip_meas {f : Ω → ℝ} (hf : Measurable f) (p q n : ℕ) (t : ℝ) :
    Measurable (fun w => strip p q n t (f w)) := by
  have hm : Measurable (fun w => cut p q t (f w)) := by
    unfold cut
    exact Measurable.ite (measurableSet_le hf measurable_const)
      (((hf.pow_const _).mul measurable_const).inv) measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const (hf.mul measurable_const))
    hm.ennreal_ofReal measurable_const

private theorem strip_mono {f : Ω → ℝ} (hn : ∀ w, 0 ≤ f w) (p q : ℕ) (t : ℝ) :
    Monotone (fun n w => strip p q n t (f w)) := by
  intro i j h w
  change strip p q i t (f w) ≤ strip p q j t (f w)
  unfold strip
  by_cases hi : t < f w * 2^i
  · have hj : t < f w * 2^j := hi.trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (hn w))
    rw [if_pos hi, if_pos hj]
  · rw [if_neg hi]
    exact zero_le

private theorem strip_step {p q : ℕ} (hq : 1 ≤ q) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (f : Ω → ℝ) (w : Ω) :
    strip p q (n+1) t (f w) ≤
      ({w | 0 < f w ∧ f w ≤ t} : Set Ω).indicator (fun _ => ENNReal.ofReal (2^p / t^(p+q))) w +
        ENNReal.ofReal (1/2) * strip p q n (t/2) (f w) := by
  unfold strip
  split
  · rename_i hw
    have hp : 0 < f w := pos_of_mul_pos_left (ht.trans hw) (by positivity)
    by_cases hz : f w ≤ t
    · by_cases hv : f w ≤ t/2
      · apply le_add_left
        have hn : t/2 < f w * 2^n := by rw [pow_succ,← mul_assoc] at hw; linarith
        rw [if_pos hn,cut,if_pos hz,cut,if_pos hv,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
        apply ENNReal.ofReal_le_ofReal
        have he : (f w ^ p * (t/2)^q)⁻¹ = (2:ℝ)^q * (f w ^ p * t^q)⁻¹ := by
          rw [div_pow]; field_simp <;> ring
        rw [he, ← mul_assoc]
        apply le_mul_of_one_le_left (show 0 ≤ (f w ^ p * t^q)⁻¹ by positivity)
        have h₂ : (2:ℝ) ≤ 2^q := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq
        linarith
      · apply le_add_right
        rw [Set.indicator_of_mem (show w ∈ {z | 0 < f z ∧ f z ≤ t} from ⟨hp,hz⟩),
          cut,if_pos hz]
        apply ENNReal.ofReal_le_ofReal
        rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_add]
        have hi := pow_le_pow_left₀ ht.le (show t ≤ 2*f w by linarith) p
        rw [mul_pow] at hi
        exact (mul_le_mul_of_nonneg_right hi (pow_nonneg ht.le q)).trans_eq (by ring)
    · rw [cut,if_neg hz,ENNReal.ofReal_zero]
      exact zero_le
  · exact zero_le

theorem Growth.moment {μ : Measure Ω} {f : Ω → ℝ} (h : Growth μ f d) (hf : Measurable f)
    (hn : ∀ w, 0 ≤ f w) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : d = p+q) :
    Moment μ f p q := by
  obtain ⟨V,hV,hg⟩ := h
  subst d
  let C := (2:ℝ)^p * V
  have hc : 0 ≤ C := mul_nonneg (by positivity) hV
  have he (n : ℕ) (t : ℝ) (ht : 0 < t) :
      (∫⁻ w, strip p q n t (f w) ∂μ) ≤ ENNReal.ofReal (2*C) := by
    induction n generalizing t with
    | zero =>
      have hz (w : Ω) : strip p q 0 t (f w) = 0 := by
        unfold strip
        simp only [pow_zero,mul_one]
        split
        · rename_i h
          rw [cut,if_neg (not_le.mpr h),ENNReal.ofReal_zero]
        · rfl
      simp [hz]
    | succ n ih =>
      let S := {w | 0 < f w ∧ f w ≤ t}
      have hs : MeasurableSet S := (measurableSet_lt measurable_const hf).inter
        (measurableSet_le hf measurable_const)
      have hm : Measurable (S.indicator (fun _ => ENNReal.ofReal (2^p / t^(p+q)))) :=
        measurable_const.indicator hs
      have ha : ENNReal.ofReal (2^p / t^(p+q)) * μ S ≤ ENNReal.ofReal C := by
        refine (mul_le_mul_right (hg _ ht) _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (show 0 ≤ (2:ℝ)^p / t^(p+q) by positivity)]
        congr 1
        dsimp only [C]
        field_simp
      refine (lintegral_mono (strip_step (p := p) hq n ht f)).trans ?_
      rw [lintegral_add_left hm,lintegral_indicator_const hs,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (add_le_add ha (mul_le_mul_right (ih (t/2) (by positivity)) _)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),
        ← ENNReal.ofReal_add hc (show 0 ≤ (1/2:ℝ)*(2*C) by positivity)]
      congr 1
      ring
  refine ⟨ENNReal.ofReal (2*C), ENNReal.ofReal_ne_top, ?_⟩
  intro t ht
  rcases ht.eq_or_lt with h|ht
  · rw [← h]
    simp [cut, zero_pow (show q ≠ 0 by omega)]
  have heq (w : Ω) : ENNReal.ofReal (cut p q t (f w)) ≤ ⨆ n, strip p q n t (f w) := by
    rcases (hn w).eq_or_lt with h|hw
    · rw [← h]
      simp [cut,zero_pow (show p ≠ 0 by omega)]
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (t/f w) (by norm_num : (1:ℝ)<2)
    have h' : t < f w * 2^n := by rwa [mul_comm, ← div_lt_iff₀ hw]
    apply le_iSup_of_le n
    rw [strip,if_pos h']
  refine (lintegral_mono heq).trans ?_
  rw [lintegral_iSup (fun n => strip_meas hf p q n t) (strip_mono hn p q t)]
  exact iSup_le (fun n => he n t ht)

end ProductIntegral

end MMSMPhysical.LocalNative.Deterministic
end

