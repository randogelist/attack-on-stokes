import MMSMPhysical.LocalNative.Deterministic.Spine.ProductsRaw
import MMSMPhysical.LocalNative.Deterministic.Spine.Order

/-!
P1, radial reduction. The inverse moments involve just one radial
variable at a time. Both are normalized to be uniform in the cutoff.
This eliminates the need for any two-variable kernel input.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative.Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]

namespace ProductIntegral

def cut (p q : ℕ) (t a : ℝ) : ℝ := if a ≤ t then (a^p*t^q)⁻¹ else 0

def Moment (μ : Measure Ω) (f : Ω → ℝ) (p q : ℕ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
    (∫⁻ w, ENNReal.ofReal (cut p q t (f w)) ∂μ) ≤ C

private theorem cut_nonneg (p q : ℕ) {a t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    0 ≤ cut p q t a := by
  unfold cut
  split <;> positivity

private theorem cut_meas {α : Type} [MeasurableSpace α] (p q : ℕ) {a t : α → ℝ}
    (ht : Measurable t) (ha : Measurable a) : Measurable (fun z => cut p q (t z) (a z)) := by
  unfold cut
  exact Measurable.ite (measurableSet_le ha ht)
    (((ha.pow_const _).mul (ht.pow_const _)).inv) measurable_const

private def small (p : ℕ) (t a b : ℝ) : ℝ :=
  (2:ℝ)^p * (cut p 1 t a + cut p 1 t b)

private theorem small_nonneg (p : ℕ) {a b t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ small p t a b :=
  mul_nonneg (by positivity) (add_nonneg (cut_nonneg _ _ ht ha) (cut_nonneg _ _ ht hb))

private theorem small_bound (hd : 2 ≤ d) {a b t : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hc : a ≤ t) (he : t ≤ 2*b) :
    t^(d-2) / (a^(d-1)*b^(d-1)) ≤ small (d-1) t a b := by
  have hw := pow_le_pow_left₀ ht.le he (d-1)
  rw [mul_pow] at hw
  calc
    _ ≤ (2:ℝ)^(d-1) * cut (d-1) 1 t a := by
      rw [cut, if_pos hc, pow_one, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = a^(d-1) * t^(d-1) := by
          rw [show t^(d-1) = t^(d-2)*t by rw [← pow_succ, show d-2+1=d-1 by omega]]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hw (pow_nonneg ha.le _)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (cut_nonneg _ _ ht.le hb.le)) (by positivity)

private theorem split_bound (hd : 2 ≤ d) {a b t : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (he : t ≤ a+b) :
    t^(d-2) / (a^(d-1)*b^(d-1)) ≤ small (d-1) t a b + cut 1 (d-1) a t := by
  by_cases hn : min a b ≤ t
  · apply le_trans _ (le_add_of_nonneg_right (cut_nonneg _ _ ha.le ht.le))
    rcases le_total a b with h|h
    · rw [min_eq_left h] at hn
      exact small_bound hd ht ha hb hn (by linarith)
    · rw [min_eq_right h] at hn
      rw [mul_comm (a^(d-1)), show small (d-1) t a b = small (d-1) t b a by
        unfold small; rw [add_comm]]
      exact small_bound hd ht hb ha hn (by linarith)
  have hc := lt_min_iff.mp (lt_of_not_ge hn)
  apply le_trans _ (le_add_of_nonneg_left (small_nonneg _ ht.le ha.le hb.le))
  rw [cut, if_pos hc.1.le, pow_one, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = a^(d-1) * t^(d-1) := by
      rw [show t^(d-1) = t^(d-2)*t by rw [← pow_succ, show d-2+1=d-1 by omega]]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hc.2.le (d-1))
      (pow_nonneg ha.le _)).trans_eq (by ring)

private theorem scalar_cover (hd : 2 ≤ d) {a b t k : ℝ} (hk : 0 ≤ k)
    (ht : k ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : t ≤ a+b) :
    Real.sqrt (t^(d-2)) / t * k * (Real.sqrt (a^(d-1)))⁻¹ * (Real.sqrt (b^(d-1)))⁻¹ ≤
      Real.sqrt (small (d-1) t a b) + Real.sqrt (cut 1 (d-1) a t) := by
  have ht' := hk.trans ht
  have hp := small_nonneg (d-1) ht' ha hb
  have hq := cut_nonneg 1 (d-1) ha ht'
  have hn : d-1 ≠ 0 := by omega
  rcases ht'.eq_or_lt with h|ht₀
  · rw [← h, div_zero, zero_mul, zero_mul, zero_mul]
    positivity
  rcases ha.eq_or_lt with h|ha₀
  · rw [← h, zero_pow hn, Real.sqrt_zero, inv_zero, mul_zero, zero_mul]
    positivity
  rcases hb.eq_or_lt with h|hb₀
  · rw [← h, zero_pow hn, Real.sqrt_zero, inv_zero, mul_zero]
    positivity
  calc
    _ ≤ Real.sqrt (t^(d-2)) / t * t * (Real.sqrt (a^(d-1)))⁻¹ * (Real.sqrt (b^(d-1)))⁻¹ := by
      gcongr
    _ ≤ _ := by
      rw [div_mul_cancel₀ _ ht₀.ne']
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (pow_nonneg ht' _),
        Real.sq_sqrt (pow_nonneg ha _), Real.sq_sqrt (pow_nonneg hb _)]
      refine le_trans (le_of_eq ?_) ((split_bound hd ht₀ ha₀ hb₀ he).trans ?_)
      · simp only [div_eq_mul_inv, mul_inv_rev]; ring
      · nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq, mul_nonneg (Real.sqrt_nonneg (small (d-1) t a b))
          (Real.sqrt_nonneg (cut 1 (d-1) a t))]

private def root (a : ℝ) := ENNReal.ofReal (Real.sqrt a)

private theorem root_sq {a : ℝ} (ha : 0 ≤ a) : root a ^ 2 = ENNReal.ofReal a := by
  rw [root, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ha]

theorem of_moments (M : Chart d Ω) (hd : 2 ≤ d) [MeasurableAdd₂ Ω] [MeasurableNeg Ω]
    [M.μ.IsAddLeftInvariant] [M.μ.IsNegInvariant] (l r o : Ω → ℝ)
    (hl : Measurable l) (hr : Measurable r) (ho : Measurable o)
    (hp : ∀ w, 0 ≤ l w) (hq : ∀ w, 0 ≤ r w) (hk : ∀ z, ‖wave M z‖ ≤ o z)
    (ht : ∀ z w, o z ≤ l w + r (z-w))
    (ha : Moment M.μ l (d-1) 1) (hb : Moment M.μ r (d-1) 1)
    (hc : Moment M.μ o 1 (d-1)) :
    RowColumn M.μ (productKernel M l r o) := by
  obtain ⟨A,hA,h₁⟩ := ha
  obtain ⟨B,hB,h₂⟩ := hb
  obtain ⟨C,hC,h₃⟩ := hc
  let L : Ω → Ω → ℝ≥0∞ := fun z w => root (small (d-1) (o z) (l w) (r (z-w)))
  let H : Ω → Ω → ℝ≥0∞ := fun z w => root (cut 1 (d-1) (l w) (o z))
  let D := ENNReal.ofReal ((2:ℝ)^(d-1)) * (A+B)
  have ht' (z : Ω) : 0 ≤ o z := (norm_nonneg _).trans (hk z)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hA,hB⟩)
  refine ⟨L,H,D+C,ENNReal.add_ne_top.mpr ⟨hD,hC⟩,?_,?_,?_,?_,?_⟩
  · have hl' : Measurable (fun p : Ω × Ω => cut (d-1) 1 (o p.1) (l p.2)) :=
      cut_meas _ _ (ho.comp measurable_fst) (hl.comp measurable_snd)
    have hr' : Measurable (fun p : Ω × Ω => cut (d-1) 1 (o p.1) (r (p.1-p.2))) :=
      cut_meas _ _ (ho.comp measurable_fst) (hr.comp (measurable_fst.sub measurable_snd))
    have hm : Measurable (fun p : Ω × Ω => small (d-1) (o p.1) (l p.2) (r (p.1-p.2))) :=
      measurable_const.mul (hl'.add hr')
    exact hm.sqrt.ennreal_ofReal
  · have hm : Measurable (fun p : Ω × Ω => cut 1 (d-1) (l p.2) (o p.1)) :=
      cut_meas _ _ (hl.comp measurable_snd) (ho.comp measurable_fst)
    exact hm.sqrt.ennreal_ofReal
  · intro z w
    have hs := ENNReal.ofReal_le_ofReal (scalar_cover hd (norm_nonneg _) (hk z)
      (hp w) (hq (z-w)) (ht z w))
    have hy : 0 ≤ Real.sqrt (o z ^ (d-2)) / o z := div_nonneg (Real.sqrt_nonneg _) (ht' z)
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hy (norm_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _))),
      ENNReal.ofReal_mul (mul_nonneg hy (norm_nonneg _)), ENNReal.ofReal_mul hy, ofReal_norm] at hs
    unfold productKernel outputWeight inputWeight
    rw [Real.enorm_eq_ofReal hy, Real.enorm_eq_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.enorm_eq_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hs
  · intro z
    apply le_trans _ (show D ≤ D+C from le_add_right le_rfl)
    have hm : Measurable (fun w => ENNReal.ofReal (cut (d-1) 1 (o z) (l w))) :=
      (cut_meas _ _ measurable_const hl).ennreal_ofReal
    have hflip : (∫⁻ w, ENNReal.ofReal (cut (d-1) 1 (o z) (r (z-w))) ∂M.μ) =
        ∫⁻ v, ENNReal.ofReal (cut (d-1) 1 (o z) (r v)) ∂M.μ :=
      lintegral_sub_left_eq_self (fun v => ENNReal.ofReal (cut (d-1) 1 (o z) (r v))) z
    have e (w : Ω) : L z w ^ 2 = ENNReal.ofReal ((2:ℝ)^(d-1)) *
        (ENNReal.ofReal (cut (d-1) 1 (o z) (l w)) + ENNReal.ofReal (cut (d-1) 1 (o z) (r (z-w)))) := by
      unfold L
      rw [root_sq (small_nonneg _ (ht' z) (hp w) (hq (z-w))), small,
        ENNReal.ofReal_mul (show 0 ≤ (2:ℝ)^(d-1) by positivity),
        ENNReal.ofReal_add (cut_nonneg _ _ (ht' z) (hp w)) (cut_nonneg _ _ (ht' z) (hq (z-w)))]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hm,hflip]
    exact mul_le_mul_right (add_le_add (h₁ _ (ht' z)) (h₂ _ (ht' z))) _
  · intro w
    have e (z : Ω) : H z w ^ 2 = ENNReal.ofReal (cut 1 (d-1) (l w) (o z)) :=
      root_sq (cut_nonneg _ _ (hp w) (ht' z))
    simp_rw [e]
    exact le_add_left (h₃ _ (hp w))

end ProductIntegral

/-- Sufficient one-variable data for P1 on a physical chart. The
first moment uses p = d−1, the second p = 1. In dimension two they
coincide. A real inverse at the lattice zero mode contributes zero. -/
structure RadialFacts (M : Chart d Ω) : Prop where
  sf : SFinite M.μ
  madd : MeasurableAdd₂ Ω
  mneg : MeasurableNeg Ω
  right : M.μ.IsAddRightInvariant
  left : M.μ.IsAddLeftInvariant
  neg : M.μ.IsNegInvariant
  measurable : Measurable (wave M)
  additive : ∀ z w, wave M (z+w) = wave M z + wave M w
  radius : ∀ z, ‖wave M z‖ = M.ρ z
  rho_in : ProductIntegral.Moment M.μ M.ρ (d-1) 1
  rho_out : ProductIntegral.Moment M.μ M.ρ 1 (d-1)
  bessel_in : ProductIntegral.Moment M.μ M.bessel (d-1) 1
  bessel_out : ProductIntegral.Moment M.μ M.bessel 1 (d-1)

theorem RadialFacts.products {M : Chart d Ω} (h : RadialFacts M) (hd : 2 ≤ d) : ProductFacts M := by
  letI := h.madd
  letI := h.mneg
  letI := h.left
  letI := h.neg
  let k : Ω →+ Fiber d := AddMonoidHom.mk' (wave M) h.additive
  have hn (z : Ω) : wave M (-z) = -wave M z := map_neg k z
  have ht (z w : Ω) : M.ρ z ≤ M.ρ w + M.ρ (z-w) := by
    rw [← h.radius,← h.radius,← h.radius]
    exact (le_of_eq (congrArg norm (show wave M z = wave M w + wave M (z-w) by
      rw [← h.additive,add_comm,sub_add_cancel]))).trans (norm_add_le _ _)
  have hb (z : Ω) := (M.bessel_pos z).le
  have hm : Measurable M.bessel := by
    have hr := M.meas
    unfold Chart.bessel
    fun_prop
  have he (z w : Ω) : M.bessel z ≤ M.ρ w + M.bessel (z-w) := by
    apply le_of_sq_le_sq _ (add_nonneg (M.nonneg w) (hb _))
    have hs (v : Ω) : M.bessel v^2 = 1 + M.ρ v^2 := by
      unfold Chart.bessel
      rw [Real.sq_sqrt (by positivity)]
    rw [hs, add_sq, hs]
    nlinarith [pow_le_pow_left₀ (M.nonneg z) (ht z w) 2,
      mul_le_mul_of_nonneg_left (rho_le_bessel M (z-w)) (M.nonneg w)]
  have he' (z w : Ω) : M.bessel z ≤ M.bessel w + M.bessel (z-w) :=
    (he z w).trans (add_le_add (rho_le_bessel M w) le_rfl)
  have hk (z : Ω) : ‖wave M z‖ ≤ M.bessel z := (h.radius z).le.trans (rho_le_bessel M z)
  exact ⟨h.sf,h.madd,h.mneg,h.right,h.left,h.neg,h.measurable,hn,h.radius,
    ProductIntegral.of_moments M hd M.ρ M.ρ M.ρ M.meas M.meas M.meas M.nonneg M.nonneg
      (fun z => (h.radius z).le) ht h.rho_in h.rho_in h.rho_out,
    ProductIntegral.of_moments M hd M.ρ M.bessel M.bessel M.meas hm hm M.nonneg hb
      hk he h.rho_in h.bessel_in h.bessel_out,
    ProductIntegral.of_moments M hd M.bessel M.bessel M.bessel hm hm hm hb hb
      hk he' h.bessel_in h.bessel_in h.bessel_out⟩

end MMSMPhysical.LocalNative.Deterministic
end

