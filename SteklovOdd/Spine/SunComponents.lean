import Spine.WeightBounds
import Spine.SunLower
import Spine.CosineWindow
import Spine.HalfTransfer
import Spine.HalfBox
import Spine.AngularTotal

/-! The symmetric first value uses only the known two-tail cosine estimate
and the ordinary trace inequality on each arc for the sine component. -/

namespace SteklovOdd

open Set MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

namespace SunParts

private theorem two_windows {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) :
    (∫ x in symArcs t 2, f x) =
      (∫ x in -(Real.pi*t/2)..(Real.pi*t/2), f x) +
      (∫ x in Real.pi-Real.pi*t/2..Real.pi+Real.pi*t/2, f x) := by
  let Γ := symArcs t 2
  let h := Real.pi*t/2
  let g (x : ℝ) := f (x+Real.pi)
  have hg : Continuous g := hc.comp (continuous_id.add continuous_const)
  have hm := measurableSet_symArcs t 2
  have hs : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi) := fun _ hx => hx.1
  have hπ : Function.Periodic (diskDensity Γ) Real.pi := by
    have hper := diskDensity_symArcs_periodic t (show 0 < (2 : ℕ) from Nat.succ_pos 1)
    rw [Nat.cast_ofNat, show 2 * Real.pi / 2 = Real.pi by ring] at hper
    exact hper
  have hi : (∫ x in Γ, g x) = ∫ x in Γ, f x := by
    let w (x : ℝ) := diskDensity Γ x * f x
    have hw : Function.Periodic w (2 * Real.pi) := (diskDensity_periodic Γ).mul hp
    have he (x : ℝ) : diskDensity Γ x * g x = w (x+Real.pi) := by
      unfold w g
      rw [hπ x]
    have hi := hw.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hi
    rw [← diskDensity_mul_integral hs hm g, ← diskDensity_mul_integral hs hm f]
    simp only [he]
    rw [intervalIntegral.integral_comp_add_right w, zero_add, add_comm (2 * Real.pi), hi]
  have hfg : Function.Periodic (fun x => f x + g x) Real.pi := by
    intro x
    change f (x+Real.pi) + f (x+Real.pi+Real.pi) = f x + f (x+Real.pi)
    rw [add_assoc, ← two_mul Real.pi, hp x, add_comm]
  have he := two_arc_window_integral (f := fun x => f x + g x) ht (hc.add hg) hfg
  have hsub : Γ ⊆ Icc (0 : ℝ) (2 * Real.pi) := hs.trans Ico_subset_Icc_self
  have hfΓ : IntegrableOn f Γ volume := hc.integrableOn_Icc.mono_set hsub
  have hgΓ : IntegrableOn g Γ volume := hg.integrableOn_Icc.mono_set hsub
  rw [integral_add hfΓ hgΓ,
    hi, intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _)] at he
  have he' : (∫ x in -h..h, g x) = ∫ x in Real.pi-h..Real.pi+h, f x := by
    rw [show Real.pi-h = -h+Real.pi by ring, add_comm Real.pi h]
    exact intervalIntegral.integral_comp_add_right f Real.pi
  change (∫ x in Γ, f x) = (∫ x in -h..h, f x) + (∫ x in Real.pi-h..Real.pi+h, f x)
  rw [← he']
  linarith only [he]

private theorem odd_integral {f : ℝ → ℝ} {a b : ℝ}
    (ho : ∀ x, f (a + b - x) = -f x) : (∫ x in a..b, f x) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := a) (b := b) f (a+b)
  rw [show a+b-a = b by ring, show a+b-b = a by ring] at h
  simp only [ho, intervalIntegral.integral_neg] at h
  linarith only [h]

private theorem split_arc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a b m : ℝ} (hm : a+b = 2*m)
    (he : ∀ x, f (a+b-x) = f x) (ho : ∀ x, g (a+b-x) = -g x) :
    (∫ x in a..b, (f x + g x)^2) =
      2 * (∫ x in a..m, f x ^ 2) + (∫ x in a..b, g x ^ 2) ∧
    (∫ x in a..b, (f x + g x)^2) =
      2 * (∫ x in m..b, f x ^ 2) + (∫ x in a..b, g x ^ 2) := by
  have hcross : (∫ x in a..b, 2 * f x * g x) = 0 := by
    apply odd_integral (f := fun x => 2 * f x * g x)
    intro x
    rw [he, ho, mul_neg]
  have hf' : Continuous (fun x => f x ^ 2) := hf.pow 2
  have hg' : Continuous (fun x => g x ^ 2) := hg.pow 2
  have hfg' : Continuous (fun x => f x ^ 2 + g x ^ 2) := hf'.add hg'
  have hmid := intervalIntegral.integral_comp_sub_left (a := a) (b := m)
    (fun x => f x ^ 2) (a+b)
  rw [show a+b-m = m by linarith only [hm], show a+b-a = b by ring] at hmid
  simp only [he] at hmid
  have hsum : (∫ x in a..b, (f x + g x)^2) =
      (∫ x in a..b, f x ^ 2) + (∫ x in a..b, g x ^ 2) := by
    have hc : Continuous (fun x => 2 * f x * g x) := (continuous_const.mul hf).mul hg
    have hw (x : ℝ) : (f x + g x)^2 = (f x ^ 2 + g x ^ 2) + 2 * f x * g x := by ring
    simp only [hw]
    rw [intervalIntegral.integral_add (hfg'.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _), hcross, add_zero,
      intervalIntegral.integral_add (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf'.intervalIntegrable a m) (hf'.intervalIntegrable m b)] at hsum
  constructor <;> linarith only [hsum, hmid]

private theorem single_sector (p : TrigPoly) {a b t : ℝ} (ht : 0 < t)
    (hlen : b-a = t*Real.pi) (ho : ∀ x, trigEval p (a+b-x) = -trigEval p x) :
    (∫ x in a..b, (trigEval p x)^2) ≤ t * ∫ x in a..b, angularEnergy p x := by
  let w : ℝ → ℝ := fun _ => 1
  have hw : HalfWeight w 1 :=
    ⟨intervalIntegrable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩, by simp [w]⟩
  have hab : a < b := sub_pos.mp (by rw [hlen]; exact mul_pos ht Real.pi_pos)
  have he : a+t*Real.pi = b := by linarith only [hlen]
  have hl : (b-a) / Real.pi = t := by
    rw [hlen, mul_div_cancel_right₀ _ Real.pi_pos.ne']
  have hz : (∫ x in (0 : ℝ)..Real.pi, w x * trigEval p (a+(b-a)/Real.pi*x)) = 0 := by
    have hu := half_angular_substitution (trigEval p) a t
    rw [he, odd_integral (a := a) (b := b) ho] at hu
    simpa only [w, one_mul, hl] using (mul_eq_zero.mp hu).resolve_left ht.ne'
  have hu := halfTrace_bound ⟨zero_lt_one, le_rfl⟩ hw (halfEstimate_full hw) p hab hz
  simp only [halfMass, w, one_mul, hl, oddCosRecip_one] at hu
  have hr := half_angular_substitution (fun x => (trigEval p x)^2) a t
  rw [he] at hr
  exact hr.symm.le.trans (mul_le_mul_of_nonneg_left hu ht.le)

private theorem sector_sum (p : TrigPoly) {h : ℝ}
    (hh : 0 < h) (hle : h ≤ Real.pi / 2) :
    (∫ x in -h..h, angularEnergy p x) +
    (∫ x in Real.pi-h..Real.pi+h, angularEnergy p x) ≤ dirichletEnergy p := by
  let f := angularEnergy p
  have hc := continuous_angularEnergy p
  have ht := (angularEnergy_periodic p).intervalIntegral_add_eq (-h) 0
  rw [zero_add, angularEnergy_total] at ht
  calc
    _ ≤ (∫ x in -h..h, f x) + (∫ x in h..-h+2*Real.pi, f x) := by
      exact add_le_add le_rfl (intervalIntegral.integral_mono_interval
        (by linarith only [hle] : h ≤ Real.pi-h)
        (by linarith only [hh] : Real.pi-h ≤ Real.pi+h)
        (by linarith only [hle] : Real.pi+h ≤ -h+2*Real.pi)
        (f := angularEnergy p) (Filter.Eventually.of_forall (angularEnergy_nonneg p)) (hc.intervalIntegrable _ _))
    _ = _ := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-h) h) (hc.intervalIntegrable h (-h+2*Real.pi))).trans ht

private theorem cosine_bound {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (p : TrigPoly)
    (hs : p.2 = 0)
    (hz : (∫ x in (0 : ℝ)..Real.pi, tailWeight t x * trigEval p x) = 0) :
    2 * tailMass t (trigEval p) ≤ oddCosRecip t * dirichletEnergy p := by
  have he (x : ℝ) : angularEnergy p (-x) = angularEnergy p x := by
    have hz₁ (n : ℕ) : sineCoeff p n = 0 := by simp [sineCoeff, hs]
    simp only [angularEnergy, angularEntry, hz₁, mul_zero, zero_mul, sub_self, add_zero,
      mul_neg, Real.cos_neg]
  have hr (x : ℝ) : angularEnergy p (2 * Real.pi - x) = angularEnergy p x := by
    rw [sub_eq_neg_add, angularEnergy_periodic p (-x), he]
  have h : (∫ x in (0 : ℝ)..Real.pi, angularEnergy p x) =
      ∫ x in Real.pi..2 * Real.pi, angularEnergy p x := by
    calc
      _ = ∫ x in (0 : ℝ)..Real.pi, angularEnergy p (2 * Real.pi - x) := by simp only [hr]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left, sub_zero,
          show 2 * Real.pi - Real.pi = Real.pi by ring]
  have hc := continuous_angularEnergy p
  have htot := angularEnergy_total p
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ Real.pi) (hc.intervalIntegrable _ _), ← h] at htot
  have harg (x : ℝ) : 0 + (Real.pi - 0) / Real.pi * x = x := by
    rw [sub_zero, div_self Real.pi_pos.ne', one_mul, zero_add]
  have hh := halfTrace_bound ⟨ht.1, ht.2.le⟩ (tailWeight_valid ht) (halfEstimate_tails ht) p
    Real.pi_pos (by simpa only [harg] using hz)
  simp only [harg] at hh
  rw [tailWeight_mass ht (analyticOnNhd_trigEval p).continuous] at hh
  rw [← htot, mul_add]
  linarith only [hh]

theorem symmetric_trace {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (p : TrigPoly)
    (hz : (∫ x in (0 : ℝ)..Real.pi, tailWeight t x * trigEval (p.1,0) x) = 0) :
    bdryL2 (symArcs t 2) p ≤ oddCosRecip t * dirichletEnergy p := by
  let c : TrigPoly := (p.1, 0)
  let s : TrigPoly := (0, p.2)
  let h := Real.pi*t/2
  have hh : 0 < h := half_pos (mul_pos Real.pi_pos ht.1)
  have hle : h ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right Real.pi_pos.le ht.2.le) zero_le_two
  have hsum (x : ℝ) : trigEval p x = trigEval c x + trigEval s x := by
    simp [trigEval, c, s]
  have henergy : dirichletEnergy p = dirichletEnergy c + dirichletEnergy s := by
    simp [dirichletEnergy, c, s, mul_add]
  have hc (x : ℝ) : trigEval c (-x) = trigEval c x := by
    simp [trigEval, c, mul_neg]
  have hs (x : ℝ) : trigEval s (-x) = -trigEval s x := by
    simp [trigEval, s, Finsupp.sum, Finset.sum_neg_distrib, mul_neg]
  have hc₁ (x : ℝ) : trigEval c (-h+h-x) = trigEval c x := by
    rw [neg_add_cancel, zero_sub, hc]
  have hs₁ (x : ℝ) : trigEval s (-h+h-x) = -trigEval s x := by
    rw [neg_add_cancel, zero_sub, hs]
  have hc₂ (x : ℝ) : trigEval c (Real.pi-h+(Real.pi+h)-x) = trigEval c x := by
    rw [show Real.pi-h+(Real.pi+h)-x = -x+2*Real.pi by ring, trigEval_periodic c (-x), hc]
  have hs₂ (x : ℝ) : trigEval s (Real.pi-h+(Real.pi+h)-x) = -trigEval s x := by
    rw [show Real.pi-h+(Real.pi+h)-x = -x+2*Real.pi by ring, trigEval_periodic s (-x), hs]
  have hfc := (analyticOnNhd_trigEval c).continuous
  have hfs := (analyticOnNhd_trigEval s).continuous
  have he₁ := (split_arc hfc hfs (a := -h) (b := h) (m := 0) (by ring) hc₁ hs₁).2
  have he₂ := (split_arc hfc hfs (a := Real.pi-h) (b := Real.pi+h) (m := Real.pi)
    (by ring) hc₂ hs₂).1
  have ha := single_sector s (a := -h) (b := h) ht.1 (by unfold h; ring) hs₁
  have hb := single_sector s (a := Real.pi-h) (b := Real.pi+h) ht.1 (by unfold h; ring) hs₂
  have hsin := add_le_add ha hb
  rw [← mul_add] at hsin
  have hsin' := (hsin.trans (mul_le_mul_of_nonneg_left (sector_sum s hh hle) ht.1.le)).trans
    (mul_le_mul_of_nonneg_right (lt_oddCosRecip ht).le (energy_nonneg s))
  have hcos := cosine_bound ht c rfl hz
  have hp : Function.Periodic (fun x => (trigEval p x)^2) (2 * Real.pi) := by
    intro x
    simp only [trigEval_periodic p x]
  rw [bdryL2, two_windows ht (f := fun x => (trigEval p x)^2)
    ((analyticOnNhd_trigEval p).continuous.pow 2) hp,
    henergy, mul_add]
  simp only [hsum]
  rw [he₁, he₂]
  rw [tailMass] at hcos
  linarith only [hcos, hsin']

end SunParts

theorem symmetric_first_eq_oddCosInf {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    steklovEig 1 (symArcs t 2) = oddCosInf t :=
  symmetric_first_eq_of_tails ht (SunParts.symmetric_trace ht)

theorem oddCosInf_le_symmetric_first {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    oddCosInf t ≤ steklovEig 1 (symArcs t 2) :=
  (symmetric_first_eq_oddCosInf ht).ge

end SteklovOdd
