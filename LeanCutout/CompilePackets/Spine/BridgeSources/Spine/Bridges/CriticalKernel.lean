import Spine.Bridges.WR05C_L5_TRACE_Native
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace AttackOnStokes.Bridges.CriticalKernel
open MeasureTheory Set Metric FourierTrace
open scoped ENNReal
noncomputable section

private def profile (p : ℕ) (a : ℝ) : ℝ :=
  (if a<2 then (2:ℝ)^p*a⁻¹^p else 0)+(2/(1+a))^(2*p)

private theorem prof_pos (p : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ profile p a := by
  unfold profile; split <;> positivity

private theorem skew_bound {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : 1 ≤ a+b) :
    a⁻¹^p*b⁻¹^p ≤ profile p a := by
  have hb : 0 < b := by linarith
  by_cases h : a<2
  · have hb' : b⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hb]; linarith
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hb.le) hb' p) (pow_nonneg (inv_nonneg.mpr ha) p)
    rw [profile,if_pos h,mul_comm ((2:ℝ)^p)]
    exact H.trans (le_add_of_nonneg_right (by positivity))
  · have ha' : 0 < a := by linarith [not_lt.mp h]
    have HB := pow_le_pow_left₀ (inv_nonneg.mpr hb.le) (inv_anti₀ ha' hab) p
    have HA : a⁻¹ ≤ 2/(1+a) := by
      apply (le_div_iff₀ (by linarith)).mpr
      rw [mul_add,mul_one,inv_mul_cancel₀ ha'.ne']; linarith [inv_le_one_of_one_le₀ (by linarith [not_lt.mp h] : 1 ≤ a)]
    calc a⁻¹^p*b⁻¹^p ≤ a⁻¹^p*a⁻¹^p := mul_le_mul_of_nonneg_left HB (by positivity)
         _ = a⁻¹^(2*p) := by rw [two_mul,pow_add]
         _ ≤ (2/(1+a))^(2*p) := pow_le_pow_left₀ (inv_nonneg.mpr ha) HA _
         _ = _ := by rw [profile,if_neg h,zero_add]

private theorem uniform_point {p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 1 ≤ a+b) :
    a⁻¹^p*b⁻¹^p ≤ profile p a+profile p b := by
  rcases le_total a b with h|h
  · exact (skew_bound ha h hs).trans (le_add_of_nonneg_right (prof_pos p hb))
  · rw [mul_comm,add_comm]
    exact (skew_bound hb h (by linarith)).trans (le_add_of_nonneg_right (prof_pos p ha))

/-- The nonzero-output homogeneous convolution test before scaling out the physical 2π. -/
def integrand {n : ℕ} (p : ℕ) (z x : Euclidean n) := ‖x‖⁻¹^p*‖z-x‖⁻¹^p

private theorem int_profile (d : ℕ) :
    Integrable (fun x : Euclidean (d+3) => profile (d+2) ‖x‖) volume := by
  let p := d+2
  have dim : Module.finrank ℝ (Euclidean (d+3))=d+3 := by simp
  have local' : IntegrableOn (fun x : Euclidean (d+3) => ‖x‖⁻¹^p) (ball 0 2) volume := by
    apply integrableOn_ball_of_norm_le_rpow (α:=(p:ℝ)) (C:=1) (by rw [dim]; omega) (by rw [dim]; dsimp [p]; push_cast; linarith)
    · apply Filter.Eventually.of_forall; intro x
      simp [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,inv_pow]
    · fun_prop
  have near := (local'.integrable_indicator measurableSet_ball).const_mul ((2:ℝ)^p)
  have tail : Integrable (fun x : Euclidean (d+3) => (2/(1+‖x‖))^(2*p)) volume := by
    have h := integrable_one_add_norm (μ:=(volume : Measure (Euclidean (d+3)))) (r:=((2*p:ℕ):ℝ)) (by rw [dim]; dsimp [p]; push_cast; linarith)
    apply (h.const_mul ((2:ℝ)^(2*p))).congr
    apply Filter.Eventually.of_forall; intro x
    dsimp only
    rw [div_pow,Real.rpow_neg (by positivity),Real.rpow_natCast,div_eq_mul_inv]
  apply (near.add tail).congr; apply Filter.Eventually.of_forall; intro x
  by_cases h : ‖x‖<2 <;> simp [profile,Set.indicator,Metric.mem_ball,dist_zero_right,h,p]

theorem unit_bound (d : ℕ) (z : Euclidean (d+3)) (hz : ‖z‖=1) :
    Integrable (integrand (d+2) z) volume ∧
    (∫ x, integrand (d+2) z x) ≤ 2* ∫ x : Euclidean (d+3), profile (d+2) ‖x‖ := by
  let F (x : Euclidean (d+3)) := profile (d+2) ‖x‖
  have known : Integrable F volume := int_profile d
  have shifted : Integrable (fun x => F (z-x)) volume := known.comp_sub_left z
  have bound (x : Euclidean (d+3)) : integrand (d+2) z x ≤ F x + F (z-x) := by
    apply uniform_point (norm_nonneg _) (norm_nonneg _)
    rw [← hz]; simpa only [add_sub_cancel] using norm_add_le x (z-x)
  have hi : Integrable (integrand (d+2) z) volume := by
    apply (known.add shifted).mono' (by unfold integrand; fun_prop)
    exact .of_forall fun x => (Real.norm_of_nonneg (by unfold integrand; positivity)).le.trans (bound x)
  refine ⟨hi,(integral_mono hi (known.add shifted) bound).trans_eq ?_⟩
  change (∫ x, F x+F (z-x))=2*∫ x,F x
  rw [integral_add known shifted,integral_sub_left_eq_self F volume z,two_mul]

private theorem scaled {n : ℕ} (p : ℕ) {c : ℝ} (hc : 0 ≤ c) (z x : Euclidean n) :
    integrand p (c • z) (c • x) = c⁻¹^(2*p)*integrand p z x := by
  simp only [integrand,← smul_sub,norm_smul,Real.norm_of_nonneg hc,mul_inv_rev,mul_pow,two_mul,pow_add]
  ring

/-- Lebesgue scaling removes the wave number for every positive radius.
Both singularities and the infinite tail are genuinely integrable. -/
theorem normalized (d : ℕ) (z : Euclidean (d+3)) (hz : z ≠ 0) :
    Integrable (integrand (d+2) z) volume ∧
    ‖z‖^(d+1) * (∫ x, integrand (d+2) z x) ≤ 2* ∫ x : Euclidean (d+3), profile (d+2) ‖x‖ := by
  let c := ‖z‖
  let v := c⁻¹ • z
  have hc : 0 < c := norm_pos_iff.mpr hz
  have hv : ‖v‖=1 := by rw [show v=c⁻¹ • z from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]; exact inv_mul_cancel₀ hc.ne'
  have back : c • v=z := by rw [show v=c⁻¹ • z from rfl,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  obtain ⟨int,B⟩ := unit_bound d v hv
  have scale (x : Euclidean (d+3)) : integrand (d+2) z (c • x) = c⁻¹^(2*(d+2))*integrand (d+2) v x := by
    conv_lhs => arg 2; rw [← back]
    exact scaled _ hc.le _ _
  have dim : Module.finrank ℝ (Euclidean (d+3))=d+3 := by simp
  have e := Measure.integral_comp_smul_of_nonneg volume (integrand (d+2) z) c (hR:=hc.le)
  rw [dim,smul_eq_mul] at e
  simp_rw [scale] at e
  rw [integral_const_mul] at e
  have P : c^(d+1)*c^(d+3)=c^(2*(d+2)) := by rw [← pow_add]; congr 1; omega
  have N : c^(d+3) ≠ 0 := pow_ne_zero _ hc.ne'
  refine ⟨(integrable_comp_smul_iff volume _ hc.ne').mp ((int.const_mul _).congr (.of_forall fun x => (scale x).symm)),?_⟩
  apply le_trans _ B
  change c^(d+1)*_ ≤ _
  apply le_of_eq
  calc c^(d+1)*(∫ x, integrand (d+2) z x) = c^(2*(d+2))*((c^(d+3))⁻¹*(∫ x, integrand (d+2) z x)) := by rw [← P]; field_simp
       _ = _ := by rw [← e,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hc.ne'),one_mul]

/-- Wave length in the unit-period physical Fourier convention. -/
def length {n : ℕ} (z : Euclidean n) := 2*Real.pi*‖z‖
def physical {n : ℕ} (p : ℕ) (z x : Euclidean n) := (length x)⁻¹^p*(length (z-x))⁻¹^p

private theorem factor {n : ℕ} (p : ℕ) (z x : Euclidean n) :
    physical p z x = (2*Real.pi)⁻¹^(2*p)*integrand p z x := by
  simp only [physical,length,integrand,mul_inv_rev,mul_pow,two_mul,pow_add]; ring

/-- The squared diagonal constant registered for Euclidean dimension d+3.
The inverse powers at the two excluded points vanish; both are Lebesgue-null. -/
def constantSq (d : ℕ) := sSup (Set.range fun z : {z : Euclidean (d+3) // z ≠ 0} =>
    (length z.1)^(d+1) * ∫ x, physical (d+2) z.1 x)

theorem euclidean_kernel (d : ℕ) :
    BddAbove (Set.range fun z : {z : Euclidean (d+3) // z ≠ 0} => (length z.1)^(d+1) * ∫ x, physical (d+2) z.1 x) ∧
    ∀ z : Euclidean (d+3), z ≠ 0 → Integrable (physical (d+2) z) volume ∧
      (length z)^(d+1) * (∫ x, physical (d+2) z x) ≤ constantSq d := by
  let A := (2*Real.pi)^(d+1)*(2*Real.pi)⁻¹^(2*(d+2))
  have pos : 0 ≤ A := by dsimp [A]; positivity
  have bounds : BddAbove (Set.range fun z : {z : Euclidean (d+3) // z ≠ 0} => (length z.1)^(d+1) * ∫ x, physical (d+2) z.1 x) := by
    refine ⟨A*(2*∫ x : Euclidean (d+3), profile (d+2) ‖x‖),?_⟩
    rintro _ ⟨z,rfl⟩
    have H := mul_le_mul_of_nonneg_left (normalized d z.1 z.2).2 pos
    simp_rw [factor]; rw [integral_const_mul]
    change (2*Real.pi*‖z.1‖)^(d+1)*_ ≤ _
    rw [mul_pow]; dsimp only [A] at H ⊢; linarith only [H]
  refine ⟨bounds,fun z hz => ⟨?_,?_⟩⟩
  · have H := (normalized d z hz).1.const_mul ((2*Real.pi)⁻¹^(2*(d+2)))
    exact H.congr (.of_forall fun x => (factor (d+2) z x).symm)
  · exact le_csSup bounds ⟨⟨z,hz⟩,rfl⟩

#print axioms euclidean_kernel
#print axioms normalized
#print axioms unit_bound
end
end AttackOnStokes.Bridges.CriticalKernel