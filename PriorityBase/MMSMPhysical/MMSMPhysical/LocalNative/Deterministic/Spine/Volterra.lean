import MMSMPhysical.LocalNative.Deterministic.Spine.Forward
import Mathlib.Analysis.Normed.Operator.Banach

/-! No smallness condition on the time span or on the fixed path.
Split the quartic integral at a. The far part gains a factor a from
the exponential weight, and the near part has length a. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {M : Chart d Ω}
open scoped NNReal
namespace Volterra

variable (H : HeatKernel ν) {δ a : ℝ}

/-- Retain the time factor in the r5 block_norm proof. -/
theorem block_fourth {δ : ℝ} (hδ : 0 < δ) (t : UnitTime) {z : ℝ} (hz : 0 < z) :
  ‖H.block δ t z‖ ^ 4 ≤ H.radius δ ^ 4 * t.val := by
  have ht := t.property.1
  have hs : 0 ≤ δ * t.val * z ^ 4 := mul_nonneg (mul_nonneg hδ.le ht) (by positivity)
  rw [H.radius_fourth hδ, block]
  have hscale := ContinuousLinearMap.opNorm_smul_le (4 / z : ℝ)
    (H.P (δ * t.val * z ^ 4))
  refine (pow_le_pow_left₀ (norm_nonneg _) hscale 4).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hz), mul_pow]
  calc
    _ ≤ (4 / z) ^ 4 * (H.D ^ 4 * (δ * t.val * z ^ 4 / ν.val ^ 3)) :=
      mul_le_mul_of_nonneg_left (H.regularized _ hs) (by positivity)
    _ = H.K * δ * t.val := by
      rw [div_pow, div_mul_eq_mul_div]
      apply (div_eq_iff (pow_ne_zero 4 hz.ne')).mpr
      unfold K
      ring

def speed (a : ℝ) := (a^8)⁻¹

theorem tail_gain (ha : 0 < a) (t : UnitTime) {q : ℝ} (h : a ≤ q) :
    t.val ≤ (a * Real.exp (speed a * (t.val*q^4))) ^ 4 := by
  have ht := t.property.1
  have hm := pow_le_pow_left₀ ha.le h 4
  let u := speed a * (t.val * q^4)
  have hu : 0 ≤ u := by unfold u speed; positivity
  have hv : u ≤ Real.exp u ^ 4 :=
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp u)).trans
      (le_self_pow₀ (Real.one_le_exp_iff.mpr hu) (by decide))
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ a^4))
  calc
    t.val = a^4 * (speed a * (t.val * a^4)) := by unfold speed; field_simp
    _ ≤ a^4 * u := by
      unfold u speed
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm ht) (by positivity)) (by positivity)

theorem tail_block (hδ : 0 < δ) (ha : 0 < a) (t : UnitTime) {q : ℝ} (h : a ≤ q) :
    ‖H.block δ t q‖ ≤ H.radius δ * (a * Real.exp (speed a * (t.val*q^4))) := by
  have hp := H.radius_nonneg δ
  have hf := (block_fourth H hδ t (ha.trans_le h)).trans
    (mul_le_mul_of_nonneg_left (tail_gain ha t h) (by positivity : 0 ≤ H.radius δ ^ 4))
  rw [← mul_pow] at hf
  exact le_of_not_gt fun hl => (not_lt_of_ge hf)
    (pow_lt_pow_left₀ hl (by positivity) (by decide : (4 : ℕ) ≠ 0))

theorem weighted_integrand (ha : 0 < a) (u v : H.Path) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r : UnitTime, ‖u r‖ * ‖v r‖ ≤ Real.exp (speed a * r.val) * C)
    (t : UnitTime) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {b : ℝ} (hb : 0 ≤ b)
    (hB : ‖H.block δ t q‖ ≤ H.radius δ * (b * Real.exp (speed a * (t.val*q^4)))) :
    ‖H.integrand δ u v t q‖ ≤ b * (H.radius δ * (Real.exp (speed a * t.val) * C)) := by
  have hp := H.radius_nonneg δ
  let r := earlier t q
  have he : t.val*q^4 + r.val = t.val := by
    have hu := back_eq (s := 0) (δ := 1) (t := t) hq
    unfold back at hu
    unfold r
    linarith
  have hl := (H.block δ t q).le_of_opNorm₂_le_of_le hB (le_refl ‖u r‖) (le_refl ‖v r‖)
  rw [mul_assoc _ ‖u r‖] at hl
  refine hl.trans ((mul_le_mul_of_nonneg_left (h r) (by positivity)).trans ?_)
  apply le_of_eq
  have hex : Real.exp (speed a * (t.val*q^4)) * Real.exp (speed a * r.val) =
      Real.exp (speed a * t.val) := by rw [← Real.exp_add,← mul_add,he]
  conv_rhs => rw [← hex]
  ring

theorem pointwise (hδ : 0 < δ) (ha : 0 < a) (ha' : a ≤ 1) (u v : H.Path)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r : UnitTime, ‖u r‖ * ‖v r‖ ≤ Real.exp (speed a * r.val) * C)
    (t : UnitTime) : ‖(show H.Path from H.Q δ u v) t‖ ≤
      2*a*(H.radius δ * (Real.exp (speed a * t.val) * C)) := by
  let f := H.integrand δ u v t
  let D := H.radius δ * (Real.exp (speed a * t.val) * C)
  have hp := H.radius_nonneg δ
  have hp' : 0 ≤ D := by unfold D; positivity
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (H.integrable hδ u v t)
  have hi₀ : IntervalIntegrable f volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr
      (hi.mono_set (Icc_subset_Icc_right ha'))
  have hi₁ : IntervalIntegrable f volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha').mpr
      (hi.mono_set (Icc_subset_Icc_left ha.le))
  have hs (q : ℝ) (hq : q ∈ Ι (0 : ℝ) a) : ‖f q‖ ≤ D := by
    rw [uIoc_of_le ha.le] at hq
    have hx : 1 ≤ Real.exp (speed a * (t.val*q^4)) := by
      have ht := t.property.1
      apply Real.one_le_exp_iff.mpr
      unfold speed; positivity
    have hb := (H.block_norm hδ t hq.1).trans
      (le_mul_of_one_le_right hp (show 1 ≤ 1 * Real.exp (speed a * (t.val*q^4)) by simpa using hx))
    simpa only [one_mul] using weighted_integrand H ha u v hC h t
      ⟨hq.1.le,hq.2.trans ha'⟩ zero_le_one hb
  have hl (q : ℝ) (hq : q ∈ Ι a (1 : ℝ)) : ‖f q‖ ≤ a * D := by
    rw [uIoc_of_le ha'] at hq
    exact weighted_integrand H ha u v hC h t ⟨(ha.trans hq.1).le,hq.2⟩ ha.le
      (tail_block H hδ ha t hq.1.le)
  rw [H.Q_apply hδ,← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
  refine (norm_add_le _ _).trans ((add_le_add
    (intervalIntegral.norm_integral_le_of_norm_le_const hs)
    (intervalIntegral.norm_integral_le_of_norm_le_const hl)).trans ?_)
  rw [sub_zero,abs_of_pos ha,abs_of_nonneg (sub_nonneg.mpr ha')]
  change _ ≤ 2*a*D
  nlinarith [mul_nonneg (sq_nonneg a) hp']

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def CausalBound (K : C(UnitTime,V) →L[ℝ] C(UnitTime,V)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ u : C(UnitTime,V),
    ∀ D : ℝ, 0 ≤ D → (∀ r : UnitTime, ‖u r‖ ≤ Real.exp (speed a * r.val) * D) →
    ∀ r : UnitTime, ‖K u r‖ ≤ Real.exp (speed a * r.val) * ((a*C)*D)

theorem left (hδ : 0 < δ) (x : H.Path) :
    CausalBound (V := H.B.X) (H.Q δ x) := by
  have hp := H.radius_nonneg δ
  refine ⟨2 * H.radius δ * ‖x‖,by positivity,?_⟩
  intro a ha ha' u D hD hu r
  have hm (t : UnitTime) : ‖x t‖ * ‖u t‖ ≤ Real.exp (speed a * t.val) * (‖x‖ * D) := by
    refine (mul_le_mul (x.norm_coe_le_norm t) (hu t) (norm_nonneg _) (norm_nonneg _)).trans_eq ?_
    ring
  exact (pointwise H hδ ha ha' x u (mul_nonneg (norm_nonneg _) hD) hm r).trans_eq (by ring)

theorem right (hδ : 0 < δ) (x : H.Path) :
    CausalBound (V := H.B.X) ((H.Q δ).flip x) := by
  have hp := H.radius_nonneg δ
  refine ⟨2 * H.radius δ * ‖x‖,by positivity,?_⟩
  intro a ha ha' u D hD hu r
  have hm (t : UnitTime) : ‖u t‖ * ‖x t‖ ≤ Real.exp (speed a * t.val) * (‖x‖ * D) := by
    refine (mul_le_mul (hu t) (x.norm_coe_le_norm t) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  exact (pointwise H hδ ha ha' u x (mul_nonneg (norm_nonneg _) hD) hm r).trans_eq (by ring)

variable {K L : C(UnitTime,V) →L[ℝ] C(UnitTime,V)}

theorem CausalBound.add (h : CausalBound K) (g : CausalBound L) :
    CausalBound (K+L) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨E,hE,g⟩ := g
  refine ⟨C+E,add_nonneg hC hE,?_⟩
  intro a ha ha' u D hD hu t
  exact ((norm_add_le (K u t) (L u t)).trans (add_le_add (h a ha ha' u D hD hu t)
    (g a ha ha' u D hD hu t))).trans_eq (by ring)

def weight (l : ℝ) (x : C(UnitTime,V)) : C(UnitTime,V) where
  toFun t := Real.exp (l*t.val) • x t
  continuous_toFun := by fun_prop

theorem cancel (l : ℝ) (x : C(UnitTime,V)) : weight (-l) (weight l x) = x := by
  apply ContinuousMap.ext
  intro t
  change Real.exp (-l*t.val) • Real.exp (l*t.val) • x t = _
  rw [smul_smul,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_smul]

theorem sub (l : ℝ) (x y : C(UnitTime,V)) :
    weight l (x-y) = weight l x - weight l y := by
  apply ContinuousMap.ext
  intro t
  exact smul_sub (Real.exp (l*t.val)) (x t) (y t)

theorem contract (h : CausalBound K) :
    ∃ l : ℝ, ∀ u : C(UnitTime,V), ‖weight (-l) (K (weight l u))‖ ≤ 1/2 * ‖u‖ := by
  obtain ⟨C,hC,h⟩ := h
  let a := (2 * (C+1))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2*(C+1))
  have hk : a*C ≤ 1/2 := by
    unfold a
    rw [inv_mul_le_iff₀ (by positivity : 0 < 2*(C+1))]
    linarith
  refine ⟨speed a,?_⟩
  intro u
  have hu (t : UnitTime) : ‖weight (speed a) u t‖ ≤ Real.exp (speed a*t.val) * ‖u‖ := by
    change ‖Real.exp _ • u t‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm t) (Real.exp_pos _).le
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 1/2 * ‖u‖)).mpr
  intro t
  change ‖Real.exp (-speed a*t.val) • K (weight (speed a) u) t‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (h a ha ha' _ _ (norm_nonneg _) hu t).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) (Real.exp_pos _).le)

variable [CompleteSpace V]

theorem solve (h : CausalBound K) (f : C(UnitTime,V)) : ∃! y, y = f + K y := by
  obtain ⟨l,hk⟩ := contract h
  let F := fun u => weight (-l) (f + K (weight l u))
  have hd (x y : C(UnitTime,V)) : dist (F x) (F y) ≤ 1/2 * dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    unfold F
    rw [← sub,add_sub_add_left_eq_sub,← map_sub,← sub]
    exact hk (x-y)
  let k : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hf : ContractingWith k F :=
    ⟨by change (1 : ℝ) / 2 < 1; norm_num, LipschitzWith.of_dist_le_mul hd⟩
  let u := ContractingWith.fixedPoint F hf
  have he : F u = u := hf.fixedPoint_isFixedPt.eq
  refine ⟨weight l u,?_,?_⟩
  · have hh := congrArg (weight l) he
    unfold F at hh
    rw [show weight l (weight (-l) (f + K (weight l u))) = f + K (weight l u) by
      simpa only [neg_neg] using cancel (-l) (f + K (weight l u))] at hh
    exact hh.symm
  · intro y hy
    have hc : weight l (weight (-l) y) = y := by simpa only [neg_neg] using cancel (-l) y
    have hfy : F (weight (-l) y) = weight (-l) y := by unfold F; rw [hc,← hy]
    have hi := hd (weight (-l) y) u
    rw [hfy,he] at hi
    have heq : weight (-l) y = u :=
      dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
    rw [heq] at hc
    exact hc.symm

theorem inverse (h : CausalBound K) :
    ∃ e : C(UnitTime,V) ≃L[ℝ] C(UnitTime,V), ∀ y, e y = y - K y := by
  let A := ContinuousLinearMap.id ℝ C(UnitTime,V) - K
  have hi : Function.Injective A := by
    intro x y he
    have hx : x = A x + K x := (sub_add_cancel x (K x)).symm
    have hy : y = A x + K y := by rw [he]; exact (sub_add_cancel y (K y)).symm
    exact (solve h (A x)).unique hx hy
  have hs : Function.Surjective A := by
    intro f
    obtain ⟨y,hy,_⟩ := solve h f
    exact ⟨y,sub_eq_iff_eq_add.mpr hy⟩
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),fun _ => rfl⟩

end Volterra
end MMSMPhysical.LocalNative.Deterministic
end
