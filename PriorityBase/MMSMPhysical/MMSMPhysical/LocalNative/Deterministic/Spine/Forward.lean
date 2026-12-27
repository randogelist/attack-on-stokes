import MMSMPhysical.LocalNative.Deterministic.Spine.Spatial

/-! The quartic clock runs backwards. Differentiate minus the terminal
propagator. Its derivative has the sign of the signed r7 kernel. -/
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
open Band

theorem rate_bridge {z f : ℝ → M.X} {r : ℝ} (h : Rate M ν z f r) :
    Rate M ν (fun t => bridge M (z t)) (fun t => bridge M (f t)) r := by
  unfold Rate at *
  have e (x : M.X) : twice M (bridge M x) = bridge M (twice M x) :=
    twice_comm M (bridgeSymbol M) x
  simp only [e]
  apply ((bridge M).hasFDerivAt.comp_hasDerivAt r h).congr_deriv
  rw [map_add,map_smul,map_sub]

def back (s δ : ℝ) (t : UnitTime) (q : ℝ) := s + δ * (t.val * (1-q^4))

theorem back_eq {s δ : ℝ} {t : UnitTime} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    back s δ t q = s + δ * (earlier t q).val := by
  have hr : 1 - q^4 ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ hq.1 hq.2), sub_le_self _ (by positivity)⟩
  have hu : t.val * (1 - q^4) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg t.property.1 hr.1,
     (mul_le_of_le_one_right t.property.1 hr.2).trans t.property.2⟩
  unfold earlier
  rw [Set.projIcc_of_mem _ hu] <;> rfl

theorem back_range {s δ : ℝ} {t : UnitTime} (hδ : 0 < δ) :
    MapsTo (back s δ t) (Icc 0 1) (Icc s (s+δ*t.val)) := by
  intro q hq
  have h := pow_le_one₀ hq.1 hq.2 (n := 4)
  exact ⟨le_add_of_nonneg_right (mul_nonneg hδ.le (mul_nonneg t.property.1 (sub_nonneg.mpr h))),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right t.property.1 (sub_le_self _ (by positivity))) hδ.le)⟩

theorem back_deriv (s δ : ℝ) (t : UnitTime) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (back s δ t) ((4 / q) * (-(δ * t.val * q^4))) q := by
  have h := ((((hasDerivAt_id' q).pow 4).const_sub (1 : ℝ)).const_mul t.val).const_mul δ
  apply (h.const_add s).congr_deriv
  field_simp
  <;> ring

variable {P : ProductFacts M} {s δ : ℝ} {z : ℝ → M.X}

theorem block_deriv (hd : 2 ≤ d) (N : Tensor M) (hδ : 0 < δ)
    (t : UnitTime) (ht : 0 < t.val) (n : ℕ) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (x : (N.kernel ν).Path) (hx : ∀ u, x u = bridge M (z (s+δ*u.val)))
    (hr : ∀ r ∈ Ioo s (s+δ*t.val), Rate M ν z (forcing P z) r) :
    HasDerivAt (fun w => -terminal M ν n (s+δ*t.val) (fun u => bridge M (z u)) (back s δ t w))
      (B M n (twice M ((N.kernel ν).integrand δ x x t q))) q := by
  let r := back s δ t q
  let τ := δ * t.val * q^4
  have hp : 0 < τ := mul_pos (mul_pos hδ ht) (pow_pos hq.1 _)
  have he : s+δ*t.val - r = τ := by unfold r τ back; ring
  have hm : r ∈ Ioo s (s+δ*t.val) := by
    refine ⟨lt_add_of_pos_right _ (mul_pos hδ (mul_pos ht (sub_pos.mpr ?_))),by linarith⟩
    exact pow_lt_one₀ hq.1.le hq.2 (by decide)
  have h := terminal_deriv hm.2.le n (rate_bridge (hr _ hm))
  have hi : x (earlier t q) = bridge M (z r) := by rw [hx]; unfold r; rw [back_eq ⟨hq.1.le,hq.2.le⟩]
  apply ((h.scomp q (back_deriv s δ t hq.1)).neg).congr_deriv
  change -(((4 / q) * (-τ)) • B M n (M.S ν (s+δ*t.val-r) (bridge M (forcing P z r)))) =
    B M n (twice M ((4 / q : ℝ) • N.P ν τ (x (earlier t q)) (x (earlier t q))))
  rw [he,hi,map_smul,kernel_transfer P N ν hd τ hp.le,smul_smul]
  unfold forcing
  rw [map_neg,map_neg,map_neg,smul_neg,neg_neg,map_smul]

/-- Integrate the projected rate with the two reversed clock endpoints. -/
private theorem integrate_back {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (L : V →L[ℝ] V) (g v : ℝ → V) (a b : V)
    (hi : IntervalIntegrable g volume 0 1) (hc : ContinuousOn v (Icc 0 1))
    (hd : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt v (L (g q)) q)
    (h₁ : v 1 = -(L a)) (h₀ : v 0 = -(L b)) :
    L b = L (a + ∫ q in (0 : ℝ)..1, g q) := by
  have hj : IntervalIntegrable (fun q => L (g q)) volume 0 1 :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  have he : (∫ q in (0 : ℝ)..1, L (g q)) = v 1 - v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun q => L (g q))
      zero_le_one hc hd hj
  rw [map_add, ← L.intervalIntegral_comp_comm hi, he, h₁, h₀,
    sub_neg_eq_add, add_neg_cancel_left]

theorem quartic (hd : 2 ≤ d) (N : Tensor M) (hδ : 0 < δ)
    (x : (N.kernel ν).Path) (hx : ∀ u, x u = bridge M (z (s+δ*u.val))) (t : UnitTime)
    (hc : ContinuousOn z (Icc s (s+δ*t.val)))
    (hr : ∀ r ∈ Ioo s (s+δ*t.val), Rate M ν z (forcing P z) r) :
    x t = M.S ν (δ*t.val) (bridge M (z s)) +
      intervalIntegral (E := M.X) ((N.kernel ν).integrand δ x x t) 0 1 volume := by
  rcases t.property.1.eq_or_lt with ht|ht
  · have hi : (N.kernel ν).integrand δ x x t = fun _ => (0 : M.X) := by
      funext q
      change (4 / q : ℝ) • N.P ν (δ * t.val * q ^ 4) (x (earlier t q)) (x (earlier t q)) = 0
      simp [← ht, N.P_nonpos ν (le_refl (0 : ℝ))]
    rw [hi, hx t, ← ht,mul_zero,add_zero,M.S_zero,intervalIntegral.integral_zero,add_zero]
  let w := fun u => bridge M (z u)
  have hw : ContinuousOn w (Icc s (s+δ*t.val)) := (bridge M).continuous.comp_continuousOn hc
  have hb : Continuous (back s δ t) := by unfold back; fun_prop
  have ht' : s ≤ s+δ*t.val := le_add_of_nonneg_right (mul_nonneg hδ.le ht.le)
  have e₁ : back s δ t 1 = s := by simp [back]
  have e₀ : back s δ t 0 = s+δ*t.val := by simp [back]
  have hS (v : M.X) : twice M (M.S ν (δ*t.val) v) = M.S ν (δ*t.val) (twice M v) :=
    twice_comm M (M.freeSymbol ν (δ*t.val)) v
  rw [hx t]
  apply twice_injective M
  apply band_ext (M := M)
  intro n
  refine integrate_back (V := M.X) ((B M n).comp (twice M))
    ((N.kernel ν).integrand δ x x t)
    (fun q => -terminal M ν n (s+δ*t.val) w (back s δ t q))
    (M.S ν (δ*t.val) (w s)) (w (s+δ*t.val)) ((N.kernel ν).integrable hδ x x t)
    ?_ (fun q hq => block_deriv hd N hδ t ht n hq x hx hr) ?_ ?_
  · exact ((terminal_cont (M := M) (z := w) hw ν n).comp hb.continuousOn (back_range hδ)).neg
  · change -terminal M ν n (s+δ*t.val) w (back s δ t 1) =
      -(B M n (twice M (M.S ν (δ*t.val) (w s))))
    rw [e₁, terminal_at M ν n _ w ht', add_sub_cancel_left, hS]
  · change -terminal M ν n (s+δ*t.val) w (back s δ t 0) =
      -(B M n (twice M (w (s+δ*t.val))))
    rw [e₀, terminal_end]

theorem forward_path {S : Model i M} (hd : 2 ≤ d) (c : CoreLaw S) (r : SliceFacts S P ν)
    (N : Tensor M) {a : Data i} {u : ℝ → SpaceField i} {p : ℝ → ScalarField i} {H : ℝ}
    (sol : Solves i ν a u p H) (hs : 0 ≤ s) (hδ : 0 < δ) (hl : s+δ < H) :
    Continuous (fun t : UnitTime => S.lift (u (s+δ*t.val))) ∧
    ∀ t : UnitTime, S.lift (u (s+δ*t.val)) = M.S ν (δ*t.val) (S.lift (u s)) +
      intervalIntegral (E := M.X) (fun q => (N.kernel ν).block δ t q
        (S.lift (u (s+δ*(earlier t q).val))) (S.lift (u (s+δ*(earlier t q).val)))) 0 1 volume := by
  let z := fun t => S.high (u t)
  have hm (t : UnitTime) : s+δ*t.val ∈ Ico (0 : ℝ) H :=
    ⟨add_nonneg hs (mul_nonneg hδ.le t.property.1),
     (add_le_add le_rfl (mul_le_of_le_one_right hδ.le t.property.2)).trans_lt hl⟩
  have he (t : ℝ) (ht : t ∈ Ico (0 : ℝ) H) : S.lift (u t) = bridge M (z t) :=
    (S.identify c (r.represented _ _ _ _ sol _ ht)).2.2.symm
  have hc : ContinuousOn z (Ico 0 H) := r.continuous _ _ _ _ sol
  have hx : Continuous (fun t : UnitTime => S.lift (u (s+δ*t.val))) := by
    have e : (fun t : UnitTime => S.lift (u (s+δ*t.val))) =
        fun t : UnitTime => bridge M (z (s+δ*t.val)) := funext fun t => he _ (hm t)
    rw [e]
    exact (bridge M).continuous.comp (hc.comp_continuous (by fun_prop) hm)
  refine ⟨hx,?_⟩
  intro t
  let x : (N.kernel ν).Path := ⟨fun t => S.lift (u (s+δ*t.val)),hx⟩
  rw [he s ⟨hs, by linarith⟩]
  exact quartic (P := P) (z := z) hd N hδ x (fun u => he _ (hm u)) t
    (hc.mono fun _ hr => ⟨hs.trans hr.1,hr.2.trans_lt (hm t).2⟩)
    (fun _ hr => r.tested _ _ _ _ sol _ ⟨hs.trans_lt hr.1,hr.2.trans (hm t).2⟩)

end MMSMPhysical.LocalNative.Deterministic
end
