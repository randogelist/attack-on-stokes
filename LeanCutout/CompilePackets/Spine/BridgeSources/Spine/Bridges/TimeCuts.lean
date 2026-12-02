
import Spine.Bridges.TimePartition
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

namespace AttackOnStokes.Bridges.TimeCuts

open MeasureTheory Set TimePartition
open scoped ENNReal InnerProductSpace Classical

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Force (V : Type*) [NormedAddCommGroup V] (T : ℝ) := Lp V 2 (volume.restrict (Icc 0 T))

private def keep (T : ℝ) (s : Set ℝ) (hs : MeasurableSet s) (f : Force V T) : Force V T :=
  ((Lp.memLp f).indicator hs).toLp (s.indicator f)

omit [InnerProductSpace ℝ V] in
private theorem keep_ae {T : ℝ} (s : Set ℝ) (hs : MeasurableSet s) (f : Force V T) :
    (keep T s hs f : ℝ → V) =ᵐ[volume.restrict (Icc 0 T)] s.indicator f :=
  MemLp.coeFn_toLp _

/-- The orthogonal time mask on actual Bochner square-integrable force. -/
def mask (T t : ℝ) : Force V T →L[ℝ] Force V T :=
  let L : Force V T →ₗ[ℝ] Force V T := {
    toFun := keep T (Ioc 0 t) measurableSet_Ioc
    map_add' f g := by
      apply Lp.ext
      filter_upwards [keep_ae (Ioc 0 t) measurableSet_Ioc (f+g),Lp.coeFn_add f g,
        Lp.coeFn_add (keep T (Ioc 0 t) measurableSet_Ioc f) (keep T (Ioc 0 t) measurableSet_Ioc g),
        keep_ae (Ioc 0 t) measurableSet_Ioc f,keep_ae (Ioc 0 t) measurableSet_Ioc g] with x h a b c e
      rw [h,b,Pi.add_apply,c,e]
      by_cases hx : x ∈ Ioc 0 t
      · simp only [indicator_of_mem hx]; exact a
      · simp [hx]
    map_smul' c f := by
      apply Lp.ext
      filter_upwards [keep_ae (Ioc 0 t) measurableSet_Ioc (c • f),Lp.coeFn_smul c f,
        Lp.coeFn_smul c (keep T (Ioc 0 t) measurableSet_Ioc f),keep_ae (Ioc 0 t) measurableSet_Ioc f] with x h a b e
      change keep T _ _ (c • f) x = (c • keep T _ _ f) x
      rw [h,b,Pi.smul_apply,e]
      by_cases hx : x ∈ Ioc 0 t <;> simp [hx,a] }
  L.mkContinuous 1 (fun f => by
    rw [one_mul]; apply Lp.norm_le_norm_of_ae_le
    filter_upwards [keep_ae (Ioc 0 t) measurableSet_Ioc f] with x h
    change ‖keep T (Ioc 0 t) measurableSet_Ioc f x‖ ≤ ‖f x‖; rw [h]
    by_cases hx : x ∈ Ioc 0 t <;> simp [hx])

theorem mask_ae {T : ℝ} (t : ℝ) (f : Force V T) :
    (mask T t f : ℝ → V) =ᵐ[volume.restrict (Icc 0 T)] (Ioc 0 t).indicator f := keep_ae (Ioc 0 t) measurableSet_Ioc f

theorem mask_min {T : ℝ} (a b : ℝ) (f : Force V T) :
    mask T a (mask T b f) = mask T (min a b) f := by
  apply Lp.ext
  filter_upwards [mask_ae a (mask T b f),mask_ae b f,mask_ae (min a b) f] with x ha hb hc
  rw [ha,hc]
  by_cases hx : x ∈ Ioc 0 a
  · rw [indicator_of_mem hx,hb]
    by_cases hy : x ∈ Ioc 0 b
    · simp [hy,show x ∈ Ioc 0 (min a b) from ⟨hx.1,le_min hx.2 hy.2⟩]
    · simp [hy,show x ∉ Ioc 0 (min a b) from fun e => hy ⟨e.1,e.2.trans (min_le_right _ _)⟩]
  · simp [hx,show x ∉ Ioc 0 (min a b) from fun e => hx ⟨e.1,e.2.trans (min_le_left _ _)⟩]

theorem mask_zero {T : ℝ} (f : Force V T) : mask T 0 f = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [mask_ae 0 f] with x hx; simpa using hx

theorem mask_end {T : ℝ} (f : Force V T) : mask T T f = f := by
  apply Lp.ext
  have hh : ∀ᵐ x ∂volume.restrict (Icc 0 T), x ∈ Ioc 0 T := by
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=0) (b:=T))]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [mask_ae T f,hh] with x he hx; simpa [hx] using he

theorem mask_split {T a b : ℝ} (ab : a ≤ b) (f : Force V T) :
    ‖mask T b f‖^2 = ‖mask T a f‖^2 + ‖mask T b f-mask T a f‖^2 := by
  let u := mask T a f
  let v := mask T b f
  have orth : ⟪u,v-u⟫_ℝ = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [mask_ae a f,mask_ae b f,Lp.coeFn_sub v u] with x ha hb hs
    change ⟪u x,(v-u) x⟫_ℝ = 0
    rw [hs]; change ⟪mask T a f x,mask T b f x-mask T a f x⟫_ℝ = 0
    rw [ha,hb]
    by_cases hx : x ∈ Ioc 0 a
    · simp [hx,show x ∈ Ioc 0 b from ⟨hx.1,hx.2.trans ab⟩]
    · simp [hx]
  have H := norm_add_sq_real u (v-u)
  rw [orth,mul_zero,add_zero,add_sub_cancel] at H
  exact H


/-- The squared norm of a single forcing-cell difference is exactly
its Bochner energy on that cell, in the untruncated source coordinates. -/
theorem mask_cell_energy {T a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ T) (f : Force V T) :
    ‖mask T b f-mask T a f‖^2 = ∫ t in Ioc a b, ‖f t‖^2 := by
  let μ := volume.restrict (Icc 0 T)
  have incl : Ioc a b ⊆ Icc 0 T := fun _ h => ⟨ha.trans h.1.le,h.2.trans hb⟩
  have rep : (fun t => ‖(mask T b f-mask T a f) t‖^2) =ᵐ[μ]
      (Ioc a b).indicator (fun t => ‖f t‖^2) := by
    filter_upwards [Lp.coeFn_sub (mask T b f) (mask T a f),mask_ae a f,mask_ae b f] with t hs h1 h2
    rw [hs,Pi.sub_apply,h1,h2]
    by_cases h : t ∈ Ioc a b
    · simp [h,show t ∈ Ioc 0 b from ⟨ha.trans_lt h.1,h.2⟩,show t ∉ Ioc 0 a from fun m => h.1.not_ge m.2]
    by_cases h' : t ∈ Ioc 0 a
    · simp [h,h',show t ∈ Ioc 0 b from ⟨h'.1,h'.2.trans ab⟩]
    · have h'' : t ∉ Ioc 0 b := fun m => h ⟨lt_of_not_ge (fun e => h' ⟨m.1,e⟩),m.2⟩
      simp [h,h',h'']
  calc
    _ = ∫ t, ‖(mask T b f-mask T a f) t‖^2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)
    _ = ∫ t, (Ioc a b).indicator (fun t => ‖f t‖^2) t ∂μ := integral_congr_ae rep
    _ = _ := by rw [integral_indicator measurableSet_Ioc,show μ.restrict (Ioc a b) = volume.restrict (Ioc a b) from Measure.restrict_restrict_of_subset incl]

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
abbrev Data (A V : Type*) [NormedAddCommGroup V] (T : ℝ) := WithLp 2 (A × Force V T)

def keepData (T t : ℝ) : Data A V T →L[ℝ] Data A V T :=
  let W := WithLp.prodContinuousLinearEquiv 2 ℝ A (Force V T)
  W.symm.toContinuousLinearMap.comp (((ContinuousLinearMap.id ℝ A).prodMap (mask T t)).comp W.toContinuousLinearMap)

def atCut {T : ℝ} {m : ℕ} (q : Mesh T m) (i : ℕ) := q.cut ⟨min i m,by omega⟩

theorem atCut_mono {T : ℝ} {m : ℕ} (q : Mesh T m) : Monotone (atCut q) :=
  fun _ _ h => q.strict.monotone (show min _ m ≤ min _ m from min_le_min_right _ h)

def prefixCut {T : ℝ} {m : ℕ} (q : Mesh T m) : ℕ → Data A V T →L[ℝ] Data A V T
  | 0 => 0
  | i+1 => keepData T (atCut q i)

theorem prefix_zero {T : ℝ} {m : ℕ} (q : Mesh T m) (x : Data A V T) : prefixCut q 0 x = 0 := rfl

theorem prefix_full {T : ℝ} {m : ℕ} (q : Mesh T m) (x : Data A V T) : prefixCut q (m+1) x = x := by
  apply WithLp.ofLp_injective; apply Prod.ext
  · rfl
  · change mask T (atCut q m) x.snd = x.snd
    have e : atCut q m = T := by unfold atCut; convert q.stop using 2; exact Fin.ext (min_self _)
    rw [e,mask_end]

set_option maxHeartbeats 1200000 in
theorem prefix_nested {T : ℝ} {m : ℕ} (q : Mesh T m) (i j : ℕ) (x : Data A V T) :
    prefixCut q i (prefixCut q j x) = prefixCut q (min i j) x := by
  cases i with
  | zero => simp [prefixCut]
  | succ i =>
    cases j with
    | zero => simp [prefixCut]
    | succ j =>
      rw [show min (i+1) (j+1) = min i j+1 by omega]
      apply WithLp.ofLp_injective; apply Prod.ext
      · rfl
      · change mask T (atCut q i) (mask T (atCut q j) x.snd) = mask T (atCut q (min i j)) x.snd
        rw [mask_min,(atCut_mono q).map_min]

theorem prefix_split {T : ℝ} {m : ℕ} (q : Mesh T m) (i : ℕ) (x : Data A V T) :
    ‖prefixCut q (i+1) x‖^2 = ‖prefixCut q i x‖^2 + ‖prefixCut q (i+1) x-prefixCut q i x‖^2 := by
  cases i with
  | zero => simp [prefixCut]
  | succ i =>
    repeat rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x.fst‖^2 + ‖mask T (atCut q (i+1)) x.snd‖^2 =
      (‖x.fst‖^2 + ‖mask T (atCut q i) x.snd‖^2) +
      (‖x.fst-x.fst‖^2 + ‖mask T (atCut q (i+1)) x.snd-mask T (atCut q i) x.snd‖^2)
    rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add,
      mask_split ((atCut_mono q) (Nat.le_succ i))]
    abel


theorem atCut_bounds {T : ℝ} {m : ℕ} (q : Mesh T m) (i : ℕ) : atCut q i ∈ Icc 0 T := by
  let j : Fin (m+1) := ⟨min i m,by omega⟩
  change 0 ≤ q.cut j ∧ q.cut j ≤ T
  exact ⟨by simpa only [q.start] using q.strict.monotone (Fin.zero_le j),
    by simpa only [q.stop] using q.strict.monotone (Fin.le_last j)⟩

theorem atCut_fin {T : ℝ} {m : ℕ} (q : Mesh T m) (i : Fin (m+1)) :
    atCut q i.val = q.cut i := by
  unfold atCut
  apply congrArg q.cut
  apply Fin.ext
  exact min_eq_left (Nat.lt_succ_iff.mp i.isLt)

theorem first_snd {T : ℝ} {m : ℕ} (q : Mesh T m) (x : Data A V T) :
    (prefixCut q 1 x).snd = 0 := by
  change mask T (atCut q 0) x.snd = 0
  rw [show atCut q 0 = 0 from q.start,mask_zero]

theorem energy_of_force_cell {T : ℝ} {m : ℕ} (q : Mesh T m) (i : Fin m) (x : Data A V T) :
    ‖prefixCut q (i.val+2) x-prefixCut q (i.val+1) x‖^2 =
      ∫ t in Ioc (q.cut i.castSucc) (q.cut i.succ), ‖x.snd t‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖x.fst-x.fst‖^2 + ‖mask T (atCut q (i.val+1)) x.snd - mask T (atCut q i.val) x.snd‖^2 = _
  rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add,
    mask_cell_energy (atCut_bounds q _).1 ((atCut_mono q) (Nat.le_succ i.val)) (atCut_bounds q _).2]
  rw [show atCut q i.val = q.cut i.castSucc from atCut_fin q i.castSucc,
    show atCut q (i.val+1) = q.cut i.succ from atCut_fin q i.succ]

#print axioms prefix_nested
#print axioms prefix_split

end
end AttackOnStokes.Bridges.TimeCuts
