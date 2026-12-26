import Spine.WXRate
import Spine.SeriesRemainder
import Spine.IntervalTrace
import Spine.CenterScale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform persistence of strict finite-series estimates for moving sectors.
A fixed physical test controls the change of density. A finite frequency
cutoff and compactness of the coefficient sphere make the estimate uniform. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

private theorem wx_open_weight {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b : ℝ}
    (hab : a < b) : ∃ t, HalfWeight (sectorWeight Γ a b) t := by
  refine ⟨(∫ x in a..b, diskDensity Γ x) / (b-a), wxHalfWeight hm hab ?_⟩
  exact (mul_div_cancel₀ _ (sub_pos.mpr hab).ne').symm

private theorem wx_sector_fixed {Γ : Set ℝ} (hm : MeasurableSet Γ)
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b) :
    (∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ a b x * g (a + (b-a)/Real.pi*x)) =
      Real.pi / (b-a) * ((∫ y in (0 : ℝ)..b, diskDensity Γ y * g y) -
        (∫ y in (0 : ℝ)..a, diskDensity Γ y * g y)) := by
  let f (y : ℝ) := diskDensity Γ y * g y
  have hi : ∀ u v, IntervalIntegrable f volume u v := diskDensity_mul_integrable hm hg
  have he : (∫ y in (0 : ℝ)..b, f y) - (∫ y in (0 : ℝ)..a, f y) = ∫ y in a..b, f y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b), add_sub_cancel_left]
  change (∫ x in (0 : ℝ)..Real.pi, f (a + (b-a)/Real.pi*x)) =
    Real.pi / (b-a) * ((∫ y in (0 : ℝ)..b, f y) - (∫ y in (0 : ℝ)..a, f y))
  rw [he, intervalIntegral.integral_comp_add_mul f
    (div_pos (sub_pos.mpr hab) Real.pi_pos).ne' a,
    mul_zero, add_zero, div_mul_cancel₀ _ Real.pi_pos.ne', add_comm a (b-a),
    sub_add_cancel, inv_div, smul_eq_mul]

private noncomputable def wxExt {M : ℕ} (v : Fin M → ℝ) (i : ℕ) : ℝ :=
  if hi : i < M then v ⟨i, hi⟩ else 0

private theorem wxExt_cont {M : ℕ} : Continuous (@wxExt M) := by
  apply continuous_pi
  intro i
  by_cases hi : i < M
  · simp only [wxExt, dif_pos hi]
    exact continuous_apply _
  · simp only [wxExt, dif_neg hi]
    exact continuous_const

private theorem wxExt_pos {M : ℕ} {v : Fin M → ℝ} (hv : v ≠ 0) :
    0 < halfCost (wxExt v) M := by
  have hx : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hx
  unfold halfCost
  refine mul_pos Real.pi_div_two_pos (Finset.sum_pos' ?_ ?_)
  · intro j _
    exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · refine ⟨i.val, Finset.mem_range.mpr i.isLt, ?_⟩
    rw [wxExt, dif_pos i.isLt]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (sq_pos_of_ne_zero hi)

private theorem wx_variation {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..Real.pi, w x * f x) ≤
      (∫ x in (0 : ℝ)..Real.pi, w x * g x) +
        ∫ x in (0 : ℝ)..Real.pi, |f x - g x| := by
  have hi := hw.integrable.mul_continuousOn hg.continuousOn
  have hj : IntervalIntegrable (fun x => |f x - g x|) volume 0 Real.pi :=
    (hf.sub hg).abs.intervalIntegrable (0 : ℝ) Real.pi (μ := volume)
  rw [← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (hw.integrable.mul_continuousOn hf.continuousOn) (hi.add hj) ?_
  intro x hx
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self (f x - g x))
    (hw.bounds x hx).1).trans (mul_le_of_le_one_left (abs_nonneg _) (hw.bounds x hx).2)
  rw [mul_sub] at hh
  exact sub_le_iff_le_add'.mp hh

private theorem wx_cont_int {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
    [LocallyCompactSpace Z] {f : Z → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun z : Z => ∫ x in (0 : ℝ)..Real.pi, f z x) := by
  have hc := continuous_parametric_integral_of_continuous (μ := volume)
    (s := Icc (0 : ℝ) Real.pi) (f := f) hf isCompact_Icc
  simpa only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc] using hc

set_option maxHeartbeats 600000 in
private theorem wx_move {Γ : Set ℝ} (hm : MeasurableSet Γ)
    {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] [LocallyCompactSpace Z]
    {P Q B : Z → ℝ} {z₀ : Z} {f : Z → ℝ → ℝ}
    (hp : Continuous P) (hq : Continuous Q) (hB : Continuous B)
    (hf : Continuous (Function.uncurry f)) (hab : P z₀ < Q z₀)
    (h : (∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ (P z₀) (Q z₀) x * f z₀ x) < B z₀) :
    ∀ᶠ z in 𝓝 z₀, (∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ (P z) (Q z) x * f z x) < B z := by
  let R (z : Z) (x : ℝ) := P z + (Q z-P z)/Real.pi*x
  let g (y : ℝ) := f z₀ ((y-P z₀)/((Q z₀-P z₀)/Real.pi))
  have hfc (z : Z) : Continuous (f z) := hf.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous g := (hfc z₀).comp ((continuous_id.sub continuous_const).div_const _)
  let F (y : ℝ) := ∫ t in (0 : ℝ)..y, diskDensity Γ t * g t
  let I (z : Z) := Real.pi / (Q z-P z) * (F (Q z) - F (P z))
  let E (z : Z) (x : ℝ) := |f z x - g (R z x)|
  let J (z : Z) := ∫ x in (0 : ℝ)..Real.pi, E z x
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive (diskDensity_mul_integrable hm hg) 0
  have hI : ContinuousAt I z₀ :=
    (continuousAt_const.div (hq.sub hp).continuousAt (sub_pos.mpr hab).ne').mul
      ((hF.comp hq).sub (hF.comp hp)).continuousAt
  have hR : Continuous (Function.uncurry R) :=
    (hp.comp continuous_fst).add ((((hq.sub hp).comp continuous_fst).div_const _).mul
      continuous_snd)
  have hE : Continuous (Function.uncurry E) := (hf.sub (hg.comp hR)).abs
  have hJ : Continuous J := wx_cont_int hE
  have he (x : ℝ) : g (R z₀ x) = f z₀ x := by
    unfold g R
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (div_pos (sub_pos.mpr hab) Real.pi_pos).ne']
  have hi (z : Z) (hz : P z < Q z) :
      I z = ∫ x in (0 : ℝ)..Real.pi, sectorWeight Γ (P z) (Q z) x * g (R z x) :=
    (wx_sector_fixed hm hg hz).symm
  have hbase : I z₀ + J z₀ < B z₀ := by
    rw [hi z₀ hab]
    simp only [J, E, he, sub_self, abs_zero, intervalIntegral.integral_zero, add_zero]
    exact h
  have hnear := (hI.add hJ.continuousAt).tendsto.eventually_lt (hB.tendsto z₀) hbase
  have horder := (hp.tendsto z₀).eventually_lt (hq.tendsto z₀) hab
  filter_upwards [hnear, horder] with z hz hpq
  change I z + J z < B z at hz
  rw [hi z hpq] at hz
  obtain ⟨_, hw⟩ := wx_open_weight hm hpq
  have hr : Continuous (R z) := continuous_const.add (continuous_const.mul continuous_id)
  exact (wx_variation hw (hfc z) (hg.comp hr)).trans_lt hz

set_option maxHeartbeats 1200000 in
/-- Hold the physical test fixed. The difference from the moving test
is bounded by an unweighted integral on the fixed half-period. -/
private theorem wx_mass_near {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b : ℝ}
    (hab : a < b) {M : ℕ} (v : Fin M → ℝ) (A d : ℝ)
    (h : halfMass (sectorWeight Γ a b) (fun x => halfSeries (wxExt v) M x - d) <
      A * halfCost (wxExt v) M) :
    ∀ᶠ z : (ℝ × ℝ) × (Fin M → ℝ) in 𝓝 ((a,b),v),
      halfMass (sectorWeight Γ z.1.1 z.1.2) (fun x => halfSeries (wxExt z.2) M x - d) <
        A * halfCost (wxExt z.2) M := by
  let Z := (ℝ × ℝ) × (Fin M → ℝ)
  let z₀ : Z := ((a,b),v)
  let P (z : Z) := z.1.1
  let Q (z : Z) := z.1.2
  let f (z : Z) (x : ℝ) := (halfSeries (wxExt z.2) M x - d)^2
  let B (z : Z) := A * halfCost (wxExt z.2) M
  have hp : Continuous P := continuous_fst.comp continuous_fst
  have hq : Continuous Q := continuous_snd.comp continuous_fst
  have hv : Continuous (fun z : Z => wxExt z.2) := wxExt_cont.comp continuous_snd
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f halfSeries
    refine (Continuous.sub (continuous_finsetSum _ ?_) continuous_const).pow 2
    intro i _
    exact ((continuous_apply i).comp (hv.comp continuous_fst)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
  have hB : Continuous B := by
    unfold B halfCost
    exact continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun i _ => continuous_const.mul (((continuous_apply i).comp hv).pow 2)))
  exact wx_move hm (z₀ := z₀) hp hq hB hf hab h

private theorem wx_head_near {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b c A : ℝ}
    (hab : a < b) (hca : c < A) (hr : WXRate (sectorWeight Γ a b) c) (M : ℕ) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), ∀ v : ℕ → ℝ, ∃ d : ℝ,
      halfMass (sectorWeight Γ u.1 u.2) (fun x => halfSeries v M x - d) ≤ A * halfCost v M := by
  let S := Metric.sphere (0 : Fin M → ℝ) 1
  let D : Set ((ℝ × ℝ) × (Fin M → ℝ)) := {z | ∃ d : ℝ,
    halfMass (sectorWeight Γ z.1.1 z.1.2) (fun x => halfSeries (wxExt z.2) M x - d) <
      A * halfCost (wxExt z.2) M}
  have hh : ({(a,b)} : Set (ℝ × ℝ)) ×ˢ S ⊆ interior D := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u = (a,b) at hu
    subst u
    have hv₀ : v ≠ 0 := by
      intro he
      change v ∈ Metric.sphere 0 1 at hv
      rw [Metric.mem_sphere, he, dist_self] at hv
      exact zero_ne_one hv
    obtain ⟨d,hd⟩ := hr (wxExt v) M
    have hlt := hd.trans_lt (mul_lt_mul_of_pos_right hca (wxExt_pos hv₀))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [wx_mass_near hm hab v A d hlt] with z hz
    exact ⟨d,hz⟩
  have hs : IsCompact S := isCompact_sphere _ _
  obtain ⟨U, V, hu, _, hu₀, hv, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior hh
  filter_upwards [hu.mem_nhds (hu₀ (mem_singleton (a,b)))] with u hU
  intro v
  let y : Fin M → ℝ := fun i => v i.val
  have hf : halfSeries (wxExt y) M = halfSeries v M := by
    funext x
    unfold halfSeries
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [wxExt, dif_pos (Finset.mem_range.mp hi)]
  have he : halfCost (wxExt y) M = halfCost v M := by
    unfold halfCost
    apply congrArg (fun r => Real.pi / 2 * r)
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [wxExt, dif_pos (Finset.mem_range.mp hi)]
  rw [← hf, ← he]
  by_cases hy : y = 0
  · have hy' : wxExt y = fun _ => 0 := by
      funext i
      by_cases hi : i < M <;> simp [wxExt, hy, hi]
    exact ⟨0, by simp [hy', halfSeries, halfCost, halfMass]⟩
  let r := ‖y‖⁻¹
  have hr₀ : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hy)
  have hyS : r • y ∈ S := by
    unfold S
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne'
  have hD : (u,r • y) ∈ D := interior_subset (hUV ⟨hU,hv hyS⟩)
  obtain ⟨d, hd⟩ := hD
  change halfMass (sectorWeight Γ u.1 u.2) (fun x => halfSeries (wxExt (r • y)) M x - d) <
    A * halfCost (wxExt (r • y)) M at hd
  have hscl : wxExt (r • y) = fun i => r * wxExt y i := by
    funext i
    by_cases hi : i < M <;> simp [wxExt, hi, Pi.smul_apply, smul_eq_mul]
  have hid : (fun x => r * halfSeries (wxExt y) M x - d) =
      fun x => r * (halfSeries (wxExt y) M x - d/r) := by
    funext x
    rw [mul_sub, mul_div_cancel₀ _ hr₀.ne']
  rw [hscl, halfSeries_scale, halfCost_scale, hid,
    halfMass_scale _ (fun x => halfSeries (wxExt y) M x - d/r) r, mul_left_comm A] at hd
  exact ⟨d/r, le_of_mul_le_mul_left hd.le (sq_pos_of_pos hr₀)⟩

private theorem wx_head_upto {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b c A : ℝ}
    (hab : a < b) (hca : c < A) (hr : WXRate (sectorWeight Γ a b) c) (M : ℕ) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), ∀ N ≤ M, ∀ v : ℕ → ℝ, ∃ d : ℝ,
      halfMass (sectorWeight Γ u.1 u.2) (fun x => halfSeries v N x - d) ≤ A * halfCost v N := by
  induction M with
  | zero =>
    filter_upwards [wx_head_near hm hab hca hr 0] with u hu
    intro N hN
    rw [Nat.eq_zero_of_le_zero hN]
    exact hu
  | succ M ih =>
    filter_upwards [ih, wx_head_near hm hab hca hr (M+1)] with u hu hu'
    intro N hN
    rcases hN.eq_or_lt with he | hl
    · rw [he]
      exact hu'
    · exact hu N (Nat.le_of_lt_succ hl)

private theorem wx_add_mass {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {s : ℝ} (hs : 0 < s) :
    halfMass w (fun x => f x + g x) ≤ (1+s) * halfMass w f +
      (1+1/s) * (∫ x in (0 : ℝ)..Real.pi, g x ^ 2) := by
  have hi := (hw.sq_int hf).const_mul (1+s)
  have hj := (hw.sq_int hg).const_mul (1+1/s)
  refine le_trans (b := (1+s) * halfMass w f + (1+1/s) * halfMass w g) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw.mass_le hg)
      (add_pos one_pos (one_div_pos.mpr hs)).le))
  unfold halfMass
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    (hw.sq_int (hf.add hg)) (hi.add hj) ?_
  intro x hx
  have hsq : (f x + g x)^2 ≤ (1+s) * (f x)^2 + (1+1/s) * (g x)^2 := by
    have he : s * (1 + 1 / s) = s + 1 := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hs.ne']
    apply le_of_mul_le_mul_left _ hs
    rw [mul_add s, ← mul_assoc s (1 + 1 / s), he]
    linarith only [sq_nonneg (s * f x - g x)]
  have h' := mul_le_mul_of_nonneg_left hsq (hw.bounds x hx).1
  rw [mul_add, mul_left_comm (w x) (1+s), mul_left_comm (w x) (1+1/s)] at h'
  exact h'

private theorem wx_tail_rate {w : ℝ → ℝ} {t : ℝ} (hw : HalfWeight w t)
    (v : ℕ → ℝ) {M N : ℕ} (hm : M ≤ N) {d A s : ℝ}
    (hs : 0 < s) (ha : 0 < A)
    (h : halfMass w (fun x => halfSeries v M x - d) ≤ A * halfCost v M)
    (hcut : 1 ≤ A*s*((M+1 : ℕ) : ℝ)) :
    halfMass w (fun x => halfSeries v N x - d) ≤ (1+s)*A * halfCost v N := by
  let u := afterModes v M
  have hn : 0 ≤ halfNormSq u N :=
    mul_nonneg Real.pi_div_two_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : halfNormSq u N ≤ A*s * halfCost u N := by
    refine (le_mul_of_one_le_left hn hcut).trans ?_
    rw [mul_assoc (A*s)]
    exact mul_le_mul_of_nonneg_left (halfNormSq_after v M N) (mul_pos ha hs).le
  have hf : 0 < 1+s := add_pos one_pos hs
  have hg : 0 < 1+1/s := add_pos one_pos (one_div_pos.mpr hs)
  have hh : (fun x => halfSeries v N x - d) =
      fun x => (halfSeries v M x - d) + halfSeries u N x := by
    funext x
    rw [halfSeries_blocks v hm, add_sub_right_comm]
  rw [hh, halfCost_blocks v hm, mul_add ((1+s)*A)]
  refine (wx_add_mass hw ((continuous_halfSeries v M).sub continuous_const)
    (continuous_halfSeries u N) hs).trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hf.le
  · rw [halfSeries_sq]
    refine (mul_le_mul_of_nonneg_left he hg.le).trans_eq ?_
    have hi : (1+1/s)*s = 1+s := by rw [add_mul, one_mul, div_mul_cancel₀ _ hs.ne', add_comm]
    change (1+1/s) * (A*s * halfCost u N) = (1+s)*A * halfCost u N
    calc
      _ = ((1+1/s)*s) * A * halfCost u N := by ring
      _ = _ := by rw [hi]

/-- A strict increase in the rate accommodates all nearby moving sectors,
including at zero weighted mass. -/
theorem wxRate_open {Γ : Set ℝ} (hm : MeasurableSet Γ) {a b c c' : ℝ}
    (hab : a < b) (hc : 0 ≤ c) (hcc : c < c') (hr : WXRate (sectorWeight Γ a b) c) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), WXRate (sectorWeight Γ u.1 u.2) c' := by
  obtain ⟨A,hca,hAc⟩ := exists_between hcc
  have ha := hc.trans_lt hca
  let s := (c'-A)/A
  have hs : 0 < s := div_pos (sub_pos.mpr hAc) ha
  have hc' : (1+s)*A = c' := by
    unfold s
    rw [add_mul, one_mul, div_mul_cancel₀ _ ha.ne', add_comm A, sub_add_cancel]
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / (A*s))
  have hcut : 1 ≤ A*s*((M+1 : ℕ) : ℝ) := by
    rw [mul_comm (A*s)]
    exact ((div_lt_iff₀ (mul_pos ha hs)).mp
      (hM.trans (Nat.cast_lt.mpr (Nat.lt_succ_self M)))).le
  have ho : ∀ᶠ u : ℝ × ℝ in 𝓝 (a,b), u.1 < u.2 :=
    (continuous_fst.tendsto (a,b)).eventually_lt (continuous_snd.tendsto (a,b)) hab
  filter_upwards [ho, wx_head_upto hm hab hca hr M] with u hu h
  obtain ⟨_, hw⟩ := wx_open_weight hm hu
  intro v N
  rcases le_total N M with hn | hn
  · obtain ⟨d, hd⟩ := h N hn v
    exact ⟨d, hd.trans (mul_le_mul_of_nonneg_right hAc.le (halfCost_nonneg v N))⟩
  · obtain ⟨d, hd⟩ := h M le_rfl v
    refine ⟨d, ?_⟩
    rw [← hc']
    exact wx_tail_rate hw v hn hs ha hd hcut

#print axioms wxRate_open

end SteklovOdd
