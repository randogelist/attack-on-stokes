import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DirichletToGrand.Spine.Leading
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.LogDeriv

/-! Remove zeros at the innermost radius. The contribution from the
remaining holomorphic logarithmic derivative tends to zero after scaling.
No zero location or asymptotic expansion is postulated here. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Secondgen.Admission.OddURH.DirichletToGrand.Disk

open Filter Metric LanglandsAssembly.GrandRHTaylorObstruction
open scoped Topology

private theorem finite_zeros {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 r)) (h0 : F 0 ≠ 0) :
    {z ∈ closedBall (0 : ℂ) r | F z = 0}.Finite := by
  have hc := (convex_closedBall (0 : ℂ) r).isPreconnected
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hc with he | he
  · exact (h0 (he (mem_closedBall_self hr.le))).elim
  · have hs : {z | F z ≠ 0} ∈ codiscreteWithin (closedBall (0 : ℂ) r) := he
    have hu := (isCompact_closedBall (0 : ℂ) r).finite_sdiff_of_mem_codiscreteWithin hs
    exact hu.subset fun z hz => ⟨hz.1, fun h => h hz.2⟩

private theorem deflate {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 r)) (h0 : F 0 ≠ 0)
    {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) r) (hz : F a = 0) :
    ∃ (q : ℕ) (G : ℂ → ℂ), 0 < q ∧ AnalyticOnNhd ℂ G (closedBall 0 r) ∧
      G a ≠ 0 ∧ G 0 ≠ 0 ∧ ∀ z, F z = (z-a)^q * G z := by
  classical
  have hnot : ¬ ∀ᶠ z in 𝓝 a, F z = 0 := by
    intro he
    exact h0 (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall (0 : ℂ) r).isPreconnected ha he (mem_closedBall_self hr.le))
  obtain ⟨q, g, hg, hga, eq⟩ := (hf a ha).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  simp only [smul_eq_mul] at eq
  have hq : 0 < q := by
    by_contra! h
    have hq0 : q = 0 := by omega
    have h' := eq.self_of_nhds
    rw [hz, hq0, pow_zero, one_mul] at h'
    exact hga h'.symm
  let G := fun z : ℂ => if z = a then g a else F z / (z-a)^q
  have he (z : ℂ) : F z = (z-a)^q * G z := by
    by_cases h : z = a
    · subst z
      simp [hz, zero_pow hq.ne']
    · dsimp [G]
      rw [if_neg h, mul_div_cancel₀ _ (pow_ne_zero q (sub_ne_zero.mpr h))]
  have han : AnalyticOnNhd ℂ G (closedBall 0 r) := by
    intro z hzr
    by_cases hza : z = a
    · subst z
      apply hg.congr
      filter_upwards [eq] with w hw
      by_cases hw' : w = a
      · simp [G, hw']
      · simp only [G, if_neg hw', hw]
        symm
        apply (div_eq_iff (pow_ne_zero q (sub_ne_zero.mpr hw'))).mpr
        exact mul_comm _ _
    · have hqz := pow_ne_zero q (sub_ne_zero.mpr hza)
      have hd : AnalyticAt ℂ (fun w : ℂ => (w-a)^q) z :=
        (analyticAt_id.sub analyticAt_const).pow q
      apply ((hf z hzr).div hd hqz).congr
      filter_upwards [show ∀ᶠ w in 𝓝 z, w ≠ a from isOpen_ne.mem_nhds hza] with w hw
      simp only [G, if_neg hw, Pi.div_apply]
  have hg0 : G 0 ≠ 0 := by
    intro h
    apply h0
    rw [he 0, h, mul_zero]
  exact ⟨q, G, hq, han, by simpa [G] using hga, hg0, he⟩

/-- Differentiate once more before applying Cauchy. This gains the
factor 1/(n-1) without enlarging the closed disk. -/
private theorem remainder {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 r))
    (hne : ∀ z ∈ closedBall (0 : ℂ) r, F z ≠ 0) :
    Tendsto (fun n : ℕ => (logarithmicTaylor F (n-1)).re / (r⁻¹)^n) atTop (𝓝 0) := by
  let f := fun z : ℂ => deriv F z / F z
  have ha : AnalyticOnNhd ℂ f (closedBall 0 r) := hf.deriv.div hf hne
  have hd : DiffContOnCl ℂ (deriv f) (ball 0 r) :=
    ha.deriv.differentiableOn.diffContOnCl_ball (by exact Set.Subset.rfl)
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hd.continuousOn_ball.mono sphere_subset_closedBall)
  have bound (k : ℕ) : |(logarithmicTaylor F (k+1)).re / (r⁻¹)^(k+2)| ≤
      (M * r ^ 2) / ((k : ℝ) + 1) := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hd hM
    rw [abs_div, abs_of_pos (pow_pos (inv_pos.mpr hr) _)]
    refine (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _)
      (show 0 ≤ (r⁻¹) ^ (k+2) by positivity)).trans ?_
    unfold logarithmicTaylor
    rw [iteratedDeriv_succ', norm_div, Complex.norm_natCast, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    change ‖iteratedDeriv k (deriv f) 0‖ / _ / _ ≤ _
    refine (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right h (show 0 ≤ ((k : ℝ) + 1) * (k.factorial : ℝ) by positivity))
      (show 0 ≤ (r⁻¹) ^ (k+2) by positivity)).trans ?_
    apply le_of_eq
    rw [inv_pow, pow_add]
    have hn : (0 : ℝ) < k.factorial := by positivity
    field_simp <;> ring
  have hlim : Tendsto (fun n : ℕ => 2 * (M*r^2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k, show k+2-1 = k+1 by omega, Real.norm_eq_abs]
  have h0 := (abs_nonneg _).trans (bound k)
  have hp : 0 ≤ M * r^2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp h0
    simpa using hh
  apply (bound k).trans
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) k)]

private theorem factor_coeff {F G : ℂ → ℂ} {a : ℂ} {r : ℝ} {q : ℕ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ F (closedBall 0 r)) (hf0 : F 0 ≠ 0)
    (hg : AnalyticOnNhd ℂ G (closedBall 0 r)) (hg0 : G 0 ≠ 0)
    (ha : ‖a‖ = r) (eq : ∀ z, F z = (z-a)^q * G z) (k : ℕ) :
    logarithmicTaylor F k = logarithmicTaylor G k - (q : ℂ) * (a⁻¹)^(k+1) := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; exact hr)
  have f0 := hf 0 (mem_closedBall_self hr.le)
  have g0 := hg 0 (mem_closedBall_self hr.le)
  have pF : HasFPowerSeriesAt (logDeriv F)
      (FormalMultilinearSeries.ofScalars ℂ (logarithmicTaylor F)) 0 :=
    (f0.deriv.div f0 hf0).hasFPowerSeriesAt
  have pG : HasFPowerSeriesAt (logDeriv G)
      (FormalMultilinearSeries.ofScalars ℂ (logarithmicTaylor G)) 0 :=
    (g0.deriv.div g0 hg0).hasFPowerSeriesAt
  let c : ℕ → ℂ := fun n => logarithmicTaylor G n - (q : ℂ) * (a⁻¹)^(n+1)
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), G w ≠ 0 :=
    g0.continuousAt.eventually (isOpen_ne.mem_nhds hg0)
  have p : HasFPowerSeriesAt (logDeriv F) (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff']
    filter_upwards [hasFPowerSeriesAt_iff'.mp pG, he, ball_mem_nhds (0 : ℂ) hr]
      with w hw hw0 hwr
    have hw' : ‖w‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hwr
    have hd : w - a ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h, ha] at hw'; exact lt_irrefl _ hw')
    have hwa : ‖w/a‖ < 1 := by rw [norm_div, ha]; exact (div_lt_one₀ hr).mpr hw'
    have hgeo := (hasSum_geometric_of_norm_lt_one hwa).mul_left ((q : ℂ) * a⁻¹)
    have deq : logDeriv F w = logDeriv G w - (q : ℂ)*a⁻¹ * (1 - w/a)⁻¹ := by
      have hlin : DifferentiableAt ℂ (fun z : ℂ => z - a) w := by fun_prop
      have hpow : DifferentiableAt ℂ (fun z : ℂ => (z-a)^q) w := by fun_prop
      rw [show F = (fun z : ℂ => (z-a)^q * G z) from funext eq,
        logDeriv_mul (f := fun z : ℂ => (z-a)^q) (g := G) w
          (pow_ne_zero _ hd) hw0 hpow (hg w (ball_subset_closedBall hwr)).differentiableAt,
        logDeriv_fun_pow hlin q]
      have hld : logDeriv (fun z : ℂ => z - a) w = 1 / (w-a) := by
        rw [logDeriv_apply, deriv_sub_const, deriv_id'']
      rw [hld]
      have hne : 1 - w/a ≠ 0 := sub_ne_zero.mpr fun h => by
        rw [← h, norm_one] at hwa
        exact lt_irrefl _ hwa
      have hid : 1 - w / a = -(w-a) / a := by field_simp; ring
      rw [hid]
      field_simp
      ring
    simp only [sub_zero, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at hw ⊢
    rw [deq]
    have hs := hw.sub hgeo
    have hfun : (fun n : ℕ =>
        w^n * logarithmicTaylor G n - (q : ℂ)*a⁻¹ * (w/a)^n) =
        (fun n : ℕ => w^n * c n) := by
      funext n
      dsimp [c]
      rw [div_eq_mul_inv, mul_pow, pow_succ]
      ring
    rw [← hfun]
    exact hs
  have hk := congrArg (fun t : FormalMultilinearSeries ℂ ℂ ℂ => t.coeff k)
    (pF.eq_formalMultilinearSeries p)
  simpa only [FormalMultilinearSeries.coeff_ofScalars, c] using hk

private def Decomposition (F : ℂ → ℂ) (r : ℝ) (m : ℕ) : Prop :=
  ∃ u : Fin m → ℂ, (∀ i, ‖u i‖ = 1) ∧
    Tendsto (fun n : ℕ => (logarithmicTaylor F (n-1)).re / (r⁻¹)^n +
      ∑ i, (u i ^ n).re) atTop (𝓝 0)

private theorem add_factor {F G : ℂ → ℂ} {a : ℂ} {r : ℝ} {q m : ℕ} (hr : 0 < r)
    (ha : ‖a‖ = r)
    (eq : ∀ k, logarithmicTaylor F k = logarithmicTaylor G k - (q : ℂ) * (a⁻¹)^(k+1))
    (recG : Decomposition G r m) : Decomposition F r (m+q) := by
  obtain ⟨u, hu, ht⟩ := recG
  let v : Fin q → ℂ := fun _ => a⁻¹ * (r : ℂ)
  have hv : ∀ i, ‖v i‖ = 1 := by
    intro i
    dsimp [v]
    rw [norm_mul, norm_inv, ha, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_cancel₀ hr.ne']
  refine ⟨Fin.append u v, ?_, ht.congr' ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hu j
    · simpa only [Fin.append_right] using hv j
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hs : (∑ i : Fin q, (v i ^ n).re) =
        (q : ℝ) * ((a⁻¹)^n).re * r^n := by
      have hp : ∀ i, (v i ^ n).re = ((a⁻¹)^n).re * r^n := by
        intro i
        dsimp [v]
        rw [mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc]
    rw [hs, eq, Nat.sub_add_cancel hn, Complex.sub_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, inv_pow]
    simp only [div_inv_eq_mul]
    ring

private theorem decompose {r : ℝ} (hr : 0 < r) (S : Finset ℂ) :
    ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall 0 r) → F 0 ≠ 0 →
      (∀ a, a ∈ S ↔ a ∈ closedBall (0 : ℂ) r ∧ F a = 0) →
      (∀ a ∈ S, ‖a‖ = r) →
      ∃ m : ℕ, (S.Nonempty → 0 < m) ∧ Decomposition F r m := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro F hf h0 hS _
    have hne : ∀ z ∈ closedBall (0 : ℂ) r, F z ≠ 0 := by
      intro z hz h
      exact Finset.notMem_empty z ((hS z).mpr ⟨hz, h⟩)
    refine ⟨0, by simp, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    simpa using remainder hr hf hne
  | @insert a S ha ih =>
    intro F hf h0 hS hrad
    obtain ⟨har, haz⟩ := (hS a).mp (Finset.mem_insert_self _ _)
    obtain ⟨q, G, hq, hg, hga, hg0, he⟩ := deflate hr hf h0 har haz
    have hgS : ∀ z, z ∈ S ↔ z ∈ closedBall (0 : ℂ) r ∧ G z = 0 := by
      intro z
      by_cases h : z = a
      · subst z
        simp [ha, hga]
      · have hn := pow_ne_zero q (sub_ne_zero.mpr h)
        simpa [he z, h, hn] using hS z
    obtain ⟨m, _, hm⟩ := ih G hg hg0 hgS
      (fun z hz => hrad z (Finset.mem_insert_of_mem hz))
    have hnorm := hrad a (Finset.mem_insert_self _ _)
    exact ⟨m+q, fun _ => by omega, add_factor hr hnorm
      (factor_coeff hr hf h0 hg hg0 hnorm he) hm⟩

/-- Proved for every holomorphic disk function nonzero at the origin. -/
theorem pole_expansion {F : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F (ball 0 1)) (h0 : F 0 ≠ 0) : PoleExpansion F := by
  classical
  rintro ⟨w, hw, hwz⟩
  have hw0 : w ≠ 0 := by intro h; exact h0 (h ▸ hwz)
  have hw1 : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  have hsub := hf.mono (closedBall_subset_ball hw1)
  let T := (finite_zeros (norm_pos_iff.mpr hw0) hsub h0).toFinset
  have ht : ∀ a, a ∈ T ↔ a ∈ closedBall (0 : ℂ) ‖w‖ ∧ F a = 0 := by
    intro a
    exact Set.Finite.mem_toFinset _
  have hmem : w ∈ T := (ht w).mpr ⟨by simp [mem_closedBall], hwz⟩
  obtain ⟨z, hz, hmin⟩ := T.exists_min_image (fun x => ‖x‖) ⟨w, hmem⟩
  have hz0 : z ≠ 0 := by
    intro h
    exact h0 (h ▸ ((ht z).mp hz).2)
  have hr := norm_pos_iff.mpr hz0
  have hl : ‖z‖ ≤ ‖w‖ := hmin w hmem
  let S := T.filter (fun a => ‖a‖ ≤ ‖z‖)
  have hS : ∀ a, a ∈ S ↔ a ∈ closedBall (0 : ℂ) ‖z‖ ∧ F a = 0 := by
    intro a
    simp only [S, Finset.mem_filter, ht, mem_closedBall, dist_zero_right]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hl, h.2⟩, h.1⟩⟩
  have hrad : ∀ a ∈ S, ‖a‖ = ‖z‖ := by
    intro a ha
    obtain ⟨ha', hle⟩ := Finset.mem_filter.mp ha
    exact le_antisymm hle (hmin a ha')
  have hzS : S.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hz, le_rfl⟩⟩
  have hr1 := hl.trans_lt hw1
  obtain ⟨m, hm, hdec⟩ := decompose hr S F (hf.mono (closedBall_subset_ball hr1)) h0 hS hrad
  cases m with
  | zero => exact (lt_irrefl _ (hm hzS)).elim
  | succ m =>
    obtain ⟨u, hu, hlim⟩ := hdec
    exact ⟨m, u, ‖z‖⁻¹, hu, (one_lt_inv₀ hr).mpr hr1, hlim⟩

end Secondgen.Admission.OddURH.DirichletToGrand.Disk

end
