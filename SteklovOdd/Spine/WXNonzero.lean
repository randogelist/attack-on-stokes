import Spine.WXDeficit
import Spine.WXRay
import Spine.TrialExistence
import Spine.FourierCancel

/-! No cell of a normalized sharp sequence loses all its angular energy.
The full-circle estimate only needs a factor-two form of Parseval. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem wx_difference_zero {n m : ℕ} (hne : n ≠ m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos (((n : ℝ) - m) * x)) = 0 ∧
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (((n : ℝ) - m) * x)) = 0 := by
  have hpos (i j : ℕ) (h : j < i) :
      (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos (((i : ℝ) - j) * x)) = 0 ∧
      (∫ x in (0 : ℝ)..2 * Real.pi, Real.sin (((i : ℝ) - j) * x)) = 0 := by
    let w : ℝ → ℝ := fun _ => 1
    have hw (a b : ℝ) : IntervalIntegrable w volume a b := intervalIntegrable_const
    have hp : Function.Periodic w (2 * Real.pi / ((i - j + 1 : ℕ) : ℝ)) := fun _ => rfl
    simpa only [w, one_mul, Nat.cast_sub h.le] using
      weighted_trig_zero (Nat.succ_pos (i - j)) hw hp (Nat.sub_pos_of_lt h) (Nat.lt_succ_self _)
  rcases lt_or_gt_of_ne hne with h | h
  · have he : (n : ℝ) - m = -((m : ℝ) - n) := (neg_sub _ _).symm
    obtain ⟨hc, hs⟩ := hpos m n h
    constructor
    · simp only [he, neg_mul, Real.cos_neg, hc]
    · simp only [he, neg_mul, Real.sin_neg, intervalIntegral.integral_neg, hs, neg_zero]
  · exact hpos n m h

private noncomputable def wxPair (p : TrigPoly) (n m : ℕ) (x : ℝ) : ℝ :=
  radialCoeff p x n * radialCoeff p x m + tangentialCoeff p x n * tangentialCoeff p x m

private theorem wxPair_offdiag (p : TrigPoly) {n m : ℕ} (hne : n ≠ m) :
    (∫ x in (0 : ℝ)..2 * Real.pi, wxPair p n m x) = 0 := by
  obtain ⟨hc, hs⟩ := wx_difference_zero hne
  let A := p.1 n * p.1 m + sineCoeff p n * sineCoeff p m
  let B := sineCoeff p n * p.1 m - p.1 n * sineCoeff p m
  have he (x : ℝ) : wxPair p n m x =
      A * Real.cos (((n : ℝ) - m)*x) + B * Real.sin (((n : ℝ) - m)*x) := by
    rw [sub_mul, Real.cos_sub, Real.sin_sub]
    unfold wxPair A B radialCoeff tangentialCoeff
    ring
  have hC : Continuous (fun x : ℝ => A * Real.cos (((n : ℝ) - m) * x)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hS : Continuous (fun x : ℝ => B * Real.sin (((n : ℝ) - m) * x)) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  simp only [he]
  rw [intervalIntegral.integral_add (hC.intervalIntegrable _ _) (hS.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc, hs,
    mul_zero, mul_zero, add_zero]

private theorem wxPair_sum (p : TrigPoly) (S : Finset ℕ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, ∑ n ∈ S, ∑ m ∈ S, wxPair p n m x) =
      2 * Real.pi * ∑ n ∈ S, wxMode p n := by
  have hc (n m : ℕ) : Continuous (wxPair p n m) :=
    ((continuous_radialCoeff_angle p n).mul (continuous_radialCoeff_angle p m)).add
      ((continuous_tangentialCoeff_angle p n).mul (continuous_tangentialCoeff_angle p m))
  have hrow (n : ℕ) : Continuous (fun x => ∑ m ∈ S, wxPair p n m x) :=
    continuous_finsetSum S (fun m _ => hc n m)
  rw [intervalIntegral.integral_finsetSum (s := S)
    (f := fun n x => ∑ m ∈ S, wxPair p n m x) (fun n _ => (hrow n).intervalIntegrable _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [intervalIntegral.integral_finsetSum (s := S)
    (f := wxPair p n) (fun m _ => (hc n m).intervalIntegrable _ _),
    Finset.sum_eq_single_of_mem n hn]
  · have hd (x : ℝ) : wxPair p n n x = wxMode p n := by
      simpa only [wxPair, pow_two] using wx_rotate_sq p x n
    simp only [hd, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · exact fun m _ hmn => wxPair_offdiag p hmn.symm

private theorem wx_trace_bound (p : TrigPoly) :
    (∫ x in (0 : ℝ)..2 * Real.pi, (trigEval p x - p.1 0)^2) ≤
      2 * Real.pi * ∑ n ∈ (angularSupport p).erase 0, wxMode p n := by
  let S := (angularSupport p).erase 0
  have hr (x : ℝ) : trigEval p x - p.1 0 = ∑ n ∈ S, radialCoeff p x n := by
    have hh := polarTrace_one p x
    simp only [polarTrace, one_pow, one_mul] at hh
    rw [← hh]
    by_cases h : 0 ∈ angularSupport p
    · have h₀ : radialCoeff p x 0 = p.1 0 := by simp [radialCoeff]
      rw [← Finset.sum_erase_add _ (radialCoeff p x) h, h₀, add_sub_cancel_right]
    · simp only [S, Finset.erase_eq_of_notMem h, (wx_coeff_zero p 0 h).1, sub_zero]
  have hc (n m : ℕ) : Continuous (wxPair p n m) :=
    ((continuous_radialCoeff_angle p n).mul (continuous_radialCoeff_angle p m)).add
      ((continuous_tangentialCoeff_angle p n).mul (continuous_tangentialCoeff_angle p m))
  have hi : Continuous (fun x => ∑ n ∈ S, ∑ m ∈ S, wxPair p n m x) :=
    continuous_finsetSum S (fun n _ => continuous_finsetSum S (fun m _ => hc n m))
  have hg : Continuous (fun x => (trigEval p x - p.1 0)^2) :=
    ((analyticOnNhd_trigEval p).continuous.sub continuous_const).pow 2
  refine le_trans ?_ (wxPair_sum p S).le
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hg.intervalIntegrable _ _) (hi.intervalIntegrable _ _) ?_
  intro x _
  rw [hr]
  have h := le_add_of_nonneg_right (a := (∑ n ∈ S, radialCoeff p x n)^2)
    (sq_nonneg (∑ n ∈ S, tangentialCoeff p x n))
  have hs (a : ℕ → ℝ) : (∑ n ∈ S, a n)^2 = ∑ n ∈ S, ∑ m ∈ S, a n * a m := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [Finset.mul_sum]
  refine h.trans (le_of_eq ?_)
  rw [hs, hs]
  simp only [wxPair, Finset.sum_add_distrib]

namespace WXCut

variable {k : ℕ} {Γ : Set ℝ} {α q : ℝ} (C : WXCut k Γ α q)

private theorem full_mean (hm : MeasurableSet Γ) (j : ℕ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * trigEval (C.p j) x) = 0 := by
  rw [← sum_cut_integrals C.period (trialColumn_integrable (diskDensity_integrable hm) (C.p j))
    (trialColumn_periodic (diskDensity_periodic Γ) (C.p j)) (C.z j)]
  exact Finset.sum_eq_zero fun i _ => C.zero j i

private theorem normalized_modes (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (j : ℕ) :
    1 ≤ 2 * Real.pi * ∑ n ∈ (angularSupport (C.p j)).erase 0, wxMode (C.p j) n := by
  let p := C.p j
  let c := p.1 0
  have hc := (analyticOnNhd_trigEval p).continuous
  have hg : Continuous (fun x => (trigEval p x - c)^2) := (hc.sub continuous_const).pow 2
  have hi := diskDensity_mul_integrable hm (hc.pow 2) 0 (2*Real.pi)
  have hj := (trialColumn_integrable (diskDensity_integrable hm) p 0 (2*Real.pi)).const_mul (2*c)
  have h : (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * (trigEval p x)^2) ≤
      ∫ x in (0 : ℝ)..2 * Real.pi,
        (trigEval p x - c)^2 + 2*c * (diskDensity Γ x * trigEval p x) := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hi
      ((hg.intervalIntegrable _ _).add hj) ?_
    intro x _
    obtain ⟨h₀, h₁⟩ := diskDensity_range Γ x
    linarith only [mul_nonneg h₀ (sq_nonneg c),
      mul_le_of_le_one_left (sq_nonneg (trigEval p x - c)) h₁]
  have hmass : bdryL2 Γ p = 1 := C.mass j
  have hz : (∫ x in (0 : ℝ)..2 * Real.pi, diskDensity Γ x * trigEval p x) = 0 :=
    C.full_mean hm j
  rw [diskDensity_bdryL2 hΓ hm p, hmass, intervalIntegral.integral_add
    (hg.intervalIntegrable _ _) hj, intervalIntegral.integral_const_mul, hz, mul_zero, add_zero] at h
  exact h.trans (wx_trace_bound p)

private theorem cut_off_modes (p : TrigPoly) (N : ℕ) :
    (N : ℝ) * (∑ n ∈ (angularSupport p).erase 0, wxMode p n) ≤
      (N : ℝ) * (∑ n ∈ (Finset.range N).erase 0, wxMode p n) +
      dirichletEnergy p / Real.pi := by
  let S := (angularSupport p).erase 0
  let B := (Finset.range N).erase 0
  have hh : S.filter (fun n => n < N) ⊆ B := by
    intro n hn
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs).1, Finset.mem_range.mpr hlt⟩
  have he : S ⊆ angularSupport p := Finset.erase_subset _ _
  rw [wx_energy, mul_div_cancel_left₀ _ Real.pi_pos.ne']
  calc
    _ ≤ (N : ℝ) * (∑ n ∈ S.filter (fun n => n < N), wxMode p n) +
        ∑ n ∈ S, (n : ℝ) * wxMode p n := by
      rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro n _
      by_cases h : n < N
      · rw [if_pos h]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg _ _))
      · rw [if_neg h, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt h)) (wxMode_nonneg _ _)
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hh
        (fun n _ _ => wxMode_nonneg p n)) (Nat.cast_nonneg _))
      (Finset.sum_le_sum_of_subset_of_nonneg he
        (fun n _ _ => mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg p n)))

private theorem mode_contradiction (hm : MeasurableSet Γ)
    (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (h : ∀ n : ℕ, 0 < n → Tendsto (fun j => wxMode (C.p j) n) atTop (𝓝 0)) :
    False := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi * ((Real.pi / q) / Real.pi))
  have hs (S : Finset ℕ) (hS : 0 ∉ S) :
      Tendsto (fun j => ∑ n ∈ S, wxMode (C.p j) n) atTop (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | @insert n S hn ih =>
      have hn' : 0 < n := Nat.pos_of_ne_zero fun he => hS (by rw [he]; exact Finset.mem_insert_self _ _)
      have hS' : 0 ∉ S := fun hmem => hS (Finset.mem_insert_of_mem hmem)
      simp only [Finset.sum_insert hn]
      simpa only [add_zero] using (h n hn').add (ih hS')
  have ht := (((hs ((Finset.range N).erase 0) (Finset.notMem_erase _ _)).const_mul (N : ℝ)).add
    (C.tendsto_energy.div_const Real.pi)).const_mul (2 * Real.pi)
  have hl : (N : ℝ) ≤ 2 * Real.pi * ((N : ℝ) * 0 + (Real.pi / q) / Real.pi) := by
    refine ge_of_tendsto ht (Eventually.of_forall fun j => ?_)
    have hm' := mul_le_mul_of_nonneg_left (C.normalized_modes hm hΓ j)
      (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [mul_one, mul_left_comm] at hm'
    exact hm'.trans (mul_le_mul_of_nonneg_left (cut_off_modes (C.p j) N) Real.two_pi_pos.le)
  rw [mul_zero, zero_add] at hl
  exact hN.not_ge hl

private theorem small_ray (hq : 0 < q) (i : Fin (k+1)) (j : ℕ) :
    ∃ x : ℝ, angularEnergy (C.p j) x ≤ C.cellEnergy j i / C.cellWidth (C.z j) i.val := by
  have hab := C.cutPoint_lt hq (C.z j) i.val
  have hc := continuous_angularEnergy (C.p j)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc.continuousOn
  refine ⟨x, (le_div_iff₀ (sub_pos.mpr hab)).mpr ?_⟩
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (f := fun _ => angularEnergy (C.p j) x) intervalIntegrable_const
    (hc.intervalIntegrable _ _) (fun y hy => hx hy)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hi
  exact hi

theorem cellEnergy_not_tendsto_zero (hm : MeasurableSet Γ)
    (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hq : 0 < q) (i : Fin (k+1)) :
    ¬ Tendsto (fun j => C.cellEnergy j i) atTop (𝓝 0) := by
  intro h
  choose x hx using C.small_ray hq i
  have hw : 0 < C.cellWidth C.z₀ i.val := sub_pos.mpr (C.cutPoint_lt hq C.z₀ i.val)
  have ht := h.div (C.tendsto_cellWidth i.val) hw.ne'
  rw [zero_div] at ht
  have hu : Tendsto (fun j => angularEnergy (C.p j) (x j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => angularEnergy_nonneg (C.p j) (x j)) hx
  exact C.mode_contradiction hm hΓ (fun _ hn =>
    wxMode_tendsto_zero_of_ray (div_pos Real.pi_pos hq) C.tendsto_energy hu hn)

end WXCut

#print axioms WXCut.cellEnergy_not_tendsto_zero

end SteklovOdd
