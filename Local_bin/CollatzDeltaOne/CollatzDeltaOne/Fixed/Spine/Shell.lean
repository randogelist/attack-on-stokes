import CollatzDeltaOne.Spine.Assemble

/-! A quantitative error for the natural density of the fixed basin.
The constant is exposed, since an existential mixing estimate does not
by itself certify a numerical cutoff. -/
namespace CollatzDeltaOne.Fixed
open Filter Topology Inverse
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Only the success set is tested. -/
def ShellBound (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ m : ℕ, 4 ≤ m → ∀ b c : ℕ,
    2^m ≤ b → b ≤ c → c ≤ 2^(m+1) →
    |signed c - signed b| ≤ C / ((m : ℝ) + 1)^3

private theorem hit_orbit (k n : ℕ) : hit (CollatzAP.orbit k n) ↔ hit n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [CollatzAP.orbit_succ, hit_step, ih]

theorem reciprocal_interval {a b : ℕ} (hab : a ≤ b) :
    reciprocal b - reciprocal a = ∑ n ∈ hits b \ hits a, (n : ℝ)⁻¹ := by
  have hs : hits a ⊆ hits b := by
    intro n hn
    obtain ⟨hl, hh⟩ := (mem_hits a n).mp hn
    exact (mem_hits b n).mpr ⟨hl.trans hab, hh⟩
  symm
  rw [eq_sub_iff_add_eq]
  exact Finset.sum_sdiff hs

theorem shell_bound_of_mix (h : ShellMix) : ∃ C : ℝ, ShellBound C := by
  classical
  obtain ⟨C, hC, hmix⟩ := h
  refine ⟨C, hC, ?_⟩
  intro m hm b c hb hbc hc
  have hs : hits b ⊆ hits c := by
    intro n hn
    obtain ⟨hl, hh⟩ := (mem_hits b n).mp hn
    exact (mem_hits c n).mpr ⟨hl.trans hbc, hh⟩
  have hd : hits c \ hits b = sample m b c hit := by
    ext n
    simp only [Finset.mem_sdiff, mem_hits, sample, Finset.mem_filter, Finset.mem_Ioc, hit_orbit]
    constructor
    · rintro ⟨⟨hl, hh⟩, hn⟩
      exact ⟨⟨lt_of_not_ge (fun he => hn ⟨he, hh⟩), hl⟩, hh⟩
    · rintro ⟨⟨hl, hu⟩, hh⟩
      exact ⟨⟨hu, hh⟩, fun h' => (not_le_of_gt hl) h'.1⟩
  have he : (∑ n ∈ hits c \ hits b, d n) = signed c - signed b := by
    rw [eq_sub_iff_add_eq]
    exact Finset.sum_sdiff hs
  rw [← he, hd]
  exact hmix m hm b c hb hbc hc hit

noncomputable def tailError (C : ℝ) (m : ℕ) : ℝ := C / (2 * (m : ℝ)^2)

theorem error_step {C : ℝ} (hc : 0 ≤ C) {m : ℕ} (hm : 4 ≤ m) :
    C / ((m : ℝ) + 1)^3 ≤ tailError C m - tailError C (m+1) := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  unfold tailError
  rw [Nat.cast_succ]
  field_simp
  <;> nlinarith only [hc, mul_nonneg hc hp.le]

private theorem dyadic_step {C : ℝ} (h : ShellBound C) (b : ℕ)
    (m : ℕ) (hm : 4 ≤ m) :
    |signed (max b (2^(m+1))) - signed (max b (2^m))| ≤
      tailError C m - tailError C (m+1) := by
  have hstep := error_step h.1 hm
  have hp : (2 : ℕ)^m ≤ 2^(m+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
  rcases le_total b (2^(m+1)) with hb | hb
  · rw [max_eq_right hb]
    exact (h.2 m hm _ _ (le_max_right _ _) (max_le hb hp) le_rfl).trans hstep
  · rw [max_eq_left hb, max_eq_left (hp.trans hb), sub_self, abs_zero]
    exact (div_nonneg h.1 (by positivity : 0 ≤ ((m : ℝ)+1)^3)).trans hstep

private theorem compare_dyadic {C : ℝ} (h : ShellBound C)
    {m b : ℕ} (hm : 4 ≤ m) (hb : 2^m ≤ b) (r : ℕ) :
    |signed (max b (2^(m+r))) - signed b| ≤ tailError C m := by
  let u := fun k : ℕ => max b (2^(m+k))
  have hi (k : ℕ) : |signed (u k) - signed b| ≤ tailError C m - tailError C (m+k) := by
    induction k with
    | zero => simp [u, max_eq_left hb]
    | succ k ih =>
      have hd : |signed (u (k+1)) - signed (u k)| ≤
          tailError C (m+k) - tailError C (m+(k+1)) :=
        dyadic_step h b (m+k) (by omega)
      exact (abs_sub_le _ (signed (u k)) _).trans
        ((add_le_add hd ih).trans_eq (by ring))
  refine (hi r).trans (sub_le_self _ ?_)
  exact div_nonneg h.1 (by positivity)

private theorem compare_common {C : ℝ} (h : ShellBound C)
    {m b r : ℕ} (hm : 4 ≤ m) (hb : 2^m ≤ b) (hr : b ≤ r) :
    dist (signed b) (signed (2^(m+r))) ≤ tailError C m := by
  have hp : b ≤ 2^(m+r) :=
    hr.trans ((Nat.le_add_left r m).trans (Nat.le_of_lt Nat.lt_two_pow_self))
  have he := compare_dyadic h hm hb r
  rw [max_eq_right hp] at he
  rw [dist_comm, Real.dist_eq]
  exact he

theorem signed_limit {C : ℝ} (h : ShellBound C) :
    ∃ A : ℝ, Tendsto signed atTop (𝓝 A) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε he
  obtain ⟨J, hJ⟩ := exists_nat_gt (C / ε)
  let m := J + 4
  have hm : 4 ≤ m := by unfold m; omega
  have hp : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hj : (J : ℝ) ≤ m := by exact_mod_cast (show J ≤ m by unfold m; omega)
  have he' : tailError C m + tailError C m < ε := by
    have hc : C < (m : ℝ)^2 * ε :=
      (div_lt_iff₀ he).mp (hJ.trans_le (hj.trans (by nlinarith only [hp, sq_nonneg ((m : ℝ)-1)])))
    have hpos : (0 : ℝ) < m := by linarith
    unfold tailError
    rw [← add_div, div_lt_iff₀ (by positivity)]
    linarith only [hc]
  refine ⟨2^m, ?_⟩
  intro b hb c hc
  let r := max b c
  have h₁ := compare_common h hm hb (show b ≤ r from le_max_left _ _)
  have h₂ := compare_common h hm hc (show c ≤ r from le_max_right _ _)
  rw [dist_comm] at h₂
  exact lt_of_le_of_lt (dist_triangle _ (signed (2^(m+r))) _)
    ((add_le_add h₁ h₂).trans_lt he')

theorem signed_error {C A : ℝ} (h : ShellBound C)
    (ha : Tendsto signed atTop (𝓝 A)) {m b : ℕ} (hm : 4 ≤ m) (hb : 2^m ≤ b) :
    |A - signed b| ≤ tailError C m := by
  let u := fun k : ℕ => max b (2^(m+k))
  have hu : Tendsto u atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    have hl : m+k < 2^(m+k) := Nat.lt_two_pow_self
    exact hk.trans ((Nat.le_add_left k m).trans (hl.le.trans (le_max_right _ _)))
  have ht : Tendsto (fun k => |signed (u k) - signed b|) atTop (𝓝 |A - signed b|) :=
    ((ha.comp hu).sub tendsto_const_nhds).abs
  apply le_of_tendsto ht
  exact Eventually.of_forall fun k => compare_dyadic h hm hb k

/-- Convergence of the signed sums for this one basin already suffices.
Monotonicity of the harmonic count rules out a negative limiting slope. -/
theorem density_of_signed {A : ℝ} (ha : Tendsto signed atTop (𝓝 A)) :
    0 ≤ A ∧ A / drift ≤ 1 ∧ Tendsto share atTop (𝓝 (A / drift)) := by
  obtain ⟨h, hh, _, ht⟩ := small_steps ha 1 zero_lt_one
  have hn : -(A / drift * h) ≤ 0 := by
    apply ge_of_tendsto ht
    refine Eventually.of_forall ?_
    intro x
    have hu : ⌊Real.exp (x-h)⌋₊ ≤ ⌊Real.exp x⌋₊ :=
      Nat.floor_mono (Real.exp_le_exp.mpr (sub_le_self x hh.le))
    have hi : 0 ≤ Hlog x - Hlog (x-h) := by
      unfold Hlog
      rw [reciprocal_interval hu]
      exact Finset.sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)
    change -(A / drift * h) ≤ Hlog x - Hlog (x-h) - A / drift * h
    linarith only [hi]
  have hp : 0 ≤ A := by
    by_contra! hneg
    have hm := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg drift_pos) hh
    exact (not_lt_of_ge hn) (neg_pos.mpr hm)
  obtain ⟨hlim, hu⟩ := basin ha hp
  exact ⟨hp, hu, hlim⟩

theorem limit_of_shell_bound {C : ℝ} (hc : ShellBound C) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
      ∀ m b : ℕ, 4 ≤ m → 2^m ≤ b → |δ * drift - signed b| ≤ tailError C m := by
  obtain ⟨A, ha⟩ := signed_limit hc
  obtain ⟨hp, hu, ht⟩ := density_of_signed ha
  refine ⟨A / drift, div_nonneg hp drift_pos.le, hu, ht, ?_⟩
  intro m b hm hb
  rw [div_mul_cancel₀ _ drift_pos.ne']
  exact signed_error hc ha hm hb

end CollatzDeltaOne.Fixed
