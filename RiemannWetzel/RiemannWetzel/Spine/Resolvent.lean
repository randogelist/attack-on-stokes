import RiemannWetzel.Spine.Definitions

/-!
BX17. A paired logarithmic derivative and a one-sided test for zeros.

Only the forward direction needs the analytic factorization input. For
the converse, differentiate the squared modulus along horizontal lines.
This avoids any hypothesis about the order or multiplicity of a zero.
-/

noncomputable section

open Set Filter Topology
namespace RiemannWetzel
set_option autoImplicit false

/-- Weak positivity already suffices to exclude a zero on the right. -/
def ResolventNonnegative (f : Fn) : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0 → 0 ≤ (deriv f s / f s).re

/-- A pair at t = 0 contributes twice the central pole. -/
def polePair (s : ℂ) (t : ℝ) : ℂ :=
  (s - half - (t : ℂ) * Complex.I)⁻¹ + (s - half + (t : ℂ) * Complex.I)⁻¹

/-- Heights can be repeated or weighted by their positive multiplicities.
Weight zero allows padding finite lists. Convergence is for the paired
terms and is never asserted for the two unpaired series. -/
def PairedExpansion (f : Fn) : Prop :=
  ∃ (height : ℕ → ℝ) (mult : ℕ → ℕ), (∃ i, 0 < mult i) ∧
    ∀ s : ℂ, 1 / 2 < s.re → f s ≠ 0 →
      HasSum (fun n => ((mult n : ℝ) : ℂ) * polePair s (height n)) (deriv f s / f s)

/-- This is the remaining implication from the centered Hadamard product.
The nonempty list of poles is part of the obligation. -/
def BX17Input : Prop :=
  ∀ f : Fn, Differentiable ℂ f → f ≠ 0 → OrderOne f → RealEven f →
    OnLine f → PairedExpansion f

private theorem positive_reciprocal {z : ℂ} (h : 0 < z.re) : 0 < z⁻¹.re := by
  have hz : z ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at h
    exact (lt_irrefl _ h)
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.mpr hz)

theorem polePair_pos {s : ℂ} (hs : 1 / 2 < s.re) (t : ℝ) :
    0 < (polePair s t).re := by
  have hh : half.re = 1 / 2 := by
    have hc : half = ((1 / 2 : ℝ) : ℂ) := by simp [half]
    rw [hc, Complex.ofReal_re]
  unfold polePair
  rw [Complex.add_re]
  apply add_pos
  · apply positive_reciprocal
    simpa [hh] using sub_pos.mpr hs
  · apply positive_reciprocal
    simpa [hh] using sub_pos.mpr hs

theorem PairedExpansion.positive {f : Fn} (h : PairedExpansion f) :
    ResolventPositive f := by
  obtain ⟨height, mult, ⟨i, hi⟩, hsum⟩ := h
  intro s hs hne
  have hr := Complex.hasSum_re (hsum s hs hne)
  rw [← hr.tsum_eq]
  refine hr.summable.tsum_pos (fun n => ?_) i ?_
  · rw [Complex.re_ofReal_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (polePair_pos hs _).le
  · rw [Complex.re_ofReal_mul]
    exact mul_pos (by exact_mod_cast hi) (polePair_pos hs _)

theorem ResolventPositive.nonnegative {f : Fn} (h : ResolventPositive f) :
    ResolventNonnegative f := fun s hs hne => (h s hs hne).le

section Horizontal

variable {f : Fn}

/-- Twice the scalar product of the analytic derivative and the value. -/
private def horizontalRate (f : Fn) (z : ℂ) : ℝ :=
  2 * ((deriv f z).re * (f z).re + (deriv f z).im * (f z).im)

private theorem horizontal_derivative (hf : Differentiable ℂ f) (s : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.normSq (f ((x : ℂ) + s)))
      (horizontalRate f ((t : ℂ) + s)) t := by
  have ha : HasDerivAt (fun z : ℂ => z + s) 1 (t : ℂ) :=
    (hasDerivAt_id' (t : ℂ)).add_const s
  have hb : HasDerivAt (fun z : ℂ => f (z + s))
      (deriv f ((t : ℂ) + s)) (t : ℂ) := by
    simpa only [Function.comp_def, mul_one] using
      ((hf ((t : ℂ) + s)).hasDerivAt.comp (t : ℂ) ha)
  have hc : HasDerivAt (fun x : ℝ => f ((x : ℂ) + s))
      (deriv f ((t : ℂ) + s)) t := hb.comp_ofReal
  have hr : HasDerivAt (fun x : ℝ => (f ((x : ℂ) + s)).re)
      (deriv f ((t : ℂ) + s)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hi : HasDerivAt (fun x : ℝ => (f ((x : ℂ) + s)).im)
      (deriv f ((t : ℂ) + s)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  simp only [Complex.normSq_apply]
  apply ((hr.mul hr).add (hi.mul hi)).congr_deriv
  unfold horizontalRate
  ring

private theorem horizontal_nonneg (h : ResolventNonnegative f)
    {z : ℂ} (hz : 1 / 2 < z.re) : 0 ≤ horizontalRate f z := by
  unfold horizontalRate
  by_cases he : f z = 0
  · simp [he]
  have hdiv := h z hz he
  rw [Complex.div_re, ← add_div] at hdiv
  have hs := mul_nonneg hdiv (Complex.normSq_nonneg (f z))
  rw [div_mul_cancel₀ _ (Complex.normSq_pos.mpr he).ne'] at hs
  exact mul_nonneg (by norm_num) hs

/-- Squared modulus is nondecreasing along each horizontal ray on the
right of the line, including through any putative zero. -/
theorem horizontal_monotone (hf : Differentiable ℂ f)
    (h : ResolventNonnegative f) (s : ℂ) :
    MonotoneOn (fun x : ℝ => Complex.normSq (f ((x : ℂ) + s))) (Ioi (1 / 2 - s.re)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (f' := fun t : ℝ => horizontalRate f ((t : ℂ) + s))
  · exact fun t _ => (horizontal_derivative hf s t).continuousAt.continuousWithinAt
  · exact fun t _ => (horizontal_derivative hf s t).hasDerivWithinAt
  · intro t ht
    have hlt : 1 / 2 - s.re < t := interior_subset ht
    apply horizontal_nonneg h
    rw [Complex.add_re, Complex.ofReal_re]
    linarith

/-- If the value vanished at s, it would vanish along the segment to
its left until the critical line. This supplies a nonisolated zero. -/
theorem no_zero_right (hf : Differentiable ℂ f) (hn : f ≠ 0)
    (h : ResolventNonnegative f) (s : ℂ) (hs : 1 / 2 < s.re) : f s ≠ 0 := by
  intro hzero
  have hacc : s ∈ closure ({z | f z = (0 : Fn) z} \ {s}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hε (sub_pos.mpr hs))
    have hsmall : d < ε := lt_of_lt_of_le hd' (min_le_left _ _)
    have hgap : d < s.re - 1 / 2 := lt_of_lt_of_le hd' (min_le_right _ _)
    let w : ℂ := ((-d : ℝ) : ℂ) + s
    have hleft : -d ∈ Ioi (1 / 2 - s.re) := by
      change 1 / 2 - s.re < -d
      linarith
    have hright : (0 : ℝ) ∈ Ioi (1 / 2 - s.re) := sub_neg.mpr hs
    have hle := horizontal_monotone hf h s hleft hright (neg_nonpos.mpr hd.le)
    have hnorm : Complex.normSq (f w) ≤ 0 := by simpa [w, hzero] using hle
    have hw : f w = 0 :=
      Complex.normSq_eq_zero.mp (le_antisymm hnorm (Complex.normSq_nonneg _))
    have hwne : w ≠ s := by
      intro he
      have hr := congrArg Complex.re he
      simp [w] at hr
      linarith
    refine ⟨w, ⟨hw, hwne⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    simpa [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd] using hsmall
  have af : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have dz : Differentiable ℂ (0 : Fn) := by
    change Differentiable ℂ (fun _ : ℂ => (0 : ℂ))
    fun_prop
  have az : AnalyticOnNhd ℂ (0 : Fn) univ := fun z _ => dz.analyticAt z
  have heq : EqOn f (0 : Fn) univ :=
    af.eqOn_of_preconnected_of_mem_closure az isPreconnected_univ (mem_univ s) hacc
  exact hn (funext fun z => heq (mem_univ z))

/-- The converse only needs reflection, entire differentiability,
nontriviality and weak positivity. No product formula is used. -/
theorem onLine_of_nonnegative (hf : Differentiable ℂ f) (hn : f ≠ 0)
    (hs : ∀ s, f (1 - s) = f s) (h : ResolventNonnegative f) : OnLine f := by
  intro z hz
  apply le_antisymm
  · exact le_of_not_gt (fun hgt => no_zero_right hf hn h z hgt hz)
  · apply le_of_not_gt
    intro hlt
    have hr : 1 / 2 < (1 - z).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    exact no_zero_right hf hn h (1 - z) hr ((hs z).trans hz)

theorem bx17 (hf : Differentiable ℂ f) (hn : f ≠ 0) (hs : RealEven f)
    (expansion : OnLine f → PairedExpansion f) :
    OnLine f ↔ ResolventPositive f :=
  ⟨fun h => (expansion h).positive, fun h => onLine_of_nonnegative hf hn hs.1 h.nonnegative⟩

end Horizontal

/-- Replace only R03, leaving the normalization, zero count and all
other analytic requirements unchanged. -/
def ResolventClass (f : Fn) : Prop :=
  Differentiable ℂ f ∧ f ≠ 0 ∧ OrderOne f ∧ RealEven f ∧ ResolventPositive f ∧
    FiniteBands f ∧ Discrepancy f ∧ Normalized f

theorem admissible_of_resolvent {f : Fn} (h : ResolventClass f) : Admissible f := by
  obtain ⟨hf, hn, ho, hs, hp, hb, hd, hnorm⟩ := h
  exact ⟨hf, hn, ho, hs, onLine_of_nonnegative hf hn hs.1 hp.nonnegative, hb, hd, hnorm⟩

theorem wetzel_of_resolvent (h : Wetzel ResolventClass) : RIEMANN_WETZEL_HYPOTHESIS := by
  obtain ⟨S, hu, hs, hpc⟩ := h
  exact ⟨S, hu, fun f hf => admissible_of_resolvent (hs f hf), hpc⟩

theorem admissible_iff_resolvent (input : BX17Input) (f : Fn) :
    Admissible f ↔ ResolventClass f := by
  constructor
  · intro h
    exact ⟨h.entire, h.nonzero, h.order, h.symmetry,
      (input f h.entire h.nonzero h.order h.symmetry h.line).positive,
      h.finite, h.discrepancy, h.normalized⟩
  · exact admissible_of_resolvent

theorem bx17_wetzel (input : BX17Input) :
    RIEMANN_WETZEL_HYPOTHESIS ↔ Wetzel ResolventClass := by
  have he : Admissible = ResolventClass := funext fun f =>
    propext (admissible_iff_resolvent input f)
  unfold RIEMANN_WETZEL_HYPOTHESIS
  rw [he]

end RiemannWetzel
end
