import MasterPackage.AtomicHerglotzEncoding_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.FixedHeightPoissonEdges

open IndependentPoissonResidueEdges AtomicHerglotzEncoding

/-!
SOURCE ONLY — UNCOMPILED.
Fixed-height sampling for the literal positive atomic Cauchy transform.
At height 1/4, the off-diagonal Poisson row sum is at most 1/4.
This elementary estimate uses two telescoping reciprocal sums instead of
the exact Basel sum. It yields an inverse stability factor of 4/3.

The reverse convergence argument needs only pointwise convergence of the
fixed-height imaginary probes: the common dyadic mass envelope makes the
mass-error tail small uniformly, so a finite prefix of probes suffices at
each prescribed tolerance. No variable-height limit, interpolation, or
boundary compatibility is needed.
-/

def height : ℝ := 1 / 4

def fixedKernel (m n : ℕ) : ℝ := poissonKernel m n height

def fixedProbe (a : ℕ → ℝ) (m : ℕ) : ℝ := interiorProbe a m height

def reciprocalGap (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)

theorem reciprocalGap_nonneg (k : ℕ) : 0 ≤ reciprocalGap k := by
  unfold reciprocalGap
  apply sub_nonneg.mpr
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem reciprocalGap_eq (k : ℕ) :
    reciprocalGap k = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  unfold reciprocalGap
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2] <;> ring

theorem reciprocalGap_sum_range (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalGap k) =
      1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, reciprocalGap]
    push_cast
    ring

theorem reciprocalGap_sum_range_le_one (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalGap k) ≤ 1 := by
  rw [reciprocalGap_sum_range]
  have h : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
  linarith

theorem fixedKernel_nonneg (m n : ℕ) : 0 ≤ fixedKernel m n :=
  poissonKernel_nonneg m n height

theorem fixedKernel_diag (m : ℕ) : fixedKernel m m = 1 :=
  poissonKernel_diag m (by norm_num [height])

private theorem fixedKernel_le_gap_of_square
    (m n k : ℕ)
    (hs : ((n : ℝ) - (m : ℝ)) ^ 2 = ((k : ℝ) + 1) ^ 2) :
    fixedKernel m n ≤ (1 / 8 : ℝ) * reciprocalGap k := by
  rw [fixedKernel, poissonKernel, hs, reciprocalGap_eq, height]
  let t : ℝ := (k : ℝ) + 1
  have ht : 1 ≤ t := by
    dsimp [t]
    have hn : 0 ≤ (k : ℝ) := by positivity
    linarith
  have ht0 : 0 < t := by linarith
  have hd : 0 < t ^ 2 + (1 / 4 : ℝ) ^ 2 := by positivity
  have he : 0 < t * (t + 1) := by positivity
  have heq : (k : ℝ) + 2 = t + 1 := by dsimp [t]; ring
  rw [heq]
  change (1 / 4 : ℝ)^2 / (t^2 + (1 / 4 : ℝ)^2) ≤
    (1 / 8 : ℝ) * (1 / (t * (t+1)))
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hd he).mpr
  have hh : 0 ≤ t * (t - 1) := mul_nonneg ht0.le (sub_nonneg.mpr ht)
  nlinarith

theorem fixedKernel_left_bound (m n : ℕ) (h : n < m) :
    fixedKernel m n ≤ (1 / 8 : ℝ) * reciprocalGap (m - n - 1) := by
  apply fixedKernel_le_gap_of_square
  have hc : ((m - n - 1 : ℕ) : ℝ) + 1 = (m : ℝ) - (n : ℝ) := by
    have hn : m - n - 1 + 1 + n = m := by omega
    have hr : ((m - n - 1 : ℕ) : ℝ) + 1 + (n : ℝ) = (m : ℝ) := by
      exact_mod_cast hn
    linarith
  rw [hc]
  ring

theorem fixedKernel_right_bound (m n : ℕ) (h : m < n) :
    fixedKernel m n ≤ (1 / 8 : ℝ) * reciprocalGap (n - m - 1) := by
  apply fixedKernel_le_gap_of_square
  have hc : ((n - m - 1 : ℕ) : ℝ) + 1 = (n : ℝ) - (m : ℝ) := by
    have hn : n - m - 1 + 1 + m = n := by omega
    have hr : ((n - m - 1 : ℕ) : ℝ) + 1 + (m : ℝ) = (n : ℝ) := by
      exact_mod_cast hn
    linarith
  rw [hc]

private theorem leftGap_sum_le_one (m N : ℕ) :
    (∑ n ∈ (Finset.range N).filter (fun n => n < m),
      reciprocalGap (m - n - 1)) ≤ 1 := by
  classical
  let L := (Finset.range N).filter (fun n => n < m)
  let f : ℕ → ℕ := fun n => m - n - 1
  have hi : Set.InjOn f (↑L : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (show a ∈ L from ha)).2
    have hb' := (Finset.mem_filter.mp (show b ∈ L from hb)).2
    dsimp [f] at hab
    omega
  have hs : L.image f ⊆ Finset.range m := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have hn' := (Finset.mem_filter.mp hn).2
    apply Finset.mem_range.mpr
    dsimp [f]
    omega
  change (∑ n ∈ L, reciprocalGap (f n)) ≤ 1
  calc
    _ = ∑ k ∈ L.image f, reciprocalGap k := (Finset.sum_image hi).symm
    _ ≤ ∑ k ∈ Finset.range m, reciprocalGap k :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => reciprocalGap_nonneg k)
    _ ≤ 1 := reciprocalGap_sum_range_le_one m

private theorem rightGap_sum_le_one (m N : ℕ) :
    (∑ n ∈ (Finset.range N).filter (fun n => m < n),
      reciprocalGap (n - m - 1)) ≤ 1 := by
  classical
  let R := (Finset.range N).filter (fun n => m < n)
  let f : ℕ → ℕ := fun n => n - m - 1
  have hi : Set.InjOn f (↑R : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (show a ∈ R from ha)).2
    have hb' := (Finset.mem_filter.mp (show b ∈ R from hb)).2
    dsimp [f] at hab
    omega
  have hs : R.image f ⊆ Finset.range N := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    apply Finset.mem_range.mpr
    dsimp [f]
    omega
  change (∑ n ∈ R, reciprocalGap (f n)) ≤ 1
  calc
    _ = ∑ k ∈ R.image f, reciprocalGap k := (Finset.sum_image hi).symm
    _ ≤ ∑ k ∈ Finset.range N, reciprocalGap k :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => reciprocalGap_nonneg k)
    _ ≤ 1 := reciprocalGap_sum_range_le_one N

/-- Uniform in the row and truncation: no Basel-sum identity required. -/
theorem FIXED_KERNEL_OFFDIAG_SUM_LE_QUARTER (m N : ℕ) :
    (∑ n ∈ (Finset.range N).erase m, fixedKernel m n) ≤ 1 / 4 := by
  classical
  let L := (Finset.range N).filter (fun n => n < m)
  let R := (Finset.range N).filter (fun n => m < n)
  have heq : (Finset.range N).erase m = L ∪ R := by
    ext n
    simp only [L, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range]
    omega
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro n hn hr
    have hl := (Finset.mem_filter.mp hn).2
    have hh := (Finset.mem_filter.mp hr).2
    omega
  have hl : (∑ n ∈ L, fixedKernel m n) ≤ 1 / 8 := by
    calc
      _ ≤ ∑ n ∈ L, (1 / 8 : ℝ) * reciprocalGap (m - n - 1) :=
        Finset.sum_le_sum (fun n hn => fixedKernel_left_bound m n
          (Finset.mem_filter.mp hn).2)
      _ = (1 / 8 : ℝ) * (∑ n ∈ L, reciprocalGap (m - n - 1)) := by
        rw [Finset.mul_sum]
      _ ≤ 1 / 8 := by
        have h := leftGap_sum_le_one m N
        change (∑ n ∈ L, reciprocalGap (m - n - 1)) ≤ 1 at h
        linarith
  have hr : (∑ n ∈ R, fixedKernel m n) ≤ 1 / 8 := by
    calc
      _ ≤ ∑ n ∈ R, (1 / 8 : ℝ) * reciprocalGap (n - m - 1) :=
        Finset.sum_le_sum (fun n hn => fixedKernel_right_bound m n
          (Finset.mem_filter.mp hn).2)
      _ = (1 / 8 : ℝ) * (∑ n ∈ R, reciprocalGap (n - m - 1)) := by
        rw [Finset.mul_sum]
      _ ≤ 1 / 8 := by
        have h := rightGap_sum_le_one m N
        change (∑ n ∈ R, reciprocalGap (n - m - 1)) ≤ 1 at h
        linarith
  rw [heq, Finset.sum_union hd]
  linarith

def finiteProbe (a : ℕ → ℝ) (m N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, a n * fixedKernel m n

/-- Finite linear error estimate, with the diagonal removed exactly. -/
theorem FINITE_FIXED_PROBE_ERROR
    (a b : ℕ → ℝ) (A : ℝ) (hA : ∀ n, |a n - b n| ≤ A)
    (m N : ℕ) (hm : m < N) :
    |(finiteProbe a m N - finiteProbe b m N) - (a m - b m)| ≤ A / 4 := by
  classical
  let f : ℕ → ℝ := fun n => (a n - b n) * fixedKernel m n
  have hm' : m ∈ Finset.range N := Finset.mem_range.mpr hm
  have hsplit := Finset.sum_erase_add (Finset.range N) f hm'
  have hf : f m = a m - b m := by simp [f, fixedKernel_diag]
  rw [hf] at hsplit
  have heq : (finiteProbe a m N - finiteProbe b m N) - (a m - b m) =
      ∑ n ∈ (Finset.range N).erase m, f n := by
    unfold finiteProbe
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    change (∑ n ∈ Finset.range N, f n) - (a m - b m) = _
    linarith
  rw [heq]
  calc
    _ ≤ ∑ n ∈ (Finset.range N).erase m, |f n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Finset.range N).erase m, A * fixedKernel m n := by
      apply Finset.sum_le_sum
      intro n hn
      dsimp [f]
      rw [abs_mul, abs_of_nonneg (fixedKernel_nonneg m n)]
      exact mul_le_mul_of_nonneg_right (hA n) (fixedKernel_nonneg m n)
    _ = A * (∑ n ∈ (Finset.range N).erase m, fixedKernel m n) := by
      rw [Finset.mul_sum]
    _ ≤ A / 4 := by
      have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
      have hh := mul_le_mul_of_nonneg_left (FIXED_KERNEL_OFFDIAG_SUM_LE_QUARTER m N) hA0
      linarith

theorem finiteProbe_tendsto (a : ℕ → ℝ) (ha : MassBound a) (m : ℕ) :
    Tendsto (finiteProbe a m) atTop (𝓝 (fixedProbe a m)) := by
  let z : ℂ := Complex.mk (m : ℝ) height
  have hz : 0 < z.im := by change 0 < height; norm_num [height]
  have hp := atomicProfile_prefix_tendsto a ha z hz
  have hi := (Complex.continuous_im.tendsto (atomicProfile a z)).comp hp
  have hc : Tendsto (fun _ : ℕ => height) atTop (𝓝 height) := tendsto_const_nhds
  simpa only [Function.comp_def, z, FINITE_CAUCHY_PROFILE_POISSON_READOUT,
    finiteProbe, fixedKernel, poissonProbe, fixedProbe, interiorProbe]
    using hc.mul hi

theorem INFINITE_FIXED_PROBE_ERROR
    (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b)
    (A : ℝ) (hA : ∀ n, |a n - b n| ≤ A) (m : ℕ) :
    |(fixedProbe a m - fixedProbe b m) - (a m - b m)| ≤ A / 4 := by
  have h := ((finiteProbe_tendsto a ha m).sub
    (finiteProbe_tendsto b hb m)).sub
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => a m - b m) atTop (𝓝 (a m - b m)))
  have habs := (continuous_abs.tendsto _).comp h
  apply le_of_tendsto habs
  filter_upwards [eventually_ge_atTop (m + 1)] with N hN
  exact FINITE_FIXED_PROBE_ERROR a b A hA m N (by omega)

def massErrorSup (a b : ℕ → ℝ) : ℝ :=
  sSup (Set.range (fun n => |a n - b n|))

theorem massWeight_le_one (n : ℕ) : massWeight n ≤ 1 := by
  unfold massWeight
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have h0 : 0 ≤ (1 / 2 : ℝ)^n := by positivity
    linarith

theorem massError_le_weight (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b)
    (n : ℕ) : |a n - b n| ≤ massWeight n := by
  apply abs_le.mpr
  constructor <;> linarith [(ha n).1, (ha n).2, (hb n).1, (hb n).2]

theorem massError_bddAbove (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b) :
    BddAbove (Set.range (fun n => |a n - b n|)) := by
  refine ⟨1, ?_⟩
  rintro x ⟨n, rfl⟩
  exact (massError_le_weight a b ha hb n).trans (massWeight_le_one n)

theorem massError_le_sup (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b)
    (n : ℕ) : |a n - b n| ≤ massErrorSup a b :=
  le_csSup (massError_bddAbove a b ha hb) ⟨n, rfl⟩

theorem massErrorSup_nonneg (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b) :
    0 ≤ massErrorSup a b :=
  (abs_nonneg _).trans (massError_le_sup a b ha hb 0)

theorem massErrorSup_le_of_forall (a b : ℕ → ℝ) (C : ℝ)
    (h : ∀ n, |a n - b n| ≤ C) : massErrorSup a b ≤ C := by
  unfold massErrorSup
  apply csSup_le
  · exact ⟨_, ⟨0, rfl⟩⟩
  · rintro x ⟨n, rfl⟩
    exact h n

theorem massError_le_probe_add_quarter_sup
    (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b) (m : ℕ) :
    |a m - b m| ≤ |fixedProbe a m - fixedProbe b m| + massErrorSup a b / 4 := by
  have h := INFINITE_FIXED_PROBE_ERROR a b ha hb (massErrorSup a b)
    (massError_le_sup a b ha hb) m
  let p := fixedProbe a m - fixedProbe b m
  let d := a m - b m
  change |p - d| ≤ massErrorSup a b / 4 at h
  change |d| ≤ |p| + massErrorSup a b / 4
  have heq : d = p + -(p - d) := by ring
  calc
    |d| = |p + -(p-d)| := congrArg abs heq
    _ ≤ |p| + |-(p-d)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; linarith

/-- Quantitative inverse stability for the encoded masses, not the
unbounded original real coordinates. -/
theorem FIXED_PROBE_INVERSE_STABILITY
    (a b : ℕ → ℝ) (ha : MassBound a) (hb : MassBound b) (ε : ℝ)
    (h : ∀ m, |fixedProbe a m - fixedProbe b m| ≤ ε) :
    massErrorSup a b ≤ (4 / 3 : ℝ) * ε := by
  have H := massErrorSup_le_of_forall a b
    (ε + massErrorSup a b / 4) (fun m =>
      (massError_le_probe_add_quarter_sup a b ha hb m).trans
        (add_le_add_right (h m) _))
  linarith

private theorem finitePrefixUniform (P : ℕ → ℕ → Prop) (K : ℕ)
    (h : ∀ m : ℕ, m < K → ∃ N : ℕ, ∀ r : ℕ, N ≤ r → P r m) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ m : ℕ, m < K → P r m := by
  induction K with
  | zero => exact ⟨0, fun r hr m hm => by omega⟩
  | succ K ih =>
    obtain ⟨N, hN⟩ := ih (fun m hm => h m (by omega))
    obtain ⟨M, hM⟩ := h K (by omega)
    refine ⟨max N M, ?_⟩
    intro r hr m hm
    by_cases hmk : m < K
    · exact hN r (le_trans (le_max_left N M) hr) m hmk
    · have heq : m = K := by omega
      subst m
      exact hM r (le_trans (le_max_right N M) hr)

/-- Pointwise probe convergence suffices because the mass errors have a
common dyadic envelope. Only finitely many probes are used per tolerance. -/
theorem FIXED_PROBES_TO_UNIFORM_MASS_CONVERGENCE
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ r, MassBound (a r)) (hb : MassBound b)
    (h : ∀ m, Tendsto (fun r => fixedProbe (a r) m) atTop
      (𝓝 (fixedProbe b m))) :
    Tendsto (fun r => massErrorSup (a r) b) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  have hw : Tendsto massWeight atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hw) (ε / 2) hhalf
  have htail : ∀ m, K ≤ m → massWeight m < ε / 2 := by
    intro m hm
    simpa [Real.dist_eq, abs_of_nonneg (massWeight_pos m).le] using hK m hm
  have hprefix : ∀ m, m < K → ∃ N : ℕ, ∀ r, N ≤ r →
      |fixedProbe (a r) m - fixedProbe b m| < ε / 2 := by
    intro m hm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h m)) (ε / 2) hhalf
    exact ⟨N, fun r hr => by simpa [Real.dist_eq] using hN r hr⟩
  obtain ⟨N, hN⟩ := finitePrefixUniform
    (fun r m => |fixedProbe (a r) m - fixedProbe b m| < ε / 2)
    K hprefix
  refine ⟨N, ?_⟩
  intro r hr
  have hS0 := massErrorSup_nonneg (a r) b (ha r) hb
  have hS : massErrorSup (a r) b ≤ ε / 2 + massErrorSup (a r) b / 4 := by
    apply massErrorSup_le_of_forall
    intro m
    by_cases hm : m < K
    · have hsmall := hN r hr m hm
      have he := massError_le_probe_add_quarter_sup (a r) b (ha r) hb m
      linarith
    · have hsmall := htail m (le_of_not_gt hm)
      have he := massError_le_weight (a r) b (ha r) hb m
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hS0]
  linarith

theorem FIXED_PROBES_TO_MASS_COORDINATES
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ r, MassBound (a r)) (hb : MassBound b)
    (h : ∀ m, Tendsto (fun r => fixedProbe (a r) m) atTop
      (𝓝 (fixedProbe b m))) :
    ∀ m, Tendsto (fun r => a r m) atTop (𝓝 (b m)) := by
  intro m
  have hs := FIXED_PROBES_TO_UNIFORM_MASS_CONVERGENCE a b ha hb h
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs) ε hε
  refine ⟨N, ?_⟩
  intro r hr
  have he := massError_le_sup (a r) b (ha r) hb m
  have hS := massErrorSup_nonneg (a r) b (ha r) hb
  have hlt : massErrorSup (a r) b < ε := by
    simpa [Real.dist_eq, abs_of_nonneg hS] using hN r hr
  simpa [Real.dist_eq] using he.trans_lt hlt

theorem MASS_COORDINATES_TO_FIXED_PROBES
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (ha : ∀ r, MassBound (a r)) (hb : MassBound b)
    (h : ∀ m, Tendsto (fun r => a r m) atTop (𝓝 (b m))) :
    ∀ m, Tendsto (fun r => fixedProbe (a r) m) atTop
      (𝓝 (fixedProbe b m)) := by
  intro m
  let z : ℂ := Complex.mk (m : ℝ) height
  have hz : 0 < z.im := by change 0 < height; norm_num [height]
  have hC := ATOMIC_COORDINATES_TO_INTERIOR a b ha hb h z hz
  have hi := (Complex.continuous_im.tendsto (atomicProfile b z)).comp hC
  have hc : Tendsto (fun _ : ℕ => height) atTop (𝓝 height) := tendsto_const_nhds
  exact hc.mul hi

/-- The fixed-height imaginary samples of the constructed analytic face
are equivalent to convergence of every original real coordinate. -/
theorem REAL_COORDINATES_IFF_FIXED_PROBES
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    (∀ m, Tendsto (fun r => a r m) atTop (𝓝 (b m))) ↔
      ∀ m, Tendsto (fun r => fixedProbe (encodedMass (a r)) m) atTop
        (𝓝 (fixedProbe (encodedMass b) m)) := by
  constructor
  · intro h
    exact MASS_COORDINATES_TO_FIXED_PROBES
      (fun r => encodedMass (a r)) (encodedMass b)
      (fun r => encodedMass_bound _) (encodedMass_bound _)
      (fun m => (ENCODED_MASS_CONVERGENCE_IFF a b m).mpr (h m))
  · intro h m
    exact (ENCODED_MASS_CONVERGENCE_IFF a b m).mp
      (FIXED_PROBES_TO_MASS_COORDINATES
        (fun r => encodedMass (a r)) (encodedMass b)
        (fun r => encodedMass_bound _) (encodedMass_bound _) h m)

end MasterPackage.FixedHeightPoissonEdges
