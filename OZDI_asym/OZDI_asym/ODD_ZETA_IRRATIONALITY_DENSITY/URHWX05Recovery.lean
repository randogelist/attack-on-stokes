import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Poles

/-!
# WX-05. Compact recovery from a local Taylor estimate

Only mesh points in the support of the given compact test contribute.
Their number grows with X, but their total length is uniformly bounded.
This turns the local approximation into the arithmetic limit (5).
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter LanglandsAssembly MeasureTheory TheEndOfRH
open scoped Topology ENNReal

def active (X N : ℕ) : Finset ℤ :=
  (indices X).filter fun k => |node X k| ≤ (N : ℝ) + 1

theorem active_length (X N : ℕ) :
    mesh X * ((active X N).card : ℝ) ≤ 2 * ((N : ℝ) + 1) + 1 := by
  let L : ℤ := ((N : ℤ) + 1) * (degree X : ℤ)^2
  have hd := pow_pos (degree_pos X) 2
  have hsub : active X N ⊆ Finset.Icc (-L) L := by
    intro k hk
    have hh := (Finset.mem_filter.mp hk).2
    rw [node, mesh, ← div_eq_mul_one_div, abs_div, abs_of_pos hd, div_le_iff₀ hd] at hh
    have hk' : -(L : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (L : ℝ) := by
      simpa only [L, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one,
        Int.cast_pow] using abs_le.mp hh
    rw [Finset.mem_Icc]
    exact_mod_cast hk'
  have hl : 0 ≤ L := by
    unfold L
    positivity
  have hc : ((Finset.Icc (-L) L).card : ℝ) = (L : ℝ) + 1 - (-(L : ℝ)) := by
    exact_mod_cast Int.card_Icc_of_le (-L) L (by omega)
  have he : mesh X ≤ 1 := by
    rw [mesh, div_le_iff₀ hd, one_mul]
    nlinarith [degree_ge_one X]
  calc
    _ ≤ mesh X * ((Finset.Icc (-L) L).card : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) (mesh_pos X).le
    _ = 2 * ((N : ℝ) + 1) + mesh X := by
      rw [hc, mesh]
      simp only [L, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_pow]
      have hp := (degree_pos X).ne'
      field_simp
      ring
    _ ≤ _ := add_le_add_right he _

def FitsWindow (φ : TestFunction) (N : ℕ) : Prop :=
  ∀ v, (N : ℝ) + 1 < |v| → φ v = 0

theorem fits_some_window (φ : TestFunction) : ∃ N, FitsWindow φ N := by
  have hc : IsCompact (tsupport (φ : ℝ → ℝ)) := φ.hasCompactSupport
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine ⟨N, fun v hv => image_eq_zero_of_notMem_tsupport ?_⟩
  intro h
  have hh := Metric.mem_closedBall.mp (hr h)
  rw [Real.dist_eq, sub_zero] at hh
  linarith

theorem oddTest_fits (j N : ℕ) : FitsWindow (oddTest j N) N := by
  intro v h
  have ht : taper N v = 0 := by
    rw [taper, max_eq_left (sub_nonpos.mpr h.le), min_eq_right zero_le_one]
  change taper N v * _ = 0
  rw [ht, zero_mul]

def weighted (X : ℕ) (φ : TestFunction) (f : ℝ → ℝ) : ℝ :=
  mesh X * ∑ k ∈ indices X, φ (node X k) * f (node X k)

theorem weighted_bound (X : ℕ) {φ : TestFunction} {N : ℕ} (hw : FitsWindow φ N)
    (f : ℝ → ℝ) {B δ : ℝ} (hb : ∀ t, ‖φ t‖ ≤ B) (hd : 0 < δ)
    (hf : ∀ v, |v| ≤ (N : ℝ) + 1 → |f v| < δ) :
    |weighted X φ f| ≤ (2 * ((N : ℝ) + 1) + 1) * (B * δ) := by
  let w (k : ℤ) := φ (node X k) * f (node X k)
  have he : ∑ k ∈ active X N, w k = ∑ k ∈ indices X, w k := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hn
    have hout : (N : ℝ) + 1 < |node X k| :=
      lt_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hk, h⟩))
    simp only [w, hw _ hout, zero_mul]
  have hb0 := (norm_nonneg _).trans (hb 0)
  have hs : |∑ k ∈ active X N, w k| ≤ (active X N).card * (B * δ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∑ k ∈ active X N, |w k| ≤ ∑ _k ∈ active X N, B * δ := by
      refine Finset.sum_le_sum fun k hk => ?_
      unfold w
      rw [abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul (hb _) (hf _ (Finset.mem_filter.mp hk).2).le (abs_nonneg _) hb0
    simpa only [Finset.sum_const, nsmul_eq_mul] using h
  change |mesh X * ∑ k ∈ indices X, w k| ≤ _
  rw [← he, abs_mul, abs_of_pos (mesh_pos X)]
  refine (mul_le_mul_of_nonneg_left hs (mesh_pos X).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (active_length X N) (mul_nonneg hb0 hd.le)

theorem weighted_tendsto {φ : TestFunction} {N : ℕ} (hw : FitsWindow φ N) (f : ℕ → ℝ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ v, |v| ≤ (N : ℝ) + 1 → |f X v| < ε) :
    Tendsto (fun X => weighted X φ (f X)) atTop (𝓝 0) := by
  obtain ⟨B, hb⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hb0 := (norm_nonneg _).trans (hb 0)
  let L : ℝ := 2 * ((N : ℝ) + 1) + 1
  have hl : 0 < L := by
    unfold L
    positivity
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (L * (B + 1))
  have hp : 0 < L * (B + 1) := by positivity
  have hd : 0 < δ := div_pos he hp
  filter_upwards [h δ hd] with X hx
  rw [Real.dist_eq, sub_zero]
  refine (weighted_bound X hw (f X) hb hd hx).trans_lt ?_
  change L * (B * δ) < ε
  rw [← mul_assoc]
  calc
    _ < L * (B + 1) * δ :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (lt_add_one B) hl) hd
    _ = ε := mul_div_cancel₀ _ hp.ne'

variable {H : StripLFamily} {m : H.Object}

def sampledPoles (H : StripLFamily) (m : H.Object) (φ : TestFunction) (N X : ℕ) : ℝ :=
  ∑ s ∈ window H m N, (multiplicity H m s : ℝ) * kernelSum X φ s.val.im

theorem sampledPoles_eq (H : StripLFamily) (m : H.Object) (φ : TestFunction) (N X : ℕ) :
    sampledPoles H m φ N X = mesh X / (2 * Real.pi) *
      ∑ k ∈ indices X, φ (node X k) * poleSum H m N X (node X k) := by
  simp only [sampledPoles, kernelSum, poleSum, profile, node, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem difference_eq (H : StripLFamily) (m : H.Object) (D : PrimeData)
    (φ : TestFunction) (N X : ℕ) (hx : 3 ≤ X) :
    D.statistic X φ - sampledPoles H m φ N X =
      weighted X φ (fun v => D.jump X v - poleSum H m N X v) / (2 * Real.pi) := by
  rw [PrimeData.statistic, if_neg (not_lt.mpr hx), sampledPoles_eq, ← mul_sub,
    ← Finset.sum_sub_distrib]
  simp only [weighted, node, mul_sub]
  ring

theorem EulerMatch.windowComparison (A : EulerMatch H m) (hj : A.GeometricJets)
    {φ : TestFunction} {N : ℕ} (hw : FitsWindow φ N) :
    Tendsto (fun X => A.data.statistic X φ - sampledPoles H m φ N X) atTop (𝓝 0) := by
  have h := weighted_tendsto hw (fun X v => A.data.jump X v - poleSum H m N X v)
    (A.jump_uniform hj N)
  have hl := h.div_const (2 * Real.pi)
  rw [zero_div] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with X hx
  exact (difference_eq H m A.data φ N X hx).symm

theorem EulerMatch.localComparison (A : EulerMatch H m) (hj : A.GeometricJets) :
    LocalComparison H m A.data :=
  fun j N => A.windowComparison hj (oddTest_fits j N)

theorem EulerMatch.recover (A : EulerMatch H m) (hj : A.GeometricJets) :
    CompactRecovery H m A.data.statistic :=
  (recovery_iff H m kernel_limit A.data).mpr (A.localComparison hj)

/-- Integrate only the atoms on the axis, preserving their orders. -/
def traceTest (φ : TestFunction) (p : ℝ × ℝ) : ℝ := if p.1 = 0 then φ p.2 else 0

theorem trace_integral (H : StripLFamily) (m : H.Object) {φ : TestFunction} {N : ℕ}
    (hw : FitsWindow φ N) :
    Integrable (traceTest φ) (divisor H m) ∧
      (∫ p, traceTest φ p ∂divisor H m) =
        ∑ s ∈ window H m N, (multiplicity H m s : ℝ) * φ s.val.im := by
  classical
  let _ : Countable (Mark H m) := mark_countable H m
  let c : Mark H m → ℝ≥0∞ := fun s => multiplicity H m s
  let x : Mark H m → ℝ × ℝ := fun s => point s.val
  have hc : ∀ s, c s ≠ ∞ := fun _ => ENNReal.natCast_ne_top _
  have hz : ∀ s ∉ window H m N, traceTest φ (x s) = 0 := by
    intro s hs
    by_cases h : (point s.val).1 = 0
    · have ht : (N : ℝ) + 1 < |s.val.im| :=
        lt_of_not_ge (fun hh => hs ((mem_window H m N s).mpr ⟨h, hh⟩))
      simp only [x, traceTest, if_pos h]
      exact hw _ ht
    · exact if_neg h
  have hn : Summable (fun s => (c s).toReal * ‖traceTest φ (x s)‖) := by
    refine summable_of_ne_finset_zero (s := window H m N) fun s hs => ?_
    rw [hz s hs, norm_zero, mul_zero]
  refine ⟨integrable_sum_dirac (x := x) (f := traceTest φ) hc hn, ?_⟩
  refine (integral_sum_dirac (x := x) (f := traceTest φ) hc).trans ?_
  have hzero : ∀ s ∉ window H m N, (c s).toReal • traceTest φ (x s) = 0 := by
    intro s hs
    rw [hz s hs, smul_zero]
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl fun s hs => ?_
  change (multiplicity H m s : ℝ≥0∞).toReal • traceTest φ (point s.val) = _
  rw [traceTest, if_pos ((mem_window H m N s).mp hs).1, ENNReal.toReal_natCast, smul_eq_mul]
  rfl

theorem EulerMatch.trace_limit (A : EulerMatch H m) (hj : A.GeometricJets)
    (φ : TestFunction) :
    Tendsto (fun X => A.data.statistic X φ) atTop (𝓝 (∫ p, traceTest φ p ∂divisor H m)) := by
  obtain ⟨N, hw⟩ := fits_some_window φ
  rw [(trace_integral H m hw).2]
  have hp : Tendsto (sampledPoles H m φ N) atTop
      (𝓝 (∑ s ∈ window H m N, (multiplicity H m s : ℝ) * φ s.val.im)) :=
    tendsto_finsetSum (window H m N) fun s _ =>
      (kernelSum_tendsto φ s.val.im).const_mul (multiplicity H m s : ℝ)
  simpa only [zero_add, sub_add_cancel] using (A.windowComparison hj hw).add hp

def Model.ofJets (C : Completion H m) (A : EulerMatch H m)
    (hd : C.DiskLimit) (hj : A.GeometricJets) : Model H m :=
  ⟨C, A, hd, A.recover hj⟩

end Secondgen.Admission.OddURH.WX05

end
