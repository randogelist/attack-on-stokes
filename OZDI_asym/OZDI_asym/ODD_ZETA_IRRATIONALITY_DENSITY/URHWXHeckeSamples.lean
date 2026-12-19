import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHecke
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup

/-!
# WX-01 / BX-16. Recovery from finite Dirichlet sums

At the N-th sample only the coefficients with 1 ≤ n ≤ N are used.
The comparison concerns fixed sequences and allows arbitrary zeroth
coefficients. Neither the finite sums nor their error bounds require a
value of the infinite L-series at the sampling point.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter
open scoped Topology

namespace FiniteSample

def exponent (N : ℕ) : ℕ := 3 + 2 * N

def value (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ) ^ exponent N

def root (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  ‖value f N‖ ^ ((exponent N : ℝ)⁻¹)

def tolerance (N : ℕ) : ℝ := (((N : ℝ) + 1)⁻¹) ^ exponent N

theorem exponent_pos (N : ℕ) : 0 < exponent N := by
  unfold exponent
  omega

theorem exponent_tendsto : Tendsto exponent atTop atTop := by
  refine tendsto_atTop_mono (f := fun N : ℕ => N) ?_ tendsto_id
  intro N
  unfold exponent
  omega

/-- A fixed summable majorant for the rescaled finite arrays. -/
private theorem majorant {f : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable f s)
    (k : ℕ) : ∃ p : ℕ, Summable (fun n : ℕ => ‖f n‖ * ((k : ℝ) / n) ^ p) := by
  obtain ⟨p, hp⟩ := exists_nat_gt (max s.re 0)
  have hpos : 0 < p := by exact_mod_cast (max_lt_iff.mp hp).2
  have hs : LSeriesSummable f (p : ℂ) :=
    ha.of_re_le_re (by simpa using (max_lt_iff.mp hp).1.le)
  have ht : Summable (LSeries.term f (p : ℂ)) := hs
  refine ⟨p, (ht.norm.mul_left ((k : ℝ) ^ p)).congr ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [zero_pow hpos.ne']
  · rw [LSeries.norm_term_eq, if_neg hn, Complex.natCast_re, Real.rpow_natCast, div_pow]
    ring

private def array (f : ℕ → ℂ) (k N n : ℕ) : ℂ :=
  if n ∈ Finset.Icc 1 N then (k : ℂ) ^ exponent N * (f n / (n : ℂ) ^ exponent N)
  else 0

private theorem norm_array (f : ℕ → ℂ) (k N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    ‖array f k N n‖ = ‖f n‖ * ((k : ℝ) / n) ^ exponent N := by
  rw [array, if_pos hn, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, div_pow]
  ring

private theorem array_limit {f : ℕ → ℂ} {k : ℕ} (hk : 0 < k)
    (hinit : ∀ n : ℕ, 0 < n → n < k → f n = 0) (n : ℕ) :
    Tendsto (fun N => array f k N n) atTop (𝓝 (if n = k then f k else 0)) := by
  by_cases hn : n = 0
  · subst n
    rw [if_neg hk.ne]
    simp [array]
  have hn' := Nat.pos_of_ne_zero hn
  have hin : ∀ᶠ N in atTop, n ∈ Finset.Icc 1 N :=
    (eventually_ge_atTop n).mono fun _ h => Finset.mem_Icc.mpr ⟨hn', h⟩
  rcases lt_trichotomy n k with h | rfl | h
  · simp [array, hinit n hn' h, h.ne]
  · rw [if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hin] with N hN
    rw [array, if_pos hN, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn))]
  · rw [if_neg h.ne', tendsto_zero_iff_norm_tendsto_zero]
    have hr : (k : ℝ) / n < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast h)
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).comp exponent_tendsto
    have hu := ht.const_mul ‖f n‖
    rw [mul_zero] at hu
    exact hu.congr' (hin.mono fun N hN => (norm_array f k N n hN).symm)

/-- The first surviving coefficient is recovered from the triangular
array itself. The cutoff and exponent grow together. -/
theorem first_limit {f : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable f s)
    {k : ℕ} (hk : 0 < k) (hinit : ∀ n : ℕ, 0 < n → n < k → f n = 0) :
    Tendsto (fun N => (k : ℂ) ^ exponent N * value f N) atTop (𝓝 (f k)) := by
  obtain ⟨p, hp⟩ := majorant ha k
  have hbound : ∀ᶠ N in atTop, ∀ n, ‖array f k N n‖ ≤ ‖f n‖ * ((k : ℝ) / n) ^ p := by
    filter_upwards [exponent_tendsto.eventually (eventually_ge_atTop p)] with N hN n
    by_cases hn : n ∈ Finset.Icc 1 N
    · have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
      rw [norm_array f k N n hn]
      rcases lt_or_ge n k with h | h
      · simp [hinit n hpos h]
      · have hr : (k : ℝ) / n ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast h)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hr hN) (norm_nonneg _)
    · rw [array, if_neg hn, norm_zero]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence (f := array f k)
    (g := fun n => if n = k then f k else 0) hp (array_limit hk hinit) hbound
  rw [tsum_ite_eq] at ht
  refine ht.congr fun N => ?_
  have hz : ∀ n ∉ Finset.Icc 1 N, array f k N n = 0 := fun _ hn => if_neg hn
  rw [tsum_eq_sum hz, value, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn => if_pos hn

/-- The root records the reciprocal of the first differing index.
Continuity of real powers is used only at a positive limiting norm. -/
theorem first_root_limit {f : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable f s)
    {k : ℕ} (hk : 0 < k) (hinit : ∀ n : ℕ, 0 < n → n < k → f n = 0)
    (hne : f k ≠ 0) : Tendsto (root f) atTop (𝓝 (1 / (k : ℝ))) := by
  have hx : Tendsto (fun N => ((exponent N : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp exponent_tendsto)
  have ht := (first_limit ha hk hinit).norm.rpow hx (.inl (norm_ne_zero_iff.mpr hne))
  rw [Real.rpow_zero] at ht
  refine (ht.div_const (k : ℝ)).congr fun N => ?_
  unfold root
  rw [norm_mul, norm_pow, Complex.norm_natCast,
    Real.mul_rpow (pow_nonneg (Nat.cast_nonneg k) (exponent N)) (norm_nonneg (value f N)),
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (exponent_pos N).ne', mul_comm,
    mul_div_cancel_right₀ _ (by positivity : (k : ℝ) ≠ 0)]

private theorem positive_limit {f : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable f s)
    (h : ¬ ∀ n : ℕ, n ≠ 0 → f n = 0) :
    ∃ r : ℝ, 0 < r ∧ Tendsto (root f) atTop (𝓝 r) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ f n ≠ 0 := by
    by_contra hn
    apply h
    intro n hne
    by_contra hz
    exact hn ⟨n, Nat.pos_of_ne_zero hne, hz⟩
  let k := Nat.find hex
  have hk : 0 < k ∧ f k ≠ 0 := Nat.find_spec hex
  refine ⟨1 / (k : ℝ), one_div_pos.mpr (by exact_mod_cast hk.1),
    first_root_limit ha hk.1 ?_ hk.2⟩
  intro n hn hnk
  by_contra hz
  exact Nat.find_min hex hnk ⟨hn, hz⟩

theorem value_zero {f : ℕ → ℂ} (h : ∀ n : ℕ, n ≠ 0 → f n = 0) (N : ℕ) :
    value f N = 0 := by
  unfold value
  refine Finset.sum_eq_zero fun n hn => ?_
  have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [h n hpos.ne', zero_div]

theorem liminf_iff {f : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable f s) :
    liminf (root f) atTop = 0 ↔ ∀ n : ℕ, n ≠ 0 → f n = 0 := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨r, hr, ht⟩ := positive_limit ha hn
    exact hr.ne (he.symm.trans ht.liminf_eq)
  · intro h
    have ht : Tendsto (root f) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun N => ?_
      rw [root, value_zero h, norm_zero, Real.zero_rpow
        (inv_ne_zero (Nat.cast_ne_zero.mpr (exponent_pos N).ne'))]
    exact ht.liminf_eq

/-- Equation (35.1) of the revision-5 register, applied to the difference. -/
def Passes (f : ℕ → ℂ) : Prop :=
  ∃ᶠ N : ℕ in atTop, 0 < N ∧ ‖value f N‖ ≤ tolerance N

theorem passes_iff {f : ℕ → ℂ} {s : ℂ} (ha : LSeriesSummable f s) :
    Passes f ↔ ∀ n : ℕ, n ≠ 0 → f n = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨r, hr, ht⟩ := positive_limit ha hn
    have hx : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (f := fun N : ℕ => (N : ℝ))
        (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have he : ∃ᶠ N : ℕ in atTop, root f N ≤ ((N : ℝ) + 1)⁻¹ := by
      unfold Passes at h
      refine h.mono fun N hN => ?_
      unfold root
      have hb := Real.rpow_le_rpow (norm_nonneg _) hN.2
        (by positivity : 0 ≤ (exponent N : ℝ)⁻¹)
      rwa [tolerance, Real.pow_rpow_inv_natCast
        (by positivity : 0 ≤ ((N : ℝ) + 1)⁻¹) (exponent_pos N).ne'] at hb
    exact hr.not_ge (le_of_tendsto_of_tendsto_of_frequently ht (tendsto_inv_atTop_zero.comp hx) he)
  · intro h
    unfold Passes
    refine Eventually.frequently ((eventually_gt_atTop 0).mono fun N hN => ⟨hN, ?_⟩)
    rw [value_zero h, norm_zero, tolerance]
    positivity

/-- Both bounds are required on the same cofinal set of positive indices. -/
theorem passes_of_error {f : ℕ → ℂ} (y : ℕ → ℂ) (e : ℕ → ℝ)
    (h : ∃ᶠ N : ℕ in atTop, 0 < N ∧ ‖y N - value f N‖ ≤ e N ∧
      ‖y N‖ + e N ≤ tolerance N) : Passes f := by
  refine h.mono fun N hN => ⟨hN.1, ?_⟩
  calc
    ‖value f N‖ = ‖y N - (y N - value f N)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖y N‖ + ‖y N - value f N‖ := norm_sub_le _ _
    _ ≤ ‖y N‖ + e N := add_le_add le_rfl hN.2.1
    _ ≤ tolerance N := hN.2.2

end FiniteSample

open LanglandsAssembly TheEndOfRH

/-- Compare the fixed coefficients of a standard function and a Grand
expansion. The convergence points of the two series need not coincide. -/
theorem finite_iff_odd {a b : ℕ → ℂ} {V : ℂ → ℂ}
    (conv : ∃ z, LSeriesSummable a z) (std : StandardSeries V)
    (series : ∀ s : ℂ, 1 < s.re → LSeriesHasSum b s (V s)) :
    FiniteSample.Passes (a - b) ↔ OddMatch a V := by
  obtain ⟨z, hz⟩ := conv
  let x : ℂ := ((max 2 z.re : ℝ) : ℂ)
  have hx : 1 < x.re := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  have ha : LSeriesSummable a x := hz.of_re_le_re (le_max_right _ _)
  have hd := ha.sub (series x hx).LSeriesSummable
  rw [FiniteSample.passes_iff hd]
  constructor
  · intro hn
    have hc : ∀ {n : ℕ}, n ≠ 0 → a n = b n :=
      fun {n} h => sub_eq_zero.mp (hn n h)
    unfold OddMatch
    refine (Eventually.of_forall ?_).frequently
    intro j
    have hr : 1 < (3 + 2 * (j : ℂ)).re := by
      simp
      linarith [Nat.cast_nonneg (α := ℝ) j]
    exact (LSeries_congr hc _).trans (series _ hr).LSeries_eq
  · intro odd
    have hr := std.right ⟨z, hz⟩ odd
    have ev : (fun t : ℝ => LSeries (a - b) (t : ℂ)) =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop x.re] with t ht
      have ht' : 1 < (t : ℂ).re := hx.trans ht
      have ha' : LSeriesSummable a (t : ℂ) := ha.of_re_le_re ht.le
      have he := (ha'.LSeriesHasSum.sub (series _ ht')).LSeries_eq
      rwa [hr _ ht', sub_self] at he
    exact (LSeries_eventually_eq_zero_iff'.mp ev).resolve_right
      (hd.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)).ne

/-- All data, including the two coefficient sequences, precede the test. -/
structure FiniteGammaLift (f : ℂ → ℂ) (D : PoissonLelong.Datum) where
  standard : ℂ → ℂ
  regular : ∃ p : ℂ, p.re = 1 ∧ DifferentiableOn ℂ standard ({p}ᶜ : Set ℂ)
  coeff : ℕ → ℂ
  series : ∀ s : ℂ, 1 < s.re → LSeriesHasSum coeff s (standard s)
  omissions : OmitsFactors f standard
  gamma : GammaData
  shifts : ∀ i, 0 ≤ (gamma.shift i).re
  expansion : GammaExpansion D gamma
  test : FiniteSample.Passes (expansion.coeff - coeff)

def FiniteGammaLift.toGammaLift {f : ℂ → ℂ} {D : PoissonLelong.Datum}
    (M : FiniteGammaLift f D) : GammaLift f D :=
  let std : StandardSeries M.standard := ⟨M.regular, M.coeff, M.series⟩
  ⟨M.standard, std, M.omissions, M.gamma, M.shifts, M.expansion,
    (finite_iff_odd M.expansion.converges std M.series).mp M.test⟩

theorem finite_lift_iff {f : ℂ → ℂ} {D : PoissonLelong.Datum} :
    Nonempty (FiniteGammaLift f D) ↔ Nonempty (GammaLift f D) := by
  constructor
  · rintro ⟨M⟩
    exact ⟨M.toGammaLift⟩
  · rintro ⟨M⟩
    obtain ⟨b, hb⟩ := M.continuation.series
    exact ⟨⟨M.standard, M.continuation.regular, b, hb, M.omissions, M.gamma, M.shifts,
      M.expansion, (finite_iff_odd M.expansion.converges M.continuation hb).mpr M.odd⟩⟩

#print axioms FiniteSample.first_limit
#print axioms FiniteSample.first_root_limit
#print axioms FiniteSample.passes_iff
#print axioms FiniteSample.liminf_iff
#print axioms FiniteSample.passes_of_error
#print axioms finite_iff_odd
#print axioms FiniteGammaLift.toGammaLift
#print axioms finite_lift_iff

end Secondgen.Admission.OddURH.WX01

end
