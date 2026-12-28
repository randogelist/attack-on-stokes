import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Record crossings and the five-halves occupation criterion

On a finite interval let g = 1 + e and F = g' / g². Uniformly bounded functions
with derivative at least g on each prefix give fast records by a maximum argument. At a first subsequent
downcrossing a bound on the second derivative of F produces an interval
of low production. The time integral is expressed by bounded integrals
on compact prefixes, avoiding any convention for divergent real integrals.

The analytic input on high records is the forward smoothing estimate
on a slab of length c / H², with H = g at the record.
-/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology Interval

namespace T3Liouville.Converse

def weight52 (H : ℝ) : ℝ := H ^ 2 * Real.sqrt H

theorem weight52_pos {H : ℝ} (h : 0 < H) : 0 < weight52 H :=
  mul_pos (pow_pos h 2) (Real.sqrt_pos.mpr h)

theorem weight52_sq {H : ℝ} (h : 0 ≤ H) : weight52 H ^ 2 = H ^ 5 := by
  rw [weight52, mul_pow, Real.sq_sqrt h]
  ring

def IsRecord (g : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) t, g r ≤ g t

def PositiveTail (T : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ a ∈ Ico (0 : ℝ) T, ∀ t ∈ Ico a T, δ ≤ F t

/-- The window includes negative production. Its duration is measured
using the height at the starting point. -/
def SlowWindow (T : ℝ) (g F : ℝ → ℝ) (δ c τ : ℝ) : Prop :=
  τ ∈ Ioo (0 : ℝ) T ∧ IsRecord g τ ∧ τ + c / weight52 (g τ) < T ∧
    ∀ t ∈ Icc τ (τ + c / weight52 (g τ)),
      g τ / 2 ≤ g t ∧ g t ≤ 2 * g τ ∧ F t ≤ δ

/-- An upper derivative majorant may be taken from a different Galerkin
projection on each compact interval. Its value bound is uniform. -/
structure RecordCore (T : ℝ) (g F : ℝ → ℝ) : Prop where
  time_pos : 0 < T
  g_one : ∀ t ∈ Ico (0 : ℝ) T, 1 ≤ g t
  g_cont : ContinuousOn g (Ico 0 T)
  F_cont : ContinuousOn F (Ico 0 T)
  g_deriv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt g (F t * g t ^ 2) t
  unbounded : ∀ M : ℝ, ∃ t ∈ Ico (0 : ℝ) T, M < g t
  budget : ∃ B : ℝ, ∀ t ∈ Ico (0 : ℝ) T, ∃ J : ℝ → ℝ,
    ContinuousOn J (Icc 0 t) ∧
    (∀ s ∈ Ioc (0 : ℝ) t, ∃ d : ℝ, HasDerivAt J d s ∧ g s ≤ d) ∧
    ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ J s ∧ J s ≤ B

variable {T : ℝ} {g F : ℝ → ℝ}

private theorem profile_pos (P : RecordCore T g F) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) :
    0 < g t :=
  zero_lt_one.trans_le (P.g_one t ht)

private theorem left_min_rate {f : ℝ → ℝ} {a x d : ℝ} (ha : a < x)
    (hd : HasDerivAt f d x) (hmin : ∀ y ∈ Ioo a x, f x ≤ f y) :
    d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Ioo_mem_nhdsLT ha] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hmin y hy))
    (sub_nonpos.mpr hy.2.le)

theorem increasing_on_segment {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc ?_ ?_
  · rw [interior_Icc]
    intro t ht
    obtain ⟨_, h, _⟩ := hd t ht
    exact h.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨_, h, hn⟩ := hd t ht
    rw [h.deriv]
    exact hn

/-- A maximum of log g - (b+1) J over a long enough compact prefix
is simultaneously a new high record and a point of fast growth.
This avoids differentiating the running maximum. -/
theorem fast_record (P : RecordCore T g F) {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) T)
    (hb : 0 < b) (H : ℝ) :
    ∃ s ∈ Ioo a T, H ≤ g s ∧ IsRecord g s ∧ b < F s := by
  obtain ⟨B, hbudget⟩ := P.budget
  have hI : Icc (0 : ℝ) a ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt ha.2⟩
  obtain ⟨z, hz, hzmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.1) (P.g_cont.mono hI)
  let L := max H (g z)
  have hL : 0 < L := (profile_pos P (hI hz)).trans_le (le_max_right _ _)
  let k := b + 1
  have hk : 0 < k := add_pos hb one_pos
  obtain ⟨t, ht, htlarge⟩ := P.unbounded (Real.exp (Real.log L + k * B))
  obtain ⟨J, hJ, hJd, hJB⟩ := hbudget t ht
  let f : ℝ → ℝ := fun s => Real.log (g s) - k * J s
  have hlarge : Real.log L < f t := by
    have hu := (Real.lt_log_iff_exp_lt (profile_pos P ht)).mpr htlarge
    have hm := mul_le_mul_of_nonneg_left (hJB t (right_mem_Icc.mpr ht.1)).2 hk.le
    dsimp only [f]
    linarith only [hu, hm]
  have hsub : Icc (0 : ℝ) t ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt ht.2⟩
  have hc : ContinuousOn f (Icc 0 t) :=
    ((P.g_cont.mono hsub).log (fun _ hx => (profile_pos P (hsub hx)).ne')).sub
      (continuousOn_const.mul hJ)
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) hc
  have hsT := hsub hs
  have hgs := profile_pos P hsT
  have hLs : L < g s := by
    apply (Real.log_lt_log_iff hL hgs).mp
    have hj := mul_nonneg hk.le (hJB s hs).1
    have hh : Real.log L < f s := hlarge.trans_le (hsmax (right_mem_Icc.mpr ht.1))
    dsimp only [f] at hh
    linarith only [hh, hj]
  have has : a < s := by
    by_contra hsa
    have hz' : g s ≤ g z := hzmax ⟨hs.1, le_of_not_gt hsa⟩
    exact (not_le_of_gt hLs) (hz'.trans (le_max_right _ _))
  have hs0 : 0 < s := ha.1.trans_lt has
  have hs' : s ∈ Ioo (0 : ℝ) T := ⟨hs0, hsT.2⟩
  refine ⟨s, ⟨has, hsT.2⟩, (le_max_left H (g z)).trans hLs.le, ?_, ?_⟩
  · have hm : MonotoneOn J (Icc 0 t) := by
      apply increasing_on_segment hJ
      intro r hr
      have hr' : r ∈ Ioo (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
      obtain ⟨d, hd, hgd⟩ := hJd r ⟨hr.1, hr.2.le⟩
      exact ⟨d, hd, (profile_pos P ⟨hr.1.le, hr'.2⟩).le.trans hgd⟩
    intro r hr
    have hrt : r ∈ Icc (0 : ℝ) t := ⟨hr.1, hr.2.trans hs.2⟩
    apply (Real.log_le_log_iff (profile_pos P (hsub hrt)) hgs).mp
    have hmr := mul_le_mul_of_nonneg_left (hm hrt hs hr.2) hk.le
    have hfr : f r ≤ f s := hsmax hrt
    dsimp only [f] at hfr
    linarith only [hmr, hfr]
  · obtain ⟨d, hd, hgd⟩ := hJd s ⟨hs0, hs.2⟩
    have hf : HasDerivAt f (F s * g s - k * d) s := by
      have h := ((P.g_deriv s hs').log hgs.ne').sub (hd.const_mul k)
      have hcancel : F s * g s ^ 2 / g s = F s * g s := by
        rw [sq, ← mul_assoc, mul_div_cancel_right₀ _ hgs.ne']
      rw [hcancel] at h
      exact h
    have hn : 0 ≤ F s * g s - k * d := by
      apply neg_nonpos.mp
      apply left_min_rate hs0 hf.neg
      intro r hr
      exact neg_le_neg (hsmax ⟨hr.1.le, hr.2.le.trans hs.2⟩)
    have hks : k ≤ F s := by
      apply le_of_not_gt
      intro hlt
      have hbad := (mul_lt_mul_of_pos_right hlt hgs).trans_le
        (mul_le_mul_of_nonneg_left hgd hk.le)
      exact (not_lt_of_ge hn) (sub_neg.mpr hbad)
    exact (show b < k from lt_add_of_pos_right _ one_pos).trans_le hks

/-- The first hit of δ after a fast record is still a record. The
values on the open interval before this first hit are no smaller. -/
theorem first_record_drop (P : RecordCore T g F) {s t δ : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) T) (hr : IsRecord g s) (hδ : 0 < δ)
    (hfast : δ < F s) (hst : s ≤ t) (ht : t < T) (hlow : F t ≤ δ) :
    ∃ τ ∈ Ioc s t, IsRecord g τ ∧ g s ≤ g τ ∧ F τ = δ ∧ ∀ r ∈ Ioo s τ, F τ ≤ F r := by
  let S := Icc s t ∩ F ⁻¹' Iic δ
  have hsub : Icc s t ⊆ Ico (0 : ℝ) T :=
    fun _ hx => ⟨hs.1.le.trans hx.1, hx.2.trans_lt ht⟩
  have hclosed : IsClosed S :=
    (P.F_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcomp : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hclosed (show S ⊆ Icc s t from fun _ hx => hx.1)
  have htS : t ∈ S := ⟨⟨hst, le_rfl⟩, hlow⟩
  obtain ⟨τ, hτ, hmin⟩ := hcomp.exists_isMinOn ⟨t, htS⟩ continuousOn_id
  have hτt : τ ≤ t := hτ.1.2
  have hτlow : F τ ≤ δ := hτ.2
  have hsτ : s < τ := by
    refine lt_of_le_of_ne hτ.1.1 ?_
    intro he
    rw [← he] at hτlow
    exact (not_le_of_gt hfast) hτlow
  have hτT : τ ∈ Ioo (0 : ℝ) T := ⟨hs.1.trans hsτ, hτt.trans_lt ht⟩
  have hsub' : Icc s τ ⊆ Ico (0 : ℝ) T :=
    fun _ hx => ⟨hs.1.le.trans hx.1, hx.2.trans_lt hτT.2⟩
  have hbefore : ∀ r ∈ Ioo s τ, δ < F r := by
    intro r hr
    apply lt_of_not_ge
    intro hh
    have hrS : r ∈ S := ⟨⟨hr.1.le, hr.2.le.trans hτt⟩, hh⟩
    have hle : τ ≤ r := hmin hrS
    exact (not_le_of_gt hr.2) hle
  have heq : F τ = δ := by
    obtain ⟨r, hr, hδr⟩ := intermediate_value_Icc' hsτ.le (P.F_cont.mono hsub')
      (show δ ∈ Icc (F τ) (F s) from ⟨hτlow, hfast.le⟩)
    have hrS : r ∈ S := ⟨⟨hr.1, hr.2.trans hτt⟩, hδr.le⟩
    have hle : τ ≤ r := hmin hrS
    rw [le_antisymm hle hr.2]
    exact hδr
  have hm : MonotoneOn g (Icc s τ) := by
    apply increasing_on_segment (P.g_cont.mono hsub')
    intro r hr'
    have hrt : r ∈ Ioo (0 : ℝ) T := ⟨hs.1.trans hr'.1, hr'.2.trans hτT.2⟩
    exact ⟨_, P.g_deriv r hrt, mul_nonneg (hδ.trans (hbefore r hr')).le (sq_nonneg _)⟩
  have hinc : g s ≤ g τ := hm (left_mem_Icc.mpr hsτ.le) (right_mem_Icc.mpr hsτ.le) hsτ.le
  refine ⟨τ, ⟨hsτ, hτt⟩, ?_, hinc, heq, ?_⟩
  · intro r hr'
    rcases le_total r s with h | h
    · exact (hr r ⟨hr'.1, h⟩).trans hinc
    · exact hm ⟨h, hr'.2⟩ (right_mem_Icc.mpr hsτ.le) hr'.2
  · intro r hr'
    exact hτlow.trans (hbefore r hr').le


/-- Missing one positive value at high records suffices. No uniform
margin or estimate on the second derivative is part of this test. -/
def MissingValue (T : ℝ) (g F : ℝ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℝ, ∀ t ∈ Ioo (0 : ℝ) T,
    IsRecord g t → H ≤ g t → F t ≠ δ

theorem positiveTail_iff_missing (P : RecordCore T g F) :
    PositiveTail T F ↔ MissingValue T g F := by
  constructor
  · rintro ⟨m, hm, a, ha, htail⟩
    have hsub : Icc (0 : ℝ) a ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt ha.2⟩
    obtain ⟨s, _, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.1) (P.g_cont.mono hsub)
    refine ⟨m / 2, half_pos hm, g s + 1, ?_⟩
    intro t ht _ hhi heq
    rcases le_or_gt t a with h | h
    · have hsmall : g t ≤ g s := hmax ⟨ht.1.le, h⟩
      linarith only [hsmall, hhi]
    · have hh := htail t ⟨h.le, ht.2⟩
      exact not_lt_of_ge hh (heq.trans_lt (half_lt_self hm))
  · rintro ⟨δ, hδ, H, homit⟩
    obtain ⟨s, hs, hhigh, hr, hfast⟩ := fast_record P ⟨le_rfl, P.time_pos⟩ hδ H
    refine ⟨δ, hδ, s, ⟨hs.1.le, hs.2⟩, ?_⟩
    intro t ht
    apply le_of_not_gt
    intro hlt
    obtain ⟨τ, hτ, hrec, hinc, hval, _⟩ :=
      first_record_drop P hs hr hδ hfast ht.1 ht.2 hlt.le
    exact homit τ ⟨hs.1.trans hτ.1, hτ.2.trans_lt ht.2⟩ hrec (hhigh.trans hinc) hval

structure RecordProfile (T : ℝ) (g F : ℝ → ℝ) : Prop extends RecordCore T g F where
  F_diff : ∀ t ∈ Ioo (0 : ℝ) T, DifferentiableAt ℝ F t
  smoothing : ∃ H₀ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ τ ∈ Ioo (0 : ℝ) T, IsRecord g τ → H₀ ≤ g τ →
      τ + c / g τ ^ 2 < T ∧
      ∀ t ∈ Icc τ (τ + c / g τ ^ 2),
        g τ / 2 ≤ g t ∧ g t ≤ 2 * g τ ∧
        DifferentiableAt ℝ (deriv F) t ∧ |deriv (deriv F) t| ≤ K * g τ ^ 5

private theorem first_order_upper {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hle : ∀ x ∈ Icc a b, deriv f x ≤ C) :
    f b - f a ≤ C * (b - a) := by
  rcases hab.eq_or_lt with he | h
  · simp [he]
  have hc : ContinuousOn f (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo a b) :=
    fun x hx => (hd x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt
  obtain ⟨x, hx, heq⟩ := exists_deriv_eq_slope f h hc hdiff
  apply (div_le_iff₀ (sub_pos.mpr h)).mp
  rw [← heq]
  exact hle x ⟨hx.1.le, hx.2.le⟩

/-- Two applications of the mean value theorem give a quadratic upper
bound. The coefficient need not be the optimal Taylor constant. -/
theorem quadratic_upper {f : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hstart : deriv f a ≤ 0)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hd₂ : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv f) x)
    (hle : ∀ x ∈ Icc a b, deriv (deriv f) x ≤ K) :
    f b - f a ≤ K * (b - a) ^ 2 := by
  have hlin : ∀ x ∈ Icc a b, deriv f x ≤ K * (b - a) := by
    intro x hx
    have hsub : Icc a x ⊆ Icc a b := fun _ hy => ⟨hy.1, hy.2.trans hx.2⟩
    have h₁ := first_order_upper (f := deriv f) hx.1
      (fun y hy => hd₂ y (hsub hy)) (fun y hy => hle y (hsub hy))
    have h₂ := mul_le_mul_of_nonneg_left (show x - a ≤ b - a by linarith only [hx.2]) hK
    linarith only [h₁, h₂, hstart]
  rw [sq, ← mul_assoc]
  exact first_order_upper hab hd hlin

private theorem duration_le {H c ρ : ℝ} (hH : 1 ≤ H) (hρ : 0 < ρ) (hrc : ρ ≤ c) :
    ρ / weight52 H ≤ c / H ^ 2 := by
  have hs : 1 ≤ Real.sqrt H := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hH
  have hsq : 0 < H ^ 2 := pow_pos (zero_lt_one.trans_le hH) 2
  have hle : H ^ 2 ≤ weight52 H := le_mul_of_one_le_right hsq.le hs
  exact (div_le_div_of_nonneg_left hρ.le hsq hle).trans
    (div_le_div_of_nonneg_right hrc hsq.le)

private theorem time_square_cancel {H : ℝ} (hH : 0 < H) (K ρ : ℝ) :
    K * H ^ 5 * (ρ / weight52 H) ^ 2 = K * ρ ^ 2 := by
  calc
    _ = K * ((ρ / weight52 H) ^ 2 * weight52 H ^ 2) := by
      rw [weight52_sq hH.le]
      ring
    _ = K * ρ ^ 2 := by rw [← mul_pow, div_mul_cancel₀ _ (weight52_pos hH).ne']

/-- At every sufficiently high downward contact with δ/2 the whole
forward window of length ρ/H^(5/2) lies in the sublevel F ≤ δ. -/
theorem slow_window_at_drop (P : RecordProfile T g F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H₀ ρ : ℝ, 0 < ρ ∧ ∀ τ ∈ Ioo (0 : ℝ) T, IsRecord g τ → H₀ ≤ g τ →
      F τ = δ / 2 → deriv F τ ≤ 0 → SlowWindow T g F δ ρ τ := by
  obtain ⟨H₀, c, K, hc, hK, hslab⟩ := P.smoothing
  let ρ := min c (Real.sqrt ((δ / 2) / K))
  have hρ : 0 < ρ := lt_min hc (Real.sqrt_pos.mpr (div_pos (half_pos hδ) hK))
  have hbudget : K * ρ ^ 2 ≤ δ / 2 := by
    have hu : ρ ≤ Real.sqrt ((δ / 2) / K) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hρ.le hu 2
    rw [Real.sq_sqrt (div_pos (half_pos hδ) hK).le] at hsq
    rw [mul_comm K]
    exact (le_div_iff₀ hK).mp hsq
  refine ⟨H₀, ρ, hρ, ?_⟩
  intro τ hτ hrec hhigh hval hdown
  obtain ⟨hend, hcontrol⟩ := hslab τ hτ hrec hhigh
  have hτ' : τ ∈ Ico (0 : ℝ) T := ⟨hτ.1.le, hτ.2⟩
  have hpos := profile_pos P.toRecordCore hτ'
  have hle : τ + ρ / weight52 (g τ) ≤ τ + c / g τ ^ 2 :=
    add_le_add le_rfl (duration_le (P.g_one τ hτ') hρ (min_le_left _ _))
  refine ⟨hτ, hrec, hle.trans_lt hend, ?_⟩
  intro t ht
  have hsub : Icc τ t ⊆ Icc τ (τ + c / g τ ^ 2) :=
    fun _ hx => ⟨hx.1, hx.2.trans (ht.2.trans hle)⟩
  have hgt := hcontrol t ⟨ht.1, ht.2.trans hle⟩
  refine ⟨hgt.1, hgt.2.1, ?_⟩
  have hk : 0 ≤ K * g τ ^ 5 := mul_nonneg hK.le (pow_nonneg hpos.le _)
  have hquad := quadratic_upper (f := F) ht.1 hk hdown
    (fun x hx => P.F_diff x ⟨hτ.1.trans_le hx.1, (hsub hx).2.trans_lt hend⟩)
    (fun x hx => (hcontrol x (hsub hx)).2.2.1)
    (fun x hx => (le_abs_self _).trans (hcontrol x (hsub hx)).2.2.2)
  have htime : t - τ ≤ ρ / weight52 (g τ) := by linarith only [ht.2]
  have hupper := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr ht.1) htime 2) hk
  rw [time_square_cancel hpos K ρ] at hupper
  linarith only [hquad, hupper, hbudget, hval]

/-- Failure of a positive terminal margin yields arbitrarily late and
arbitrarily high slow windows with one common positive duration factor. -/
theorem late_slow_windows (P : RecordProfile T g F) (hbad : ¬ PositiveTail T F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ Ico (0 : ℝ) T, ∀ H : ℝ,
      ∃ τ ∈ Ioo a T, H ≤ g τ ∧ SlowWindow T g F δ ρ τ := by
  obtain ⟨H₀, ρ, hρ, hdrop⟩ := slow_window_at_drop P hδ
  refine ⟨ρ, hρ, ?_⟩
  intro a ha H
  obtain ⟨s, hs, hhigh, hr, hfast⟩ := fast_record P.toRecordCore ha hδ (max H H₀)
  have hs' : s ∈ Ioo (0 : ℝ) T := ⟨ha.1.trans_lt hs.1, hs.2⟩
  have hex : ∃ t ∈ Ico s T, F t < δ / 2 := by
    by_contra hn
    apply hbad
    refine ⟨δ / 2, half_pos hδ, s, ⟨hs'.1.le, hs.2⟩, ?_⟩
    intro t ht
    exact le_of_not_gt (fun h => hn ⟨t, ht, h⟩)
  obtain ⟨t, ht, hlow⟩ := hex
  obtain ⟨τ, hτ, hrec, hinc, hval, hdown⟩ := first_record_drop P.toRecordCore hs' hr
    (half_pos hδ) ((half_lt_self hδ).trans hfast) ht.1 ht.2 hlow.le
  have hτT := hτ.2.trans_lt ht.2
  have hdown' := left_min_rate hτ.1 (P.F_diff τ ⟨hs'.1.trans hτ.1, hτT⟩).hasDerivAt hdown
  have hhigh' := hhigh.trans hinc
  exact ⟨τ, ⟨hs.1.trans hτ.1, hτT⟩, (le_max_left _ _).trans hhigh',
    hdrop τ ⟨hs'.1.trans hτ.1, hτT⟩ hrec ((le_max_right _ _).trans hhigh') hval hdown'⟩

theorem positiveTail_iff_no_windows (P : RecordProfile T g F) :
    PositiveTail T F ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ →
      ∃ a ∈ Ico (0 : ℝ) T, ∀ τ ∈ Ioo a T, ¬ SlowWindow T g F δ ρ τ := by
  constructor
  · rintro ⟨m, hm, a, ha, htail⟩
    refine ⟨m / 2, half_pos hm, ?_⟩
    intro ρ hρ
    refine ⟨a, ha, ?_⟩
    intro τ hτ hw
    have hp := weight52_pos (profile_pos P.toRecordCore ⟨hw.1.1.le, hw.1.2⟩)
    have hle : τ ≤ τ + ρ / weight52 (g τ) := le_add_of_nonneg_right (div_pos hρ hp).le
    have hsmall := (hw.2.2.2 τ ⟨le_rfl, hle⟩).2.2
    exact (not_le_of_gt (half_lt_self hm)) ((htail τ ⟨hτ.1.le, hτ.2⟩).trans hsmall)
  · rintro ⟨δ, hδ, hno⟩
    by_contra hbad
    obtain ⟨ρ, hρ, hw⟩ := late_slow_windows P hbad hδ
    obtain ⟨a, ha, hn⟩ := hno ρ hρ
    obtain ⟨τ, hτ, _, hwin⟩ := hw a ha 0
    exact hn τ hτ hwin

/-- The exclusion threshold can also be stated entirely in terms of height. -/
theorem positiveTail_iff_no_high_windows (P : RecordProfile T g F) :
    PositiveTail T F ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ →
      ∃ H : ℝ, ∀ τ : ℝ, H ≤ g τ → ¬ SlowWindow T g F δ ρ τ := by
  constructor
  · intro ht
    obtain ⟨δ, hδ, hno⟩ := (positiveTail_iff_no_windows P).mp ht
    refine ⟨δ, hδ, ?_⟩
    intro ρ hρ
    obtain ⟨a, ha, hn⟩ := hno ρ hρ
    have hsub : Icc (0 : ℝ) a ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt ha.2⟩
    obtain ⟨s, _, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.1) (P.g_cont.mono hsub)
    refine ⟨g s + 1, ?_⟩
    intro τ hhigh hw
    rcases le_or_gt τ a with h | h
    · have hsmall : g τ ≤ g s := hmax ⟨hw.1.1.le, h⟩
      linarith only [hsmall, hhigh]
    · exact hn τ ⟨h, hw.1.2⟩ hw
  · rintro ⟨δ, hδ, hno⟩
    by_contra hbad
    obtain ⟨ρ, hρ, hw⟩ := late_slow_windows P hbad hδ
    obtain ⟨H, hn⟩ := hno ρ hρ
    obtain ⟨τ, _, hhigh, hwin⟩ := hw 0 ⟨le_rfl, P.time_pos⟩ H
    exact hn τ hhigh hwin

/-- The continuous piecewise linear cutoff from (1). -/
def slowGate (δ z : ℝ) : ℝ := max 0 (min 1 ((2 * δ - z) / δ))

theorem slowGate_continuous (δ : ℝ) : Continuous (slowGate δ) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const δ))

theorem slowGate_nonneg (δ z : ℝ) : 0 ≤ slowGate δ z := le_max_left _ _

theorem slowGate_one {δ z : ℝ} (hδ : 0 < δ) (hz : z ≤ δ) : slowGate δ z = 1 := by
  have h : 1 ≤ (2 * δ - z) / δ := (le_div_iff₀ hδ).mpr (by linarith only [hz])
  rw [slowGate, min_eq_left h, max_eq_right zero_le_one]

theorem slowGate_zero {δ z : ℝ} (hδ : 0 < δ) (hz : 2 * δ ≤ z) : slowGate δ z = 0 := by
  have h : (2 * δ - z) / δ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) hδ.le
  exact max_eq_left ((min_le_right _ _).trans h)

def occupationDensity (g F : ℝ → ℝ) (δ t : ℝ) : ℝ :=
  weight52 (g t) * slowGate δ (F t)

def prefixCost (f : ℝ → ℝ) (b : ℝ) : ℝ := ∫ t in (0 : ℝ)..b, f t

theorem occupationDensity_continuousOn (P : RecordProfile T g F) (δ : ℝ) :
    ContinuousOn (occupationDensity g F δ) (Ico 0 T) :=
  ((P.g_cont.pow 2).mul P.g_cont.sqrt).mul
    ((slowGate_continuous δ).comp_continuousOn P.F_cont)

theorem occupationDensity_nonneg (P : RecordProfile T g F) (δ : ℝ) :
    ∀ t ∈ Ico (0 : ℝ) T, 0 ≤ occupationDensity g F δ t :=
  fun _ ht => mul_nonneg (weight52_pos (profile_pos P.toRecordCore ht)).le (slowGate_nonneg _ _)

private theorem bill_split {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    prefixCost f a + (∫ t in a..b, f t) = prefixCost f b := by
  have h₁ : Icc (0 : ℝ) a ⊆ Ico 0 T := fun _ h => ⟨h.1, h.2.trans_lt (hab.trans_lt hb)⟩
  have h₂ : Icc a b ⊆ Ico (0 : ℝ) T := fun _ h => ⟨ha.trans h.1, h.2.trans_lt hb⟩
  exact intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono h₁).intervalIntegrable_of_Icc ha)
    ((hc.mono h₂).intervalIntegrable_of_Icc hab)

private theorem bill_mono {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Ico 0 T))
    (hf : ∀ t ∈ Ico (0 : ℝ) T, 0 ≤ f t) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
    prefixCost f a ≤ prefixCost f b := by
  have hn : 0 ≤ ∫ t in a..b, f t := intervalIntegral.integral_nonneg hab
    (fun t ht => hf t ⟨ha.trans ht.1, ht.2.trans_lt hb⟩)
  exact (le_add_of_nonneg_right hn).trans_eq (bill_split hc ha hab hb)

private theorem weight_half {H z : ℝ} (hH : 0 < H) (hz : H / 2 ≤ z) :
    weight52 H / 8 ≤ weight52 z := by
  have hz0 : 0 ≤ z := (half_pos hH).le.trans hz
  have hsq := pow_le_pow_left₀ hH.le (by linarith only [hz] : H ≤ 2 * z) 2
  have hsqrt : Real.sqrt H ≤ 2 * Real.sqrt z := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ 2 * Real.sqrt z)).mpr
    rw [mul_pow, Real.sq_sqrt hz0]
    linarith only [hz, hz0]
  have hs := mul_le_mul hsq hsqrt (Real.sqrt_nonneg _) (sq_nonneg _)
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8)).mpr
  apply hs.trans_eq
  unfold weight52
  ring

/-- Every such window pays a uniform amount, independent of its height. -/
theorem slow_window_cost (P : RecordProfile T g F) {δ ρ τ : ℝ} (hδ : 0 < δ)
    (hρ : 0 < ρ) (hw : SlowWindow T g F δ ρ τ) :
    prefixCost (occupationDensity g F δ) τ + ρ / 8 ≤
      prefixCost (occupationDensity g F δ) (τ + ρ / weight52 (g τ)) := by
  let b := τ + ρ / weight52 (g τ)
  have hc := occupationDensity_continuousOn P δ
  have hg := profile_pos P.toRecordCore ⟨hw.1.1.le, hw.1.2⟩
  have hp := weight52_pos hg
  have htb : τ ≤ b := le_add_of_nonneg_right (div_pos hρ hp).le
  have hb : b < T := hw.2.2.1
  have hsub : Icc τ b ⊆ Ico (0 : ℝ) T :=
    fun _ h => ⟨hw.1.1.le.trans h.1, h.2.trans_lt hb⟩
  have hlow : (∫ _t in τ..b, weight52 (g τ) / 8) ≤
      ∫ t in τ..b, occupationDensity g F δ t := by
    apply intervalIntegral.integral_mono_on htb intervalIntegrable_const
      ((hc.mono hsub).intervalIntegrable_of_Icc htb)
    intro x hx
    have hwx := hw.2.2.2 x hx
    rw [occupationDensity, slowGate_one hδ hwx.2.2, mul_one]
    exact weight_half hg hwx.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have heq : (b - τ) * (weight52 (g τ) / 8) = ρ / 8 := by
    dsimp only [b]
    rw [add_sub_cancel_left, ← mul_div_assoc, div_mul_cancel₀ _ hp.ne']
  rw [heq] at hlow
  exact (add_le_add le_rfl hlow).trans_eq (bill_split hc hw.1.1.le htb hb)

/-- The finite-time criterion (14), with finiteness expressed as boundedness
of all compact prefix integrals. A near-maximal prefix leaves less than
the cost of even one subsequent slow window. -/
theorem positiveTail_iff_bounded_cost (P : RecordProfile T g F) :
    PositiveTail T F ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, ∀ b ∈ Ico (0 : ℝ) T,
      prefixCost (occupationDensity g F δ) b ≤ B := by
  constructor
  · rintro ⟨m, hm, a, ha, htail⟩
    let δ := m / 2
    have hδ : 0 < δ := half_pos hm
    let f := occupationDensity g F δ
    have hc := occupationDensity_continuousOn P δ
    refine ⟨δ, hδ, prefixCost f a, ?_⟩
    intro b hb
    rcases le_total b a with hba | hab
    · exact bill_mono hc (occupationDensity_nonneg P δ) hb.1 hba ha.2
    have hz : (∫ t in a..b, f t) = 0 := by
      have hzero : EqOn f (fun _ => (0 : ℝ)) (uIcc a b) := by
        rw [uIcc_of_le hab]
        intro t ht
        have hprod := htail t ⟨ht.1, ht.2.trans_lt hb.2⟩
        have hlarge : 2 * δ ≤ F t := by
          dsimp only [δ]
          linarith only [hprod]
        change occupationDensity g F δ t = 0
        rw [occupationDensity, slowGate_zero hδ hlarge, mul_zero]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    have hs := bill_split (f := f) hc ha.1 hab hb.2
    rw [hz, add_zero] at hs
    exact hs.symm.le
  · rintro ⟨δ, hδ, B, hB⟩
    by_contra hbad
    obtain ⟨ρ, hρ, hw⟩ := late_slow_windows P hbad hδ
    let f := occupationDensity g F δ
    let S : Set ℝ := prefixCost f '' Ico (0 : ℝ) T
    have hnon : S.Nonempty := ⟨_, 0, ⟨le_rfl, P.time_pos⟩, rfl⟩
    have hbd : BddAbove S := by
      refine ⟨B, ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      exact hB b hb
    have hlt : sSup S - ρ / 8 < sSup S := sub_lt_self _ (by positivity)
    obtain ⟨_, ⟨a, ha, rfl⟩, hnear⟩ := exists_lt_of_lt_csSup hnon hlt
    obtain ⟨τ, hτ, _, hwin⟩ := hw a ha 0
    have hmon := bill_mono (occupationDensity_continuousOn P δ)
      (occupationDensity_nonneg P δ) ha.1 hτ.1.le hτ.2
    have hlow := slow_window_cost P hδ hρ hwin
    have hp := weight52_pos (profile_pos P.toRecordCore ⟨hwin.1.1.le, hwin.1.2⟩)
    have hleft := add_nonneg hwin.1.1.le (div_pos hρ hp).le
    have hup : prefixCost f (τ + ρ / weight52 (g τ)) ≤ sSup S :=
      le_csSup hbd ⟨_, ⟨hleft, hwin.2.2.1⟩, rfl⟩
    change sSup S - ρ / 8 < prefixCost (occupationDensity g F δ) a at hnear
    change prefixCost (occupationDensity g F δ) (τ + ρ / weight52 (g τ)) ≤ sSup S at hup
    linarith only [hnear, hmon, hlow, hup]

end T3Liouville.Converse
end
