/- Modified for KTheta6N. Local import names are scoped to this package. See NOTICE.md. -/
import KTheta6N.Spine.KTHETA_WEIGHT5_REPRODUCIBLE_CLOSURE

/-!
High-prime transfer for the compact (8,1,5,6) determinant.
The PNT below is a named theorem parameter, and the determinant-local
valuation inequalities are not asserted here. The rational area is the
one kernel-audited in FIX9.

The Abel-summation and integral estimates below are adapted from
mo271/Zeta5, Apery/PrimeSum.lean, revision
7fe736760f4b96bfdb4334b68e3b3124ecbe10b0. Only the classical PNT,
not an irrationality result, is required by those estimates.
-/

namespace KTheta.Stage2High

open Finset Filter Topology MeasureTheory Set Real Asymptotics
open scoped BigOperators

noncomputable section

abbrev ThetaPNT : Prop := Chebyshev.theta ~[atTop] id

def cPrime (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

lemma theta_eq_sum_cPrime (t : ℝ) :
    Chebyshev.theta t = ∑ k ∈ Icc 0 ⌊t⌋₊, cPrime k := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

def wsum (a b : ℝ) : ℝ := ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (k : ℝ) * cPrime k

/-- Abel summation for the weighted prime sum. -/
lemma wsum_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    wsum a b = b * Chebyshev.theta b - a * Chebyshev.theta a -
      ∫ t in Ioc a b, Chebyshev.theta t := by
  unfold wsum
  have hd : deriv (fun t : ℝ => t) = fun _ => 1 := by funext t; simp
  have h := sum_mul_eq_sub_sub_integral_mul cPrime (f := fun t : ℝ => t) ha hab
    (fun t _ => differentiableAt_id) (by
      rw [hd]; exact integrableOn_const measure_Icc_lt_top.ne)
  simp only [hd, one_mul] at h
  rw [h, ← theta_eq_sum_cPrime, ← theta_eq_sum_cPrime]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  exact (theta_eq_sum_cPrime t).symm

/-- The prime number theorem in `ε`-form: `|θ(y) - y| ≤ ε y` for all large `y`. -/
lemma theta_eventually_close (pnt : ThetaPNT) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, |Chebyshev.theta y - y| ≤ ε * y := by
  have h : Chebyshev.theta ~[atTop] id := pnt
  rw [IsEquivalent, IsLittleO] at h
  have h2 := h hε
  rw [IsBigOWith] at h2
  filter_upwards [h2, eventually_ge_atTop 0] with y hy hy0
  simp only [Pi.sub_apply, id, Real.norm_eq_abs, abs_of_nonneg hy0] at hy
  exact hy

/-- `∫_a^b θ` is close to `(b² - a²)/2` when `θ` is close to the identity on `[a, b]`. -/
lemma integral_theta_bounds {a b ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ y ∈ Icc a b, |Chebyshev.theta y - y| ≤ ε * y) :
    |(∫ t in Ioc a b, Chebyshev.theta t) - (b ^ 2 - a ^ 2) / 2| ≤ ε * (b ^ 2 - a ^ 2) / 2 := by
  have hint : IntegrableOn Chebyshev.theta (Ioc a b) :=
    (Chebyshev.theta_mono.intervalIntegrable (μ := volume) (a := a) (b := b)).1
  have hsub : IntegrableOn (fun t : ℝ => t) (Ioc a b) :=
    (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hid : ∫ t in Ioc a b, t = (b ^ 2 - a ^ 2) / 2 := by
    rw [← intervalIntegral.integral_of_le hab, integral_id]
  have hε : IntegrableOn (fun t : ℝ => ε * t) (Ioc a b) := hsub.const_mul ε
  calc |(∫ t in Ioc a b, Chebyshev.theta t) - (b ^ 2 - a ^ 2) / 2|
      = ‖∫ t in Ioc a b, (Chebyshev.theta t - t)‖ := by
        rw [← hid, ← integral_sub hint hsub, Real.norm_eq_abs]
    _ ≤ ∫ t in Ioc a b, ‖Chebyshev.theta t - t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc a b, ε * t := by
        refine setIntegral_mono_on (hint.sub hsub).norm hε measurableSet_Ioc fun t ht => ?_
        rw [Real.norm_eq_abs]
        exact h t (Ioc_subset_Icc_self ht)
    _ = ε * (b ^ 2 - a ^ 2) / 2 := by rw [integral_const_mul, hid]; ring

/-- The bound `|wsum a b - (b² - a²)/2| ≤ 2 η b²` when `|θ(y) - y| ≤ η y` on `[a, b]`. -/
lemma wsum_close {a b η : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hη : 0 ≤ η)
    (h : ∀ y ∈ Icc a b, |Chebyshev.theta y - y| ≤ η * y) :
    |wsum a b - (b ^ 2 - a ^ 2) / 2| ≤ 2 * η * b ^ 2 := by
  rw [wsum_eq ha hab]
  have h1 := h b ⟨hab, le_rfl⟩
  have h2 := h a ⟨le_rfl, hab⟩
  have h3 := integral_theta_bounds ha hab h
  have hb : 0 ≤ b := ha.trans hab
  have e1 : |b * Chebyshev.theta b - b ^ 2| ≤ η * b ^ 2 := by
    rw [show b * Chebyshev.theta b - b ^ 2 = b * (Chebyshev.theta b - b) by ring, abs_mul,
      abs_of_nonneg hb]
    nlinarith
  have e2 : |a * Chebyshev.theta a - a ^ 2| ≤ η * a ^ 2 := by
    rw [show a * Chebyshev.theta a - a ^ 2 = a * (Chebyshev.theta a - a) by ring, abs_mul,
      abs_of_nonneg ha]
    nlinarith
  have ha2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  rw [abs_le] at e1 e2 h3 ⊢
  constructor <;> nlinarith

/-- `∑_{K/d < p ≤ K/c} p log p / K² → (1/c² - 1/d²)/2`. -/
theorem wsum_tendsto (pnt : ThetaPNT) {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    Tendsto (fun K : ℝ => wsum (K / d) (K / c) / K ^ 2) atTop
      (𝓝 ((1 / c ^ 2 - 1 / d ^ 2) / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hd : 0 < d := hc.trans hcd
  set η := ε * c ^ 2 / 8 with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (theta_eventually_close pnt hη)
  refine ⟨max (d * Y₀) 1, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hK0 : 0 < K := by linarith
  have hKY : d * Y₀ ≤ K := le_trans (le_max_left _ _) hK
  have ha : 0 ≤ K / d := by positivity
  have hab : K / d ≤ K / c := div_le_div_of_nonneg_left hK0.le hc hcd.le
  have hbound := wsum_close ha hab hη.le (fun y hy => hY₀ y (by
    have : Y₀ ≤ K / d := by rw [le_div_iff₀ hd]; linarith
    linarith [hy.1]))
  rw [Real.dist_eq]
  have e : wsum (K / d) (K / c) / K ^ 2 - (1 / c ^ 2 - 1 / d ^ 2) / 2 =
      (wsum (K / d) (K / c) - ((K / c) ^ 2 - (K / d) ^ 2) / 2) / K ^ 2 := by
    field_simp <;> ring
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < K ^ 2), div_lt_iff₀ (by positivity)]
  calc |wsum (K / d) (K / c) - ((K / c) ^ 2 - (K / d) ^ 2) / 2|
      ≤ 2 * η * (K / c) ^ 2 := hbound
    _ = ε * K ^ 2 / 4 := by rw [hη_def]; field_simp <;> ring
    _ < ε * K ^ 2 := by have : 0 < ε * K ^ 2 := by positivity
                        linarith


/-- Zeroth prime moment at a fixed positive multiple of the scale. -/
theorem theta_scale (pnt : ThetaPNT) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Chebyshev.theta (x*a) / x) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2*a)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (theta_eventually_close pnt hη)
  refine ⟨max 1 (Y/a), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hYx : Y ≤ x*a := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hx)
  have heq : Chebyshev.theta (x*a) / x - a = (Chebyshev.theta (x*a)-x*a)/x := by
    field_simp [hx0.ne'] <;> ring
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
  calc
    _ ≤ η*(x*a) := hY _ hYx
    _ = ε*x/2 := by dsimp [η]; field_simp [ha.ne'] <;> ring
    _ < ε*x := by nlinarith [mul_pos hε hx0]

/-- The normalized moment of one affine weight on (left*n,right*n]. -/
def stripAverage (s : High.Strip) (x : ℝ) : ℝ :=
  (s.slope : ℝ) * (wsum (x*(s.left : ℝ)) (x*(s.right : ℝ)) / x^2) +
  (s.intercept : ℝ) * (Chebyshev.theta (x*(s.right : ℝ)) / x -
                         Chebyshev.theta (x*(s.left : ℝ)) / x)

theorem stripAverage_tendsto (pnt : ThetaPNT) (s : High.Strip)
    (ha : 0 < (s.left : ℝ)) (hab : (s.left : ℝ) < s.right) :
    Tendsto (stripAverage s) atTop (𝓝 ((High.area s : ℚ) : ℝ)) := by
  have hb := ha.trans hab
  have hInv : ((s.right : ℝ))⁻¹ < ((s.left : ℝ))⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt ha hab
  have hm := wsum_tendsto pnt (inv_pos.mpr hb) hInv
  have hm' : Tendsto
      (fun x : ℝ => wsum (x * (s.left : ℝ)) (x * (s.right : ℝ)) / x^2)
      atTop (𝓝 (((s.right : ℝ)^2-(s.left : ℝ)^2)/2)) := by
    simpa only [div_inv_eq_mul, one_div, inv_pow, inv_inv, one_mul] using hm
  have harea :
      (s.slope : ℝ) * (((s.right : ℝ)^2-(s.left : ℝ)^2)/2) +
        (s.intercept : ℝ)*((s.right : ℝ)-(s.left : ℝ)) = (High.area s : ℝ) := by
    unfold High.area
    push_cast
    ring
  rw [← harea]
  apply (tendsto_const_nhds.mul hm').add
  exact tendsto_const_nhds.mul ((theta_scale pnt hb).sub (theta_scale pnt ha))

def stripListAverage (ss : List High.Strip) (x : ℝ) : ℝ :=
  (ss.map (fun s => stripAverage s x)).sum

private theorem listAverage_tendsto (pnt : ThetaPNT) (ss : List High.Strip) :
    (∀ s ∈ ss, 0 < (s.left : ℝ) ∧ (s.left : ℝ) < s.right) →
    Tendsto (stripListAverage ss) atTop (𝓝 (((ss.map High.area).sum : ℚ) : ℝ)) := by
  induction ss with
  | nil =>
    intro _
    change Tendsto (fun x : ℝ => stripListAverage [] x) atTop _
    simp only [stripListAverage, List.map_nil, List.sum_nil, Rat.cast_zero]
    exact tendsto_const_nhds
  | cons s ss ih =>
    intro h
    have hs := h s (List.mem_cons_self ..)
    have hr := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    change Tendsto (fun x : ℝ => stripListAverage (s :: ss) x) atTop _
    simpa only [stripListAverage, List.map_cons, List.sum_cons, Rat.cast_add] using
      (stripAverage_tendsto pnt s hs.1 hs.2).add hr

/-- No determinant estimate is used to compute this prime-profile limit. -/
theorem seven_prime_strips (pnt : ThetaPNT) :
    Tendsto (fun n : ℕ => stripListAverage High.pieces (n : ℝ)) atTop
      (𝓝 (-(145/4 : ℝ))) := by
  have h := listAverage_tendsto pnt High.pieces (by
    intro s hs
    simp only [High.pieces, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  change Tendsto _ _ (𝓝 (High.rate : ℝ)) at h
  have hv : (High.rate : ℝ) = -(145/4 : ℝ) := by
    rw [High.rate_exact]
    norm_num
  rw [hv] at h
  exact h.comp tendsto_natCast_atTop_atTop

/-- Exact comparison on finite supports, without any upper bound on the
prime divisors of the numerator of the rational content. -/
theorem ledger_high_lower (q : ℚ) (n : ℕ) (s : Finset ℕ) (c : ℕ → ℝ)
    (ht : ∀ p ∈ s, 3*n < p)
    (hn : q.num.natAbs.factorization.support.filter (fun p => 3*n < p) ⊆ s)
    (hd : q.den.factorization.support.filter (fun p => 3*n < p) ⊆ s)
    (hc : ∀ p ∈ s, c p ≤ (q.num.natAbs.factorization p : ℝ) -
                            (q.den.factorization p : ℝ)) :
    ∑ p ∈ s, c p * Real.log (p : ℝ) ≤ Ledger.high n q := by
  classical
  have expand (k : ℕ)
      (hk : k.factorization.support.filter (fun p => 3*n < p) ⊆ s) :
      Ledger.natBand k (fun p => 3*n < p) =
        ∑ p ∈ s, (k.factorization p : ℝ)*Real.log (p : ℝ) := by
    unfold Ledger.natBand
    apply Finset.sum_subset hk
    intro p hp hnot
    have hz : k.factorization p = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, ht p hp⟩)
    simp [hz]
  unfold Ledger.high Ledger.band
  rw [expand _ hn, expand _ hd, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right (hc p hp)
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by have := ht p hp; omega))

/-- Release boundary. The bound on the normalized Ledger relative to the
explicit strip sums must come from the compact determinant-local Gauss
inequalities and uniform errors. PNT alone does not imply this bound. -/
theorem high_of_profile_error (pnt : ThetaPNT)
    (localError : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (stripListAverage High.pieces (n : ℝ) - δ) * (n : ℝ)^2 ≤
        Ledger.high n (Family.contentQ n)) :
    RateLower (fun n => Ledger.high n (Family.contentQ n)) (-(145/4 : ℝ)) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  have hlim := (Metric.tendsto_atTop.mp (seven_prime_strips pnt)) (ε/2) hhalf
  obtain ⟨N,hN⟩ := hlim
  filter_upwards [eventually_ge_atTop N, localError (ε/2) hhalf] with n hn hn'
  have hh := hN n hn
  rw [Real.dist_eq] at hh
  have hl := (abs_lt.mp hh).1
  apply le_trans _ hn'
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith

end
end KTheta.Stage2High
