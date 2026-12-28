import MMSMPhysical.TotalAction.Realize.Spine.BandEstimates

/-!
BX31–32. The analytic input consists of physical-time mask energies,
the projected equation paired with the high field, and spatial estimates
before any cooling or time rescaling. This file constructs the r4 Bands
record and retains differences of successive high masses for (69) and (71).
-/
noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize

open Dyadic

/-- At one physical time and frequency q, y is the high mass above q,
z is the high mass above q/2. The signed pairings have no minus sign
or factor 2t yet. The two cancellations are separated from the equation. -/
structure Pairings (ν q y z dy A : ℝ) where
  gradSquare : ℝ
  selfPair : ℝ
  bandPair : ℝ
  lowPair : ℝ
  advectHigh : ℝ
  lowLow : ℝ
  equation : dy / 2 + ν * gradSquare =
    -(selfPair + bandPair + lowPair + advectHigh + lowLow)
  divergence : advectHigh = 0
  support : lowLow = 0
  coercive : q ^ 2 * y ≤ gradSquare
  selfEstimate : |selfPair| ≤ y * (q * A)
  bandEstimate : |bandPair| ≤ Real.sqrt y * Real.sqrt (z - y) * (q * A)
  lowEstimate : |lowPair| ≤ Real.sqrt y * A * (q * Real.sqrt (z - y))

/-- Primitive inputs from a single classical strip [0,t]. The angular
threshold of level i is frequency k i. Y is the squared L² norm above
that threshold, trunc the weighted charge up to that level at time t.
There are no estimates at late times or inductive bounds in this record. -/
structure Strip (d : ℕ) (ν E t k R : ℝ) where
  Y : ℕ → ℝ → ℝ
  dY : ℕ → ℝ → ℝ
  trunc : ℕ → ℝ
  nn : ∀ i r, r ∈ Icc (0 : ℝ) t → 0 ≤ Y i r
  energy : ∀ r ∈ Icc (0 : ℝ) t, Y 0 r ≤ E
  masks : ∀ i r, r ∈ Icc (0 : ℝ) t → Y (i+1) r ≤ Y i r
  con : ∀ i, ContinuousOn (Y i) (Icc 0 t)
  diff : ∀ i r, r ∈ Ioo (0 : ℝ) t → HasDerivAt (Y i) (dY i r) r
  pairing : ∀ j r, r ∈ Ioo (0 : ℝ) t →
    Pairings ν (frequency k (j+1)) (Y (j+1) r) (Y j r) (dY (j+1) r)
      (envelope d k E (fun i => Y i r) j)
  trunc_nonneg : 0 ≤ trunc 0
  trunc_mono : Monotone trunc
  ball : trunc 0 ≤ k ^ (d-1) * (E - Y 0 t)
  shell : ∀ i, trunc (i+1) - trunc i ≤
    frequency k (i+1) ^ (d-1) * (Y i t - Y (i+1) t)
  exhaustion : Tendsto trunc atTop (𝓝 R)

variable {d j : ℕ} {ν t k E R : ℝ}

lemma root_pair_le {y z b : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hz : z ≤ b) :
    Real.sqrt y * Real.sqrt (z - y) ≤ b := by
  calc
    _ ≤ Real.sqrt b * Real.sqrt b :=
      mul_le_mul (Real.sqrt_le_sqrt (hyz.trans hz))
        (Real.sqrt_le_sqrt ((sub_le_self z hy).trans hz))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = b := Real.mul_self_sqrt ((hy.trans hyz).trans hz)

/-- Convert a signed, unscaled pairing into the allocated share of forcing. -/
lemma normalized_pair {a b q A η : ℝ} (ht : 0 < t) (hb : 0 ≤ b) (hq : 0 < q)
    (ha : |a| ≤ b * (q * A)) (hA : A ≤ η / 3 * ν * q) :
    -(2*t) * a ≤ 2 * ν * t * q ^ 2 * (η * b) / 3 := by
  calc
    _ = (2 * t) * (-a) := by ring
    _ ≤ (2 * t) * (b * (q * A)) :=
      mul_le_mul_of_nonneg_left ((neg_le_abs a).trans ha) (by positivity)
    _ ≤ (2 * t) * (b * (q * (η / 3 * ν * q))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hq.le) hb)
        (by positivity)
    _ = _ := by ring

/-- The β parameter is the budget from the previous level. -/
def Pairings.normalized {q y z dy A β η : ℝ} (p : Pairings ν q y z dy A)
    (hv : 0 < ν) (ht : 0 < t) (hq : 0 < q) (hy : 0 ≤ y)
    (hyz : y ≤ z) (hz : z ≤ β) (ha : 0 ≤ A) (hA : A ≤ η / 3 * ν * q) :
    Test (2 * ν * t * q ^ 2) η β y (dy * t) where
  diss := 2 * ν * t * p.gradSquare
  selfTerm := -(2*t) * p.selfPair
  bandTerm := -(2*t) * p.bandPair
  lowTerm := -(2*t) * p.lowPair
  balance := by
    have h := p.equation
    rw [p.divergence, p.support] at h
    linarith only [congrArg (fun x : ℝ => x * t) h]
  gradient := by
    rw [mul_assoc (2 * ν * t)]
    exact mul_le_mul_of_nonneg_left p.coercive (by positivity)
  selfBound := normalized_pair ht ((hy.trans hyz).trans hz) hq
    (p.selfEstimate.trans (mul_le_mul_of_nonneg_right (hyz.trans hz) (mul_nonneg hq.le ha))) hA
  bandBound := normalized_pair ht ((hy.trans hyz).trans hz) hq
    (p.bandEstimate.trans (mul_le_mul_of_nonneg_right
      (root_pair_le hy hyz hz) (mul_nonneg hq.le ha))) hA
  lowBound := by
    refine normalized_pair ht ((hy.trans hyz).trans hz) hq (p.lowEstimate.trans ?_) hA
    calc
      _ = Real.sqrt y * Real.sqrt (z-y) * (q * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (root_pair_le hy hyz hz) (mul_nonneg hq.le ha)

lemma delay_range (j : ℕ) : delay j ∈ Icc (0 : ℝ) 1 := by
  constructor
  · have h := delay_mono (Nat.zero_le j)
    simpa [show delay 0 = 0 by norm_num [delay]] using h
  · exact sub_le_self _ (by positivity)

lemma scaled_closed (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    t * s ∈ Icc (0 : ℝ) t := by
  exact ⟨mul_nonneg ht.le hs.1, (mul_le_mul_of_nonneg_left hs.2 ht.le).trans_eq (mul_one _)⟩

lemma scaled_interior (ht : 0 < t) {s : ℝ} (hs : s ∈ Ioo (delay j) 1) :
    t * s ∈ Ioo (0 : ℝ) t := by
  exact ⟨mul_pos ht ((delay_range j).1.trans_lt hs.1),
    (mul_lt_mul_of_pos_left hs.2 ht).trans_eq (mul_one _)⟩

def Strip.testAt (p : Strip d ν E t k R) (hd : 1 ≤ d)
    (hv : 0 < ν) (ht : 0 < t) (hk : 0 < k) (hscale : k ^ 2 * t = scale d ν)
    (hsmall : k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E ≤ epsilon d * ν)
    {s : ℝ} (hs : s ∈ Ioo (delay j) 1)
    (hist : ∀ i ≤ j, p.Y i (t*s) ≤ budget d E i) :
    Test (damping d j) (ratio d / 2) (budget d E j)
      (p.Y (j+1) (t*s)) (p.dY (j+1) (t*s) * t) := by
  have hr := scaled_interior ht hs
  have hr' : t * s ∈ Icc (0 : ℝ) t := ⟨hr.1.le, hr.2.le⟩
  rw [damping_eq hd hv hscale]
  refine (p.pairing j _ hr).normalized hv ht (frequency_pos hk _)
    (p.nn _ _ hr') (p.masks _ _ hr') (hist j le_rfl) ?_ ?_
  · unfold envelope
    exact add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  · exact envelope_share hd hv hk hsmall (Y := fun i => p.Y i (t*s)) hist

lemma Strip.massNonneg (p : Strip d ν E t k R) (ht : 0 < t) (j : ℕ) :
    0 ≤ p.Y j t := p.nn j t ⟨ht.le, le_rfl⟩

lemma Strip.step (p : Strip d ν E t k R) (ht : 0 < t) (hk : 0 < k) (j : ℕ) :
    p.trunc (j+1) - p.trunc j ≤ k ^ (d-1) * (weight d ^ (j+1) * p.Y j t) := by
  refine (p.shell j).trans ?_
  rw [frequency_power]
  unfold weight
  calc
    _ ≤ ((2 : ℝ) ^ (d-1)) ^ (j+1) * k ^ (d-1) * p.Y j t :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (p.massNonneg ht _)) (by positivity)
    _ = _ := by ring

lemma Strip.annuli (p : Strip d ν E t k R) (ht : 0 < t) (hk : 0 < k) (n : ℕ) :
    p.trunc n ≤ k ^ (d-1) *
      (E + ∑ j ∈ Finset.range n, weight d ^ (j+1) * p.Y j t) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, add_zero]
    exact p.ball.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (p.massNonneg ht _))
      (pow_nonneg hk.le _))
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add]
    linarith only [ih, p.step ht hk n]

/-- Every input here is pre-rescaling. The chain rule adds exactly t
to the derivative factor, and no shell is differentiated with respect to k. -/
def Strip.bands (p : Strip d ν E t k R) (hd : 3 ≤ d) (hv : 0 < ν)
    (he : 0 ≤ E) (ht : 0 < t) (hk : 0 < k) (hscale : k ^ 2 * t = scale d ν)
    (hsmall : k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E ≤ epsilon d * ν) :
    Dyadic.Bands d E k R where
  hk := hk.le
  hR := p.trunc_nonneg.trans
    (ge_of_tendsto p.exhaustion (Eventually.of_forall fun n => p.trunc_mono (Nat.zero_le n)))
  high := fun i s => p.Y i (t*s)
  rate := fun i s => p.dY i (t*s) * t
  partialCharge := p.trunc
  base := fun _ hs => p.energy _ (scaled_closed ht hs)
  nested := fun i => p.masks i _ (scaled_closed ht (delay_range i))
  con := by
    intro i
    have hc : Continuous (fun s : ℝ => t * s) := continuous_const.mul continuous_id
    exact (p.con (i+1)).comp hc.continuousOn
      (fun s hs => scaled_closed ht ⟨(delay_range i).1.trans hs.1, hs.2⟩)
  diff := by
    intro i s hs
    have ht' : HasDerivAt (fun z : ℝ => t * z) t s := by
      simpa using (hasDerivAt_id' s).const_mul t
    exact (p.diff (i+1) _ (scaled_interior ht hs)).comp s ht'
  test := fun i _ hs hist => p.testAt (j := i) (by omega) hv ht hk hscale hsmall hs hist
  annuli := fun n => by
    simp only [mul_one]
    exact p.annuli ht hk n
  limit := p.exhaustion

/-- Simultaneous high-mass bounds at physical time t. -/
theorem Strip.atEnd (p : Strip d ν E t k R) (hd : 3 ≤ d) (hv : 0 < ν)
    (he : 0 ≤ E) (ht : 0 < t) (hk : 0 < k) (hscale : k ^ 2 * t = scale d ν)
    (hsmall : k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E ≤ epsilon d * ν) :
    ∀ i, p.Y i t ≤ budget d E i := by
  intro i
  have hh := high_bound he ((p.bands hd hv he ht hk hscale hsmall).terminal he)
    i 1 ⟨(delay_range i).2, le_rfl⟩
  change p.Y i (t * 1) ≤ budget d E i at hh
  rwa [mul_one] at hh

/-- The non-overlapping annular masses yield the subtracted top boundary
term in the finite sum underlying (69). -/
lemma Strip.telescope (p : Strip d ν E t k R) (n : ℕ) :
    p.trunc n + k ^ (d-1) * (weight d ^ n * p.Y n t) ≤
    k ^ (d-1) * (E + (weight d - 1) *
      ∑ i ∈ Finset.range n, weight d ^ i * p.Y i t) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, pow_zero]
    linarith only [p.ball]
  | succ n ih =>
    have hs := p.shell n
    rw [frequency_power] at hs
    change p.trunc (n+1) - p.trunc n ≤
      weight d ^ (n+1) * k ^ (d-1) * (p.Y n t - p.Y (n+1) t) at hs
    rw [Finset.sum_range_succ, pow_succ (weight d) n]
    rw [pow_succ (weight d) n] at hs
    linarith only [ih, hs]

lemma weight_twice (hd : 1 ≤ d) : 2 * weight d = (2 : ℝ) ^ d := by
  unfold weight
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd]

lemma Strip.weighted_sum (p : Strip d ν E t k R) (he : 0 ≤ E)
    (hy : ∀ i, p.Y i t ≤ budget d E i) (n : ℕ) :
    (∑ i ∈ Finset.range n, weight d ^ i * p.Y i t) ≤ E * 2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, E * (1 / 2 : ℝ) ^ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (mul_le_mul_of_nonneg_left (hy i) (pow_nonneg (weight_pos d).le i)).trans_eq ?_
      unfold budget
      rw [← ratio_exact d, mul_pow]
      ring
    _ ≤ E * 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (half_sum n) he

/-- (69). The improvement from 2^d+1 to 2^d−1 uses disjoint shell masses. -/
theorem Strip.sharp (p : Strip d ν E t k R) (hd : 3 ≤ d) (hv : 0 < ν)
    (he : 0 ≤ E) (ht : 0 < t) (hk : 0 < k) (hscale : k ^ 2 * t = scale d ν)
    (hsmall : k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E ≤ epsilon d * ν) :
    R ≤ k ^ (d - 1) * (((2 : ℝ) ^ d - 1) * E) := by
  have hy := p.atEnd hd hv he ht hk hscale hsmall
  have hw : 1 ≤ weight d := by
    unfold weight
    linarith only [linear_count (d-1), show (0 : ℝ) ≤ ((d-1 : ℕ) : ℝ) by positivity]
  apply le_of_tendsto p.exhaustion
  refine Eventually.of_forall fun n => ?_
  have hmass := mul_nonneg (pow_nonneg hk.le (d-1))
    (mul_nonneg (pow_nonneg (weight_pos d).le n) (p.massNonneg ht n))
  refine ((le_add_of_nonneg_right hmass).trans (p.telescope n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hk.le _)
  rw [← weight_twice (show 1 ≤ d by omega)]
  linarith only [mul_le_mul_of_nonneg_left (p.weighted_sum he hy n) (sub_nonneg.mpr hw)]

/-- (71). Charge outside the m-th ball decays geometrically in m, with
a constant that remains usable after translating the strip. -/
theorem Strip.remainder (p : Strip d ν E t k R) (hd : 3 ≤ d) (hv : 0 < ν)
    (he : 0 ≤ E) (ht : 0 < t) (hk : 0 < k) (hscale : k ^ 2 * t = scale d ν)
    (hsmall : k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E ≤ epsilon d * ν) (m : ℕ) :
    0 ≤ R - p.trunc m ∧
    R - p.trunc m ≤ k ^ (d - 1) * ((2 : ℝ) ^ d * E * (1 / 2 : ℝ) ^ m) := by
  have hy := p.atEnd hd hv he ht hk hscale hsmall
  let C := fun n : ℕ => k ^ (d-1) * ((2 : ℝ) ^ d * E * (1 / 2 : ℝ) ^ n)
  have hc : Antitone (fun n => p.trunc n + C n) := by
    apply antitone_nat_of_succ_le
    intro i
    have h := (p.step ht hk i).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hy i) (pow_nonneg (weight_pos d).le _)) (pow_nonneg hk.le _))
    rw [annulus_cost] at h
    change p.trunc (i+1) + C (i+1) ≤ p.trunc i + C i
    unfold C
    rw [← weight_twice (show 1 ≤ d by omega), pow_succ (1 / 2 : ℝ) i]
    linarith only [h]
  constructor
  · exact sub_nonneg.mpr (ge_of_tendsto p.exhaustion
      ((eventually_ge_atTop m).mono fun _ hn => p.trunc_mono hn))
  · have hb : R ≤ p.trunc m + C m := by
      apply le_of_tendsto p.exhaustion
      refine (eventually_ge_atTop m).mono fun n hn => ?_
      have hcn : 0 ≤ C n := by unfold C; positivity
      exact (le_add_of_nonneg_right hcn).trans (hc hn)
    change R - p.trunc m ≤ C m
    linarith only [hb]

end MMSMPhysical.TotalAction.Realize
end
