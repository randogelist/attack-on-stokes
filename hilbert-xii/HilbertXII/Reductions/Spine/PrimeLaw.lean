import HilbertXII.Reductions.Spine.Moments

/-! BX111, BX112 and the local analytic reduction in BX115.
The normal-convergence, scalar approximation, Euler and integral
attachments below do not assume any boundary value for a prime row. -/

noncomputable section
namespace HilbertXII.Reductions
open HilbertXII.Dirichlet Filter Mellin
open scoped Topology Classical

variable {G : Type*} [Group G] [Fintype G] {A : PrimeIndex} {σ : ℕ → G}

def LogExpansion (A : PrimeIndex) (σ : ℕ → G) : Prop :=
  ∀ f : G → ℂ, ClassInvariant f → Expansion A (f ∘ σ) (avg f)

theorem trivial_expansion (h : LogExpansion A σ) : Expansion A (fun _ => 1) 1 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have havg : avg (fun _ : G => 1) = 1 := by
    simp [avg, nsmul_eq_mul, hc]
  have ht := h (fun _ => 1) (fun _ _ => rfl)
  rw [havg] at ht
  exact ht

private theorem norm_term (A : PrimeIndex) (w : ℕ → ℂ) (s : ℂ) (p : ℕ) :
    ‖A.term w s p‖ = ‖w p‖ / (A.Q p : ℝ) ^ s.re := by
  have hp : (0 : ℝ) < A.Q p := by exact_mod_cast A.pos p
  rw [PrimeIndex.term, norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]

private theorem bounded_transfer {w v : ℕ → ℂ} {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B * ‖v p‖)
    {t s : ℂ} (ht : Summable (A.term v t)) (hle : t.re ≤ s.re) :
    Summable (A.term w s) := by
  refine Summable.of_norm_bounded (ht.norm.mul_left B) ?_
  intro p
  have hp : (1 : ℝ) ≤ A.Q p := by exact_mod_cast (show 1 ≤ A.Q p from A.pos p)
  have hpos := zero_lt_one.trans_le hp
  change ‖A.term w s p‖ ≤ B * ‖A.term v t p‖
  rw [norm_term, norm_term, ← mul_div_assoc]
  exact div_le_div₀ ((norm_nonneg _).trans (hb p)) (hb p) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hp hle)

/-- A single nonzero moment forces summability at one of two arbitrarily
close points. This works even for a totalized infinite sum. -/
theorem dominated_absolute {v : ℕ → ℂ} {m : ℂ} (h : Expansion A v m) (hm0 : m ≠ 0)
    {w : ℕ → ℂ} {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B * ‖v p‖) : Absolute A w := by
  intro s hs
  have hm : moment 0 = logTwo := by
    have hh := Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)
    unfold moment scale logTwo
    rw [hh]
    norm_num
  have ht := moment_limit h 0
  rw [hm] at ht
  have he (k : ℕ) : ∀ᶠ X in atTop, (point k X).re < s.re :=
    ((Complex.continuous_re.tendsto 1).comp (point_limit k)).eventually
      (gt_mem_nhds (show (1 : ℂ).re < s.re by simpa using hs))
  obtain ⟨X, hx, h₀, h₁⟩ :=
    ((ht.eventually (eventually_ne_nhds (mul_ne_zero hm0 logTwo_ne))).and ((he 0).and (he 1))).exists
  by_cases h₀' : Summable (A.term v (point 0 X))
  · exact bounded_transfer hb h₀' h₀.le
  by_cases h₁' : Summable (A.term v (point 1 X))
  · exact bounded_transfer hb h₁' h₁.le
  exfalso
  apply hx
  change A.primeSum v (point 0 X) - A.primeSum v (point 1 X) = 0
  unfold PrimeIndex.primeSum
  rw [tsum_eq_zero_of_not_summable h₀', tsum_eq_zero_of_not_summable h₁', sub_self]

theorem bounded_absolute (h : Expansion A (fun _ => 1) 1)
    {w : ℕ → ℂ} {B : ℝ} (hb : ∀ p, ‖w p‖ ≤ B) : Absolute A w :=
  dominated_absolute h one_ne_zero (B := B) (fun p => by simpa using hb p)

private theorem bounded_class (f : G → ℂ) (σ : ℕ → G) : ∃ B : ℝ, ∀ p, ‖(f ∘ σ) p‖ ≤ B := by
  refine ⟨∑ g, ‖f g‖, fun p => ?_⟩
  exact Finset.single_le_sum (f := fun g => ‖f g‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (σ p))

/-- The generic normal convergence attachment. Absolute convergence
at all complex arguments gives holomorphy locally at one by comparison
on a small closed disc with the absolute series at zero. -/
def NormalConvergence (A : PrimeIndex) : Prop :=
  ∀ w : ℕ → ℂ, (∀ s : ℂ, Summable (A.term w s)) → AnalyticAt ℂ (A.primeSum w) 1

/-- Normal convergence on Re s > 0 from the summable series at zero. -/
theorem normal_convergence (A : PrimeIndex) : NormalConvergence A := by
  intro w hs
  let U := {s : ℂ | 0 < s.re}
  let F : ℕ → ℂ → ℂ := fun p s => A.term w s p
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf (p : ℕ) : DifferentiableOn ℂ (F p) U := by
    have hn : (A.Q p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (A.pos p).ne'
    have he : F p = fun s : ℂ => w p / Complex.exp (Complex.log (A.Q p) * s) := by
      funext s
      exact congrArg (fun z : ℂ => w p / z) (Complex.cpow_def_of_ne_zero hn s)
    rw [he]
    intro s _
    exact ((differentiableAt_const (w p)).div
      ((differentiableAt_const (Complex.log (A.Q p : ℂ))).mul differentiableAt_id).cexp
      (Complex.exp_ne_zero _)).differentiableWithinAt
  have hb (p : ℕ) (s : ℂ) (hs : s ∈ U) : ‖F p s‖ ≤ ‖A.term w 0 p‖ := by
    have hp : (1 : ℝ) ≤ A.Q p := by exact_mod_cast (show 1 ≤ A.Q p from A.pos p)
    have hpos := zero_lt_one.trans_le hp
    have hz : (0 : ℂ).re ≤ s.re := by rw [Complex.zero_re]; exact le_of_lt hs
    change ‖A.term w s p‖ ≤ ‖A.term w 0 p‖
    rw [norm_term, norm_term]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hp hz)
  have ht := Complex.differentiableOn_tsum_of_summable_norm (F := F)
    (hs 0).norm hf ho hb
  exact ht.analyticAt (ho.mem_nhds (show (1 : ℂ) ∈ U by simp [U]))

theorem fast_absolute (h : Expansion A (fun _ => 1) 1)
    {w : ℕ → ℂ} (hw : A.Fast w) (s : ℂ) : Summable (A.term w s) := by
  obtain ⟨R, ρ, hρ, hlt, he⟩ := hw
  obtain ⟨k, hk⟩ := exists_nat_gt (2 - s.re)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k hρ.le hlt).const_mul R
  rw [mul_zero] at ht
  have hs := bounded_absolute h (w := fun _ => 1) (B := 1) (fun _ => by simp)
    (2 : ℂ) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hs.norm ?_
  filter_upwards [he, A.norm_exhaust.eventually (ht.eventually (gt_mem_nhds zero_lt_one))]
    with p hp hQ
  change R * ((A.Q p : ℝ) ^ k * ρ ^ A.Q p) < 1 at hQ
  have hq : (1 : ℝ) ≤ A.Q p := by exact_mod_cast (show 1 ≤ A.Q p from A.pos p)
  have hp' : ‖w p‖ * (A.Q p : ℝ) ^ (2 - s.re) ≤ 1 := by
    calc
      _ ≤ ‖w p‖ * (A.Q p : ℝ) ^ (k : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq hk.le) (norm_nonneg _)
      _ ≤ (R * ρ ^ A.Q p) * (A.Q p : ℝ) ^ k := by
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right hp (by positivity)
      _ = R * ((A.Q p : ℝ) ^ k * ρ ^ A.Q p) := by ring
      _ ≤ 1 := hQ.le
  have hq' : (0 : ℝ) < A.Q p := zero_lt_one.trans_le hq
  rw [Real.rpow_sub hq', ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at hp'
  change ‖A.term w s p‖ ≤ ‖A.term (fun _ => 1) 2 p‖
  rw [norm_term, norm_term, norm_one, show (2 : ℂ).re = 2 by norm_num,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hp'

theorem primeLaw_of_expansion (hp : WindowApproximation) (hn : NormalConvergence A)
    (he : LogExpansion A σ) : A.PrimeLaw σ := by
  have ht := trivial_expansion he
  have ha (f : G → ℂ) : Absolute A (f ∘ σ) := by
    obtain ⟨_, hb⟩ := bounded_class f σ
    exact bounded_absolute ht hb
  refine ⟨fun f _ => ha f, he, ?_, fun _ hw => fast_absolute ht hw,
    fun w hw => hn w (fast_absolute ht hw)⟩
  intro f hf
  obtain ⟨_, hb⟩ := bounded_class f σ
  exact moving_of_expansion hp (ha f)
    (bounded_absolute ht (B := 1) (fun _ => by simp)) (he f hf) ht hb

theorem primeLaw_iff_expansion (hp : WindowApproximation) (hn : NormalConvergence A) :
    A.PrimeLaw σ ↔ LogExpansion A σ :=
  ⟨fun h => h.log_expansion, primeLaw_of_expansion hp hn⟩

section Modes

variable {ι : Type*} [Fintype ι]

/-- Linear combination of right-hand germs. The expansion of a class
function follows from pointwise finite spanning on the group. -/
theorem expansion_of_span (χ : ι → G → ℂ)
    (ht : ∀ i, Absolute A (χ i ∘ σ))
    (he : ∀ i, Expansion A (χ i ∘ σ) (avg (χ i)))
    (hs : ∀ f : G → ℂ, ClassInvariant f →
      ∃ c : ι → ℂ, ∀ g, f g = ∑ i, c i * χ i g) :
    LogExpansion A σ := by
  intro f hf
  obtain ⟨c, hc⟩ := hs f hf
  choose R hr hr' using (show ∀ i, ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
    ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
      A.primeSum (χ i ∘ σ) s = R s - avg (χ i) * Complex.log (s - 1) from he)
  have havg : avg f = ∑ i, c i * avg (χ i) := by
    unfold avg
    simp_rw [hc]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, mul_left_comm]
  refine ⟨fun s => ∑ i, c i * R i s, ?_, ?_⟩
  · apply Finset.analyticAt_fun_sum
    intro i _
    have hci : AnalyticAt ℂ (fun _ : ℂ => c i) 1 := analyticAt_const
    exact hci.mul (hr i)
  have hsim : ∀ᶠ s in 𝓝 (1 : ℂ), ∀ i, 1 < s.re →
      A.primeSum (χ i ∘ σ) s = R i s - avg (χ i) * Complex.log (s - 1) :=
    eventually_all.mpr hr'
  filter_upwards [hsim] with s hss hright
  have ha (i : ι) : HasSum (fun p => c i * A.term (χ i ∘ σ) s p)
      (c i * A.primeSum (χ i ∘ σ) s) := by
    exact (ht i s hright).hasSum.mul_left (c i)
  have hsum : A.primeSum (f ∘ σ) s = ∑ i, c i * A.primeSum (χ i ∘ σ) s := by
    have hh := finite_hasSum Finset.univ (fun i p => c i * A.term (χ i ∘ σ) s p)
      (fun i => c i * A.primeSum (χ i ∘ σ) s) ha
    have hw : A.term (f ∘ σ) s =
        fun p => ∑ i, c i * A.term (χ i ∘ σ) s p := by
      funext p
      simp only [PrimeIndex.term, Function.comp_apply, hc, Finset.sum_div, mul_div_assoc]
    rw [PrimeIndex.primeSum, hw]
    exact hh.tsum_eq
  rw [hsum, havg, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hss i hright]
  ring

/-- BX111 on a given conjugacy partition. Each indicator has nonzero
mean, so no additional absolute convergence input is needed. -/
theorem primeLaw_iff_indicators (q : G → ι) (hq : Function.Surjective q)
    (hclass : ∀ x y, q x = q y ↔ ∃ t : G, t * x * t⁻¹ = y)
    (hp : WindowApproximation) :
    A.PrimeLaw σ ↔ ∀ i, Expansion A ((fun g => if q g = i then 1 else 0) ∘ σ)
      (avg (fun g => if q g = i then 1 else 0)) := by
  let f : ι → G → ℂ := fun i g => if q g = i then 1 else 0
  constructor
  · intro h i
    apply h.log_expansion (f i)
    intro t x
    have e := (hclass x (t * x * t⁻¹)).mpr ⟨t, rfl⟩
    simp only [f, ← e]
  · intro he
    apply primeLaw_of_expansion hp (normal_convergence A)
    refine expansion_of_span f ?_ he ?_
    · intro i
      have hm : avg (f i) ≠ 0 := by
        obtain ⟨g, hg⟩ := hq i
        have hn : (Finset.univ.filter (fun t => q t = i)).Nonempty :=
          ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
        unfold avg
        refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) ?_
        simp only [f, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne'
      exact dominated_absolute (he i) hm (B := 1) (fun p => by simp [f])
    · intro v hv
      choose r hr using hq
      refine ⟨fun i => v (r i), ?_⟩
      intro g
      obtain ⟨t, ht⟩ := (hclass g (r (q g))).mp (hr _).symm
      have heq : v (r (q g)) = v g := by rw [← ht, hv t g]
      simp [f, mul_ite, heq]

/-- Local ingredients of (191)–(192), after removing poles. The residue
identity is the product at one. The branch equation is the matched
Euler logarithm on the right, with higher powers stored in tail.
No nonvanishing of the individual values at one is assumed. -/
structure EulerData (A : PrimeIndex) (σ : ℕ → G) (ι : Type*) [Fintype ι] where
  χ : ι → G → ℂ
  trivial : ∃ i, χ i = fun _ => 1
  span : ∀ f : G → ℂ, ClassInvariant f → ∃ c : ι → ℂ, ∀ g, f g = ∑ i, c i * χ i g
  regular : ι → ℂ → ℂ
  tail : ι → ℂ → ℂ
  phase : ι → ℂ
  residue : ℂ
  residue_ne : residue ≠ 0
  product : (∏ i, regular i 1) = residue
  analytic : ∀ i, AnalyticAt ℂ (regular i) 1
  higher : ∀ i, AnalyticAt ℂ (tail i) 1
  branch : ∀ i, ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
    A.primeSum (χ i ∘ σ) s + tail i s + avg (χ i) * Complex.log (s - 1) =
      Complex.log (regular i s / regular i 1) + phase i

theorem EulerData.mode (D : EulerData A σ ι) (i : ι) :
    Expansion A (D.χ i ∘ σ) (avg (D.χ i)) := by
  have hp : (∏ j, D.regular j 1) ≠ 0 := by rw [D.product]; exact D.residue_ne
  have hn := Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)
  have hc : AnalyticAt ℂ (fun _ : ℂ => D.regular i 1) 1 := analyticAt_const
  have hφ : AnalyticAt ℂ (fun _ : ℂ => D.phase i) 1 := analyticAt_const
  have hcut : D.regular i 1 / D.regular i 1 ∈ Complex.slitPlane := by
    rw [div_self hn]
    simp [Complex.slitPlane]
  refine ⟨fun s => Complex.log (D.regular i s / D.regular i 1) + D.phase i - D.tail i s,
    ((((D.analytic i).div hc hn).clog hcut).add hφ).sub (D.higher i), ?_⟩
  filter_upwards [D.branch i] with s hs hright
  rw [← hs hright]
  ring

theorem EulerData.expansion (D : EulerData A σ ι) : LogExpansion A σ := by
  obtain ⟨i, hi⟩ := D.trivial
  have ht := D.mode i
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have havg : avg (fun _ : G => 1) = 1 := by simp [avg, nsmul_eq_mul, hc]
  rw [hi, havg] at ht
  refine expansion_of_span D.χ ?_ D.mode D.span
  intro j
  obtain ⟨_, hb⟩ := bounded_class (D.χ j) σ
  exact bounded_absolute ht hb

theorem EulerData.primeLaw (D : EulerData A σ ι) (hp : WindowApproximation)
    (hn : NormalConvergence A) : A.PrimeLaw σ :=
  primeLaw_of_expansion hp hn D.expansion

end Modes

/-! BX112. Separate the real binomial theorem and the generic integral
interchange from the actual dyadic coefficients used by the endpoint. -/

def falling (j : ℕ) (v : ℝ) : ℝ :=
  (∏ i ∈ Finset.range j, (v - (i : ℝ))) / (j.factorial : ℝ)

theorem falling_bound (j : ℕ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |falling j v| ≤ 1 := by
  have h : |∏ i ∈ Finset.range j, (v - (i : ℝ))| ≤ (j.factorial : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ, abs_mul, Nat.factorial_succ]
      push_cast
      rw [mul_comm ((j : ℝ) + 1)]
      have hj : |v - (j : ℝ)| ≤ j + 1 := by
        have hn : (0 : ℝ) ≤ j := by positivity
        exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
      exact mul_le_mul ih hj (abs_nonneg _) (by positivity)
  have hp : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [falling, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  exact h

/-- Scalar integral attachments only. The interchange is uniform over
all sequences of continuous functions bounded by one on the unit interval. -/
structure DyadicIntegral : Prop where
  binomial : ∀ v ∈ Set.Icc (0 : ℝ) 1,
    HasSum (fun j => (-1 : ℝ) ^ j * falling j v / 2 ^ j) ((1/2 : ℝ) ^ v)
  integrate : ∀ (P : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ j, Continuous (P j)) →
    (∀ j, ∀ v ∈ Set.Icc (0 : ℝ) 1, |P j v| ≤ 1) →
    (∀ v ∈ Set.Icc (0 : ℝ) 1, HasSum (fun j => (-1 : ℝ) ^ j * P j v / 2 ^ j) (g v)) →
    HasSum (fun j => 2 * (-1 : ℂ) ^ j *
      Complex.ofReal (∫ v in (0 : ℝ)..1, P j v) / 2 ^ j)
      (2 * Complex.ofReal (∫ v in (0 : ℝ)..1, g v))
  half : (∫ v in (0 : ℝ)..1, (1/2 : ℝ) ^ v) = (2 * Real.log 2)⁻¹

theorem dyadic_hasSum (h : DyadicIntegral) : HasSum dyadic logTwo⁻¹ := by
  have hc : ∀ j, Continuous (falling j) := by
    intro j
    unfold falling
    fun_prop
  have hs := h.integrate falling (fun v => (1/2 : ℝ) ^ v) hc
    (fun j _ hv => falling_bound j hv) h.binomial
  have hv : 2 * Complex.ofReal (∫ v in (0 : ℝ)..1, (1/2 : ℝ) ^ v) = logTwo⁻¹ := by
    rw [h.half, logTwo]
    push_cast
    rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_one]
  rw [hv] at hs
  exact hs

end HilbertXII.Reductions
end
