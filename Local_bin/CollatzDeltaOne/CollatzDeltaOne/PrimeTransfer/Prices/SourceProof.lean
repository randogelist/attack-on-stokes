import CollatzDeltaOne.PrimeTransfer.Prices.Paper

/-!
For a fixed source set, the maximum ticket revenue is the sum of the
point masses clipped separately in each residue. This eliminates the
ticket functions from the remaining source estimate.

A second construction shows that the numerical constraints alone are
attainable on an explicit set of large odd units. It makes no claim that
the constructed set has a successful route.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices.SourceProof
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def residueSum (Y : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ y ∈ Y, if y % modulus = r then w y else 0

def ceilingAt (i : Band) : ℝ := D0 i * 2^753 / (3:ℝ)^8972

def available (Y : Finset ℕ) (i : Band) (r : ℕ) : ℝ :=
  residueSum Y (fun y => C0 i * sourceMass y) r

def revenue (Y : Finset ℕ) (i : Band) : ℝ :=
  ∑ r ∈ range modulus, min (available Y i r) (ceilingAt i)

private theorem regroup (Y : Finset ℕ) (w : ℕ → ℝ) :
    (∑ y ∈ Y, w y) = ∑ r ∈ range modulus, residueSum Y w r := by
  unfold residueSum
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  have hm : y % modulus ∈ range modulus :=
    mem_range.mpr (Nat.mod_lt _ (by unfold modulus; positivity))
  simp [hm]

theorem revenue_upper {Y : Finset ℕ} (w : Weights Y) (i : Band) :
    (∑ y ∈ Y, w.ticket i y) ≤ revenue Y i := by
  rw [regroup]
  refine sum_le_sum ?_
  intro r _
  refine le_min ?_ (w.residue i r)
  unfold available residueSum
  refine sum_le_sum ?_
  intro y hy
  by_cases he : y % modulus = r
  · simp only [if_pos he]
    exact w.point i y hy
  · simp only [if_neg he, le_refl]

private theorem ceiling_nonneg (i : Band) : 0 ≤ ceilingAt i := by
  have hp := D0_pos i
  unfold ceilingAt
  positivity

private theorem available_nonneg (Y : Finset ℕ) (i : Band) (r : ℕ) :
    0 ≤ available Y i r := by
  have hp := C0_pos i
  unfold available residueSum
  refine sum_nonneg ?_
  intro y _
  split
  · unfold sourceMass
    positivity
  · exact le_rfl

def factor (Y : Finset ℕ) (i : Band) (r : ℕ) : ℝ :=
  min (available Y i r) (ceilingAt i) / available Y i r

def proportional (Y : Finset ℕ) (i : Band) (y : ℕ) : ℝ :=
  factor Y i (y % modulus) * (C0 i * sourceMass y)

theorem factor_bounds (Y : Finset ℕ) (i : Band) (r : ℕ) :
    0 ≤ factor Y i r ∧ factor Y i r ≤ 1 := by
  have ha := available_nonneg Y i r
  refine ⟨div_nonneg (le_min ha (ceiling_nonneg i)) ha, ?_⟩
  rcases ha.eq_or_lt with he | hp
  · simp [factor, ← he]
  · exact (div_le_iff₀ hp).mpr (by rw [one_mul]; exact min_le_left _ _)

theorem exact_group (Y : Finset ℕ) (i : Band) (r : ℕ) :
    residueSum Y (proportional Y i) r = min (available Y i r) (ceilingAt i) := by
  calc
    _ = factor Y i r * available Y i r := by
      unfold available residueSum
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro y _
      by_cases he : y % modulus = r <;> simp [proportional, he]
    _ = _ := by
      unfold factor
      by_cases h : available Y i r = 0
      · rw [h, min_eq_left (ceiling_nonneg i), mul_zero]
      · exact div_mul_cancel₀ _ h

def weights_of_revenue {Y : Finset ℕ} (h : ∀ i, net ≤ 0.66721 * revenue Y i) :
    Weights Y where
  ticket := proportional Y
  pos := by
    intro i y _
    have hm : 0 ≤ sourceMass y := by unfold sourceMass; positivity
    exact mul_nonneg (factor_bounds Y i (y % modulus)).1 (mul_nonneg (C0_pos i).le hm)
  total := by
    intro i
    rw [regroup]
    simpa only [revenue, exact_group] using h i
  point := by
    intro i y _
    have hm : 0 ≤ sourceMass y := by unfold sourceMass; positivity
    exact mul_le_of_le_one_left
      (mul_nonneg (C0_pos i).le hm) (factor_bounds Y i (y % modulus)).2
  residue := by
    intro i r
    exact (le_of_eq (exact_group Y i r)).trans (min_le_right _ _)

theorem weights_iff (Y : Finset ℕ) :
    Nonempty (Weights Y) ↔ ∀ i, net ≤ 0.66721 * revenue Y i := by
  constructor
  · rintro ⟨w⟩ i
    exact (w.total i).trans (mul_le_mul_of_nonneg_left (revenue_upper w i) (by norm_num))
  · exact fun h => ⟨weights_of_revenue h⟩

theorem density_of_revenue {Y : Finset ℕ}
    (h : ∀ i, net ≤ 0.66721 * revenue Y i) (route : Route certifiedGrid Y) :
    ∃ δ : ℝ, 1.54281805130709276 / 2^36840 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) :=
  paper_density (weights_of_revenue h) route

/-! A sufficient condition using one dyadic shell and a bound on multiplicity. -/

theorem paper_caps (i : Band) : 1 ≤ C0 i ∧ 1 / 16 ≤ D0 i := by
  rcases i with ⟨n, hn⟩
  interval_cases n
  · change (1:ℝ) ≤ 1034318813 / 1000000000 ∧ (1:ℝ)/16 ≤ 114918831227 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 23771571 / 3125000 ∧ (1:ℝ)/16 ≤ 77247437993 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 816865591 / 100000000 ∧ (1:ℝ)/16 ≤ 3053413761 / 40000000000
    norm_num
  · change (1:ℝ) ≤ 819355293 / 100000000 ∧ (1:ℝ)/16 ≤ 76326380187 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 103646169 / 12500000 ∧ (1:ℝ)/16 ≤ 76294085289 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 435095529 / 50000000 ∧ (1:ℝ)/16 ≤ 76163829489 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 1081281223 / 100000000 ∧ (1:ℝ)/16 ≤ 3775754213 / 50000000000
    norm_num
  · change (1:ℝ) ≤ 2122916717 / 100000000 ∧ (1:ℝ)/16 ≤ 7238357311 / 100000000000
    norm_num
  · change (1:ℝ) ≤ 1197197853 / 50000000 ∧ (1:ℝ)/16 ≤ 573289811 / 8000000000
    norm_num
  · change (1:ℝ) ≤ 39114143 / 1562500 ∧ (1:ℝ)/16 ≤ 14274350377 / 200000000000
    norm_num
  · change (1:ℝ) ≤ 686800761 / 25000000 ∧ (1:ℝ)/16 ≤ 71198415769 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 2844484443 / 100000000 ∧ (1:ℝ)/16 ≤ 8891207673 / 125000000000
    norm_num
  · change (1:ℝ) ≤ 1503870443 / 50000000 ∧ (1:ℝ)/16 ≤ 35507229233 / 500000000000
    norm_num
  · change (1:ℝ) ≤ 3015453657 / 100000000 ∧ (1:ℝ)/16 ≤ 71013924887 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 190357711 / 6250000 ∧ (1:ℝ)/16 ≤ 35506537939 / 500000000000
    norm_num
  · change (1:ℝ) ≤ 1601182073 / 50000000 ∧ (1:ℝ)/16 ≤ 71009688307 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 3405044731 / 100000000 ∧ (1:ℝ)/16 ≤ 35502950759 / 500000000000
    norm_num
  · change (1:ℝ) ≤ 3710159683 / 100000000 ∧ (1:ℝ)/16 ≤ 71000242259 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 3856894131 / 100000000 ∧ (1:ℝ)/16 ≤ 70999185033 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 3925036757 / 100000000 ∧ (1:ℝ)/16 ≤ 7099869447 / 100000000000
    norm_num
  · change (1:ℝ) ≤ 2007081679 / 50000000 ∧ (1:ℝ)/16 ≤ 17749513493 / 250000000000
    norm_num
  · change (1:ℝ) ≤ 1029238013 / 25000000 ∧ (1:ℝ)/16 ≤ 8874669149 / 125000000000
    norm_num
  · change (1:ℝ) ≤ 5141359031 / 100000000 ∧ (1:ℝ)/16 ≤ 22716921 / 320000000
    norm_num
  · change (1:ℝ) ≤ 2645421713 / 50000000 ∧ (1:ℝ)/16 ≤ 14197873297 / 200000000000
    norm_num
  · change (1:ℝ) ≤ 7953266199 / 100000000 ∧ (1:ℝ)/16 ≤ 70971446841 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 1644365727 / 20000000 ∧ (1:ℝ)/16 ≤ 70969659469 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 4729899489 / 50000000 ∧ (1:ℝ)/16 ≤ 2838458717 / 40000000000
    norm_num
  · change (1:ℝ) ≤ 4746275807 / 50000000 ∧ (1:ℝ)/16 ≤ 35480626367 / 500000000000
    norm_num
  · change (1:ℝ) ≤ 4983197589 / 50000000 ∧ (1:ℝ)/16 ≤ 70958156803 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 1047498967 / 10000000 ∧ (1:ℝ)/16 ≤ 70954839033 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 10617555181 / 100000000 ∧ (1:ℝ)/16 ≤ 70953910037 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 2753698099 / 25000000 ∧ (1:ℝ)/16 ≤ 70951323891 / 1000000000000
    norm_num
  · change (1:ℝ) ≤ 13278914069 / 100000000 ∧ (1:ℝ)/16 ≤ 35475574057 / 500000000000
    norm_num
  · change (1:ℝ) ≤ 4163104971 / 25000000 ∧ (1:ℝ)/16 ≤ 14190182959 / 200000000000
    norm_num

private theorem net_upper : net ≤ 0.66721 * (1 / 1024) := by
  norm_num [net, sourceBase, sourceGain, fee, debit, onset, shape, correction,
    budgetRatio, sum_range_succ]

private theorem total_scale :
    (2:ℝ)^13471 * (1 / 2^13481) = 1 / 1024 := by
  rw [show (13481:ℕ) = 13471 + 10 by decide, pow_add, ← mul_div_assoc,
    div_eq_div_iff (by positivity) (by norm_num), mul_one, one_mul,
    show (1024:ℝ) = 2^10 by norm_num]

private theorem concentration_scale :
    (512:ℝ) * (1 / 2^13481) ≤ 1 / 16 * 2^753 / 3^8972 := by
  rw [show (1:ℝ) / 16 * 2^753 = 2^749 by norm_num, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), ← pow_add]
  exact_mod_cast (show (512:ℕ) * 3^8972 ≤ 2^(749+13481) by decide +kernel)

def weights_of_shell {Y : Finset ℕ} (count : 2^13471 ≤ Y.card)
    (size : ∀ y ∈ Y, 0 < y ∧ y ≤ 2^14234)
    (mult : ∀ r : ℕ, (Y.filter (fun y => y % modulus = r)).card ≤ 512) :
    Weights Y where
  ticket := fun _ _ => 1 / 2^13481
  pos := by intros; positivity
  total := by
    intro _
    rw [sum_const, nsmul_eq_mul]
    have hn : (2:ℝ)^13471 ≤ Y.card := by exact_mod_cast count
    apply net_upper.trans
    rw [← total_scale]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hn (by positivity)) (by norm_num)
  point := by
    intro i y hy
    obtain ⟨hpos, hu⟩ := size y hy
    have hp : (0:ℝ) < y := by exact_mod_cast hpos
    have hh : (y:ℝ) ≤ 2^14234 := by exact_mod_cast hu
    have hm : 0 ≤ sourceMass y := by unfold sourceMass; positivity
    refine le_trans ?_ (le_mul_of_one_le_left hm (paper_caps i).1)
    rw [sourceMass, div_le_div_iff₀ (by positivity) hp, one_mul, ← pow_add]
    exact hh
  residue := by
    intro i r
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : ((Y.filter (fun y => y % modulus = r)).card : ℝ) ≤ 512 := by
      exact_mod_cast mult r
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1:ℝ) / 2^13481)).trans
      (concentration_scale.trans ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (paper_caps i).2 (by positivity)) (by positivity)

/-! Explicit large odd units. Each reaches its first smaller odd iterate
after exactly 746 shortcut steps. Later iterates are unrestricted. -/

def base : ℕ := 2^14233 + (13 * 2^746 - 1) / 3

def stride : ℕ := 6 * 2^746

def sample (n : ℕ) : ℕ := base + stride * n

def child (n : ℕ) : ℕ := (3 * 2^13487 + 13) + 18 * n

def sampleSet : Finset ℕ := (range (2^13471)).image sample

private theorem stride_ne : stride ≠ 0 := by unfold stride; positivity

private theorem sample_injective : Function.Injective sample := by
  intro x y he
  unfold sample at he
  exact mul_left_cancel₀ stride_ne (Nat.add_left_cancel he)

theorem sample_count : sampleSet.card = 2^13471 := by
  rw [sampleSet, card_image_of_injective _ sample_injective, card_range]

private theorem sample_mod (n : ℕ) (hn : n < 2^13471) :
    sample n % modulus = base % modulus + stride * n := by
  have hh : base % modulus + stride * n < modulus := by
    refine lt_of_le_of_lt (Nat.add_le_add le_rfl (Nat.mul_le_mul_left stride hn.le)) ?_
    unfold base modulus stride
    decide +kernel
  have h : stride * n < modulus := (Nat.le_add_left _ _).trans_lt hh
  rw [sample, Nat.add_mod, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hh]

theorem sample_distinct (x : ℕ) (hx : x ∈ sampleSet) (y : ℕ) (hy : y ∈ sampleSet)
    (he : x % modulus = y % modulus) : x = y := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  rw [sample_mod a (mem_range.mp ha), sample_mod b (mem_range.mp hb)] at he
  exact congrArg sample (mul_left_cancel₀ stride_ne (Nat.add_left_cancel he))

theorem sample_size (y : ℕ) (hy : y ∈ sampleSet) :
    2^14233 ≤ y ∧ y ≤ 2^14234 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  unfold sample
  constructor
  · unfold base
    exact (Nat.le_add_right (2^14233) ((13 * 2^746 - 1) / 3)).trans (Nat.le_add_right _ _)
  · refine (Nat.add_le_add le_rfl (Nat.mul_le_mul_left stride (mem_range.mp ha).le)).trans ?_
    unfold base stride
    decide +kernel

theorem sample_unit (n : ℕ) : sample n % 2 = 1 ∧ sample n % 3 = 1 := by
  have h2 : stride * n % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by unfold stride; decide +kernel) _)
  have h3 : stride * n % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by unfold stride; decide +kernel) _)
  constructor
  · rw [sample, Nat.add_mod, h2, add_zero, Nat.mod_mod]
    unfold base
    decide +kernel
  · rw [sample, Nat.add_mod, h3, add_zero, Nat.mod_mod]
    unfold base
    decide +kernel

def sampleWeights : Weights sampleSet :=
  weights_of_shell sample_count.ge
    (fun y hy => ⟨lt_of_lt_of_le (by positivity) (sample_size y hy).1, (sample_size y hy).2⟩)
    (by
      intro r
      refine le_trans ?_ (by decide : (1:ℕ) ≤ 512)
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx', hr⟩ := mem_filter.mp hx
      obtain ⟨hy', hs⟩ := mem_filter.mp hy
      exact sample_distinct x hx' y hy' (hr.trans hs.symm))

theorem sample_high (y : ℕ) (hy : y ∈ sampleSet) : 2^14233 ≤ y ∧ y % 2 = 1 := by
  refine ⟨(sample_size y hy).1, ?_⟩
  obtain ⟨n,_,rfl⟩ := mem_image.mp hy
  exact (sample_unit n).1

/-- All the weights are realized here. The route would still have to
prove success and the full descent property on this specific set. -/
theorem via_sample (a : Route certifiedGrid sampleSet) :
    ∃ δ : ℝ, 1.54281805130709276 / 2^36840 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) :=
  paper_density sampleWeights a

open CollatzAP

private theorem sample_first (n : ℕ) : H (sample n) = 2^745 * child n := by
  have hbase : 3 * base + 1 = 2 * (2^745 * (3 * 2^13487 + 13)) := by
    unfold base
    decide +kernel
  have hstride : 3 * stride = 2 * (2^745 * 18) := by
    unfold stride
    decide +kernel
  have he : 3 * sample n + 1 = 2 * (2^745 * child n) := by
    rw [sample, mul_add 3 base _, add_right_comm, hbase, ← mul_assoc 3 stride n, hstride,
      child, mul_add (2^745) _ (18*n), mul_add 2 _ (2^745*(18*n))]
    simp only [mul_assoc]
  have ho : sample n % 2 ≠ 0 := by rw [(sample_unit n).1]; decide
  rw [H, if_neg ho, he]
  exact Nat.mul_div_cancel_left _ (by decide)

private theorem halve (k x j : ℕ) (hj : j ≤ k) :
    orbit j (2^k * x) = 2^(k-j) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [orbit_succ, ih (by omega), show k-j = k-(j+1)+1 by omega, pow_succ',
      mul_assoc, h_double]

theorem sample_orbit (n j : ℕ) (hj : j ≤ 745) :
    orbit (j+1) (sample n) = 2^(745-j) * child n := by
  rw [orbit_succ_first, sample_first, halve _ _ _ hj]

theorem sample_prefix (n : ℕ) (hn : n < 2^13471) (k : ℕ)
    (hk : 0 < k) (hm : k ≤ 746) (ho : orbit k (sample n) % 2 = 1) :
    k = 746 ∧ orbit k (sample n) < 2^14233 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [sample_orbit n j (by omega)] at ho ⊢
  have hj : j = 745 := by
    by_contra h
    rw [show 745-j = (745-j-1)+1 by omega, pow_succ', mul_assoc] at ho
    have hz : 2 * (2^(745-j-1) * child n) % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨_, rfl⟩
    exact (by decide : (0:ℕ) ≠ 1) (hz.symm.trans ho)
  subst j
  rw [Nat.sub_self, pow_zero, one_mul]
  refine ⟨rfl, ?_⟩
  unfold child
  refine lt_of_le_of_lt (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 18 hn.le)) ?_
  decide +kernel

/-! The two conclusions of Ridge.Terminal.clocks in D37RidgeVisit are
stated for the accelerated map on odd numbers. Convert those conclusions
to ordinary success and the shortcut descent predicate used in Offers. -/

/-- The exponent k counts the even shortcut steps after the initial odd one. -/
def Acceleration (U : ℕ → ℕ) : Prop :=
  ∀ y, Odd y → Odd (U y) ∧ ∃ k : ℕ, 3 * y + 1 = 2^(k+1) * U y

private theorem next_odd {U : ℕ → ℕ} (a : Acceleration U) {y : ℕ} (hy : Odd y) :
    ∃ d : ℕ, 0 < d ∧ orbit d y = U y ∧
      ∀ j : ℕ, 0 < j → j < d → orbit j y % 2 = 0 := by
  obtain ⟨k, hk⟩ := (a y hy).2
  have hn : y % 2 ≠ 0 := by obtain ⟨x, hx⟩ := hy; omega
  have hfirst : H y = 2^k * U y := by
    rw [H, if_neg hn, hk, pow_succ', mul_assoc]
    exact Nat.mul_div_cancel_left _ (by decide)
  refine ⟨k+1, Nat.succ_pos _, ?_, ?_⟩
  · rw [orbit_succ_first, hfirst, halve k (U y) k le_rfl, Nat.sub_self, pow_zero, one_mul]
  · intro j hj hd
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [orbit_succ_first, hfirst, halve k (U y) n (by omega),
      show k-n = (k-n-1)+1 by omega, pow_succ', mul_assoc]
    exact Nat.mod_eq_zero_of_dvd ⟨_, rfl⟩

private theorem accelerated_reachable {U : ℕ → ℕ} (a : Acceleration U)
    (m : ℕ) {y : ℕ} (hy : Odd y) : ∃ n : ℕ, orbit n y = U^[m] y := by
  induction m generalizing y with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    obtain ⟨d, _, he, _⟩ := next_odd a hy
    obtain ⟨n, hn⟩ := ih (a y hy).1
    exact ⟨n+d, by rw [orbit_add, he, hn, Function.iterate_succ_apply]⟩

theorem odd_trace {U : ℕ → ℕ} (a : Acceleration U)
    {n y : ℕ} (hy : Odd y) (hn : 0 < n) (ho : orbit n y % 2 = 1) :
    ∃ j : ℕ, 0 < j ∧ orbit n y = U^[j] y := by
  induction n using Nat.strong_induction_on generalizing y with
  | h n ih =>
    obtain ⟨d, hd, he, early⟩ := next_odd a hy
    rcases lt_trichotomy n d with h | h | h
    · exact False.elim ((by decide : (0:ℕ) ≠ 1) ((early n hn h).symm.trans ho))
    · exact ⟨1, Nat.zero_lt_one, by rw [h]; exact he⟩
    · have htail : orbit n y = orbit (n-d) (U y) := by
        rw [← he, ← orbit_add, Nat.sub_add_cancel h.le]
      rw [htail] at ho ⊢
      obtain ⟨j, _, hj⟩ := ih (n-d) (by omega) (a y hy).1 (by omega) ho
      exact ⟨j+1, Nat.succ_pos _, by rw [Function.iterate_succ_apply, hj]⟩

theorem terminal_clocks {U : ℕ → ℕ} (a : Acceleration U) {y : ℕ} (hy : Odd y)
    (clocks : (∃ j ≤ 135040, U^[j] y = 1) ∧
      ∀ j : ℕ, 0 < j → U^[j] y < 2^14233) :
    hit y ∧ ∀ n : ℕ, 0 < n → orbit n y % 2 = 1 → orbit n y < 2^14233 := by
  constructor
  · obtain ⟨j, _, hj⟩ := clocks.1
    obtain ⟨n, hn⟩ := accelerated_reachable a j hy
    exact ⟨by obtain ⟨x, hx⟩ := hy; omega,
      (CollatzDensity.terminates_iff_ordinary y).mp ⟨n, hn.trans hj⟩⟩
  · intro n hn ho
    obtain ⟨j, hj, he⟩ := odd_trace a hy hn ho
    rw [he]
    exact clocks.2 j hj

#print axioms terminal_clocks
#print axioms weights_iff
#print axioms density_of_revenue
#print axioms via_sample
#print axioms sampleWeights
#print axioms sample_prefix

end CollatzDeltaOne.PrimeTransfer.Prices.SourceProof
end
