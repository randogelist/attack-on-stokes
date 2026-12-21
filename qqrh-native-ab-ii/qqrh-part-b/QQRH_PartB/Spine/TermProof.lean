import QQRH_PartB.Spine.Rounding

namespace QQRHPrimeRootArithmetic.PartB
noncomputable section

namespace Enclosure
open Filter Topology

/-- An interval certificate for a real number. -/
def Encloses (a : Bounds) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

/-- Every returned interval is sound, including the early ones.
    At all sufficiently high precisions an interval is returned
    and both endpoints tend to the exact value. -/
structure Tracks (f : ℕ → Option Bounds) (x : ℝ) : Prop where
  sound : ∀ l : ℕ, 0 < l → ∀ a : Bounds, f l = some a → Encloses a x
  converges : ∃ a : ℕ → Bounds, (∀ᶠ l in atTop, f l = some (a l)) ∧
    Tendsto (fun l => ((a l).lo : ℝ)) atTop (𝓝 x) ∧
    Tendsto (fun l => ((a l).hi : ℝ)) atTop (𝓝 x)

section
variable {f : ℕ → Option Bounds} {x : ℝ} {s : ℕ}

private theorem trial_of_some (s : ℕ) {j : ℕ} {a : Bounds}
    (hf : f (2 ^ j) = some a) :
    trial s f j = (if a.hi - a.lo ≤ 1 / (s : ℚ) then
      some ⌊(s : ℚ) * (a.lo + a.hi) / 2 + 1 / 2⌋ else none) := by
  unfold trial
  rw [hf] <;> rfl

theorem Tracks.succeeds (h : Tracks f x) (hs : 0 < s) : Enclosure.succeeds s f := by
  obtain ⟨a, ha, hlo, hhi⟩ := h.converges
  have he : ∀ᶠ l in atTop, ((a l).hi : ℝ) - ((a l).lo : ℝ) < 1 / (s : ℝ) :=
    (hhi.sub hlo).eventually (gt_mem_nhds (by rw [sub_self]; positivity))
  obtain ⟨j, hj⟩ := eventually_atTop.1 (ha.and he)
  obtain ⟨hf, hw⟩ := hj (2 ^ j) (Nat.lt_two_pow_self.le)
  have hwq : (a (2 ^ j)).hi - (a (2 ^ j)).lo ≤ 1 / (s : ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hw.le
  refine ⟨j, ?_⟩
  rw [trial_of_some s hf, if_pos hwq] <;> rfl

private theorem floor_error (a : Bounds) (ha : Encloses a x)
    (hs : 0 < s) (hw : a.hi - a.lo ≤ 1 / (s : ℚ)) :
    |(⌊(s : ℚ) * (a.lo + a.hi) / 2 + 1 / 2⌋ : ℝ) - (s : ℝ) * x| ≤ 1 := by
  let r : ℚ := (s : ℚ) * (a.lo + a.hi) / 2 + 1 / 2
  have h₁ := (Rat.cast_le (K := ℝ)).mpr (Int.floor_le r)
  have h₂ := (Rat.cast_lt (K := ℝ)).mpr (Int.lt_floor_add_one r)
  simp only [Rat.cast_intCast, Rat.cast_add, Rat.cast_one] at h₁ h₂
  have hr : (r : ℝ) = (s : ℝ) * ((a.lo : ℝ) + (a.hi : ℝ)) / 2 + 1 / 2 := by
    unfold r
    push_cast <;> rfl
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hw' := (Rat.cast_le (K := ℝ)).mpr hw
  push_cast at hw'
  have hw'' := (le_div_iff₀ hs').mp hw'
  have hl := mul_le_mul_of_nonneg_left ha.1 hs'.le
  have hu := mul_le_mul_of_nonneg_left ha.2 hs'.le
  change |(⌊r⌋ : ℝ) - (s : ℝ) * x| ≤ 1
  rw [hr] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Tracks.accurate (h : Tracks f x) (hs : 0 < s) :
    QQRHPrimeRootArithmetic.PartB.accurate s f x := by
  have hok := h.succeeds hs
  refine ⟨hok, ?_⟩
  obtain ⟨j, hj, _⟩ := rounded_first s f hok
  simp only [trial, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at hj
  obtain ⟨a, hef, hw, heq⟩ := hj
  rw [← heq]
  exact floor_error a (h.sound (2 ^ j) (by positivity) a hef) hs hw
end

/-! The two consecutive arctangent sums in §04 enclose their common limit. -/
theorem machinIdentity :
    16 * Real.arctan (1/5) - 4 * Real.arctan (1/239) = Real.pi := by
  rw [one_div, one_div]
  linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

theorem atanTracks (x : ℚ) (hx : 0 < x) (hx1 : x < 1) :
    Tracks (fun l => some (atanBounds l x)) (Real.arctan (x : ℝ)) := by
  have h₀ : 0 < (x : ℝ) := by exact_mod_cast hx
  have h₁ : (x : ℝ) < 1 := by exact_mod_cast hx1
  have hnorm : ‖(x : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos h₀]
  let t (i : ℕ) : ℝ := (x : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
  have ha : Antitone t := by
    intro i j hij
    dsimp only [t]
    refine div_le_div₀ ?_ ?_ ?_ ?_
    · positivity
    · exact pow_le_pow_of_le_one h₀.le h₁.le (by omega)
    · positivity
    · have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith only [hij']
  have ht : Tendsto
      (fun l => ∑ i ∈ Finset.range l, (-1 : ℝ) ^ i * t i)
      atTop (𝓝 (Real.arctan (x : ℝ))) := by
    simpa only [t, ← mul_div_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using (Real.hasSum_arctan hnorm).tendsto_sum_nat
  have hc (l : ℕ) : (atanPartial l x : ℝ) =
      ∑ i ∈ Finset.range l, (-1 : ℝ) ^ i * t i := by
    unfold atanPartial
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [t]
    ring
  constructor
  · intro l _ a he
    have he' : atanBounds l x = a := Option.some.inj he
    subst a
    dsimp only [Encloses, atanBounds]
    simp only [Rat.cast_min, Rat.cast_max, hc]
    have lower := ha.alternating_series_le_tendsto ht
    have upper := ha.tendsto_le_alternating_series ht
    let k := l / 2
    have hparity : l = 2 * k ∨ l = 2 * k + 1 := by
      unfold k
      omega
    rcases hparity with h | h
    · rw [h]
      exact ⟨(min_le_left _ _).trans (lower k), (upper k).trans (le_max_right _ _)⟩
    · rw [h, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact ⟨(min_le_right _ _).trans (lower (k + 1)), (upper k).trans (le_max_left _ _)⟩
  · have hs : Tendsto (fun l => (atanPartial l x : ℝ))
        atTop (𝓝 (Real.arctan (x : ℝ))) := by
      simp only [hc]
      exact ht
    have hstep : Tendsto (fun l : ℕ => l + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
    have hs' : Tendsto (fun l => (atanPartial (l + 1) x : ℝ))
        atTop (𝓝 (Real.arctan (x : ℝ))) := hs.comp hstep
    refine ⟨fun l => atanBounds l x, Eventually.of_forall (fun _ => rfl), ?_, ?_⟩
    · simpa only [atanBounds, Rat.cast_min, inf_idem] using hs.min hs'
    · simpa only [atanBounds, Rat.cast_max, sup_idem] using hs.max hs'

section
def Ends (a : ℕ → Bounds) (x : ℝ) : Prop :=
  Tendsto (fun l => ((a l).lo : ℝ)) atTop (𝓝 x) ∧
  Tendsto (fun l => ((a l).hi : ℝ)) atTop (𝓝 x)

variable {a b : Bounds} {x y : ℝ} {f g : ℕ → Option Bounds}

theorem pointTracks (q : ℚ) : Tracks (fun _ => some (point q)) (q : ℝ) := by
  constructor
  · intro l _ c hc
    cases hc
    exact ⟨le_rfl, le_rfl⟩
  · exact ⟨fun _ => point q, Eventually.of_forall fun _ => rfl,
      tendsto_const_nhds, tendsto_const_nhds⟩

theorem Tracks.lift (hx : Tracks f x)
    (F : ℕ → Bounds → Option Bounds)
    (hs : ∀ l, 0 < l → ∀ u v, Encloses u x → F l u = some v → Encloses v y)
    (hc : ∀ u, Ends u x → ∃ v : ℕ → Bounds,
      (∀ᶠ l in atTop, F l (u l) = some (v l)) ∧ Ends v y) :
    Tracks (fun l => (f l).bind (F l)) y := by
  constructor
  · intro l hl z hz
    obtain ⟨u, hu, he⟩ := Option.bind_eq_some_iff.mp hz
    exact hs l hl u z (hx.sound l hl u hu) he
  · obtain ⟨u, hu, ht⟩ := hx.converges
    obtain ⟨v, hv, he⟩ := hc u ht
    refine ⟨v, ?_, he⟩
    filter_upwards [hu, hv] with l h₁ h₂
    simpa [h₁] using h₂

theorem Tracks.combine (hx : Tracks f x) (hy : Tracks g y) {z : ℝ}
    (F : Bounds → Bounds → Bounds)
    (hs : ∀ u v, Encloses u x → Encloses v y → Encloses (F u v) z)
    (hc : ∀ u v, Ends u x → Ends v y → Ends (fun l => F (u l) (v l)) z) :
    Tracks (fun l => do
      let u ← f l
      let v ← g l
      some (F u v)) z := by
  constructor
  · intro l hl w hw
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hw
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    exact hs _ _ (hx.sound l hl u hu) (hy.sound l hl v hv)
  · obtain ⟨u, hu, htu⟩ := hx.converges
    obtain ⟨v, hv, htv⟩ := hy.converges
    refine ⟨fun l => F (u l) (v l), ?_, hc u v htu htv⟩
    filter_upwards [hu, hv] with l h₁ h₂
    simp [h₁, h₂]

theorem Tracks.sub (hx : Tracks f x) (hy : Tracks g y) :
    Tracks (fun l => do
      let u ← f l
      let v ← g l
      some (Enclosure.sub u v)) (x - y) := by
  refine hx.combine hy Enclosure.sub ?_ ?_
  · intro u v hu hv
    simp only [Encloses, Enclosure.sub, add, neg, Rat.cast_add, Rat.cast_neg]
    exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  · intro u v hu hv
    simp only [Ends, Enclosure.sub, add, neg, Rat.cast_add, Rat.cast_neg, sub_eq_add_neg]
    exact ⟨hu.1.add hv.2.neg, hu.2.add hv.1.neg⟩

theorem Tracks.neg (hx : Tracks f x) :
    Tracks (fun l => (f l).bind (fun u => some (Enclosure.neg u))) (-x) := by
  refine hx.lift (fun _ u => some (Enclosure.neg u)) ?_ ?_
  · intro l _ u v hu hv
    cases hv
    simp only [Encloses, Enclosure.neg, Rat.cast_neg]
    exact ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
  · intro u hu
    refine ⟨fun l => Enclosure.neg (u l), Eventually.of_forall fun _ => rfl, ?_⟩
    simp only [Ends, Enclosure.neg, Rat.cast_neg]
    exact ⟨hu.2.neg, hu.1.neg⟩

private theorem factor_bounds {l u r : ℝ} (hl : l ≤ r) (hu : r ≤ u) (t : ℝ) :
    min (l * t) (u * t) ≤ r * t ∧ r * t ≤ max (l * t) (u * t) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl ht),
      (mul_le_mul_of_nonneg_right hu ht).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu ht),
      (mul_le_mul_of_nonpos_right hl ht).trans (le_max_left _ _)⟩

theorem Encloses.mul (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (Enclosure.mul a b) (x * y) := by
  have hw := factor_bounds ha.1 ha.2 y
  have hl := factor_bounds hb.1 hb.2 (a.lo : ℝ)
  have hu := factor_bounds hb.1 hb.2 (a.hi : ℝ)
  rw [mul_comm (b.lo : ℝ) (a.lo : ℝ), mul_comm (b.hi : ℝ) (a.lo : ℝ),
    mul_comm y (a.lo : ℝ)] at hl
  rw [mul_comm (b.lo : ℝ) (a.hi : ℝ), mul_comm (b.hi : ℝ) (a.hi : ℝ),
    mul_comm y (a.hi : ℝ)] at hu
  simp only [Encloses, Enclosure.mul, Rat.cast_mul, Rat.cast_min, Rat.cast_max]
  exact ⟨(min_le_min hl.1 hu.1).trans hw.1, hw.2.trans (max_le_max hl.2 hu.2)⟩

theorem Ends.mul {u v : ℕ → Bounds} (ha : Ends u x) (hb : Ends v y) :
    Ends (fun l => Enclosure.mul (u l) (v l)) (x * y) := by
  have w := ha.1.mul hb.1
  have r := ha.1.mul hb.2
  have s := ha.2.mul hb.1
  have t := ha.2.mul hb.2
  simp only [Ends, Enclosure.mul, Rat.cast_mul, Rat.cast_min, Rat.cast_max]
  constructor
  · simpa using (w.min r).min (s.min t)
  · simpa using (w.max r).max (s.max t)

theorem Tracks.mul (hx : Tracks f x) (hy : Tracks g y) :
    Tracks (fun l => do
      let u ← f l
      let v ← g l
      some (Enclosure.mul u v)) (x * y) :=
  hx.combine hy Enclosure.mul (fun _ _ ha hb => ha.mul hb) (fun _ _ ha hb => ha.mul hb)

theorem divide_sound (ha : Encloses a x) (hb : Encloses b y)
    {c : Bounds} (hc : divide a b = some c) : Encloses c (x / y) := by
  unfold divide at hc
  split at hc
  next h =>
    cases hc
    have h' : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast h
    have hi : Encloses ⟨1 / b.hi, 1 / b.lo⟩ (1 / y) := by
      simp only [Encloses, Rat.cast_div, Rat.cast_one]
      exact ⟨one_div_le_one_div_of_le (h'.trans_le hb.1) hb.2,
        one_div_le_one_div_of_le h' hb.1⟩
    simpa only [div_eq_mul_inv, one_mul] using ha.mul hi
  next => contradiction

theorem divide_limit {u v : ℕ → Bounds} (hu : Ends u x) (hv : Ends v y) (hy : 0 < y) :
    ∃ w : ℕ → Bounds, (∀ᶠ l in atTop, divide (u l) (v l) = some (w l)) ∧ Ends w (x / y) := by
  let r : ℕ → Bounds := fun l => ⟨1 / (v l).hi, 1 / (v l).lo⟩
  have hr : Ends r (1 / y) := by
    simp only [Ends, r, Rat.cast_div, Rat.cast_one]
    exact ⟨tendsto_const_nhds.div hv.2 hy.ne', tendsto_const_nhds.div hv.1 hy.ne'⟩
  refine ⟨fun l => mul (u l) (r l), ?_, ?_⟩
  · filter_upwards [hv.1.eventually (lt_mem_nhds hy)] with l hl
    have hq : 0 < (v l).lo := by exact_mod_cast (show 0 < ((v l).lo : ℝ) from hl)
    simp [divide, hq, r]
  · simpa only [div_eq_mul_inv, one_mul] using hu.mul hr

theorem Tracks.div (hx : Tracks f x) (hy : Tracks g y) (hy' : 0 < y) :
    Tracks (fun l => do
      let u ← f l
      let v ← g l
      divide u v) (x / y) := by
  constructor
  · intro l hl w hw
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, v, hv, hd⟩ := hw
    exact divide_sound (hx.sound _ hl _ hu) (hy.sound _ hl _ hv) hd
  · obtain ⟨u, hu, htu⟩ := hx.converges
    obtain ⟨v, hv, htv⟩ := hy.converges
    obtain ⟨w, hw, htw⟩ := divide_limit (u := u) (v := v) (x := x) (y := y) htu htv hy'
    refine ⟨w, ?_, htw⟩
    filter_upwards [hu, hv, hw] with l h₁ h₂ h₃
    simpa [h₁, h₂] using h₃
end

/-! The series for log p and the geometric majorant of its omitted terms. -/
private def logRatio (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) + 1)

private def logSummand (z : ℝ) (i : ℕ) : ℝ :=
  2 * (z ^ (2 * i + 1) / (2 * (i : ℝ) + 1))

private theorem logSeries (p : ℕ) (hp : 2 ≤ p) :
    HasSum (logSummand (logRatio p)) (Real.log p) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs := Real.hasSum_log_one_add (show 0 ≤ (p : ℝ) - 1 by linarith)
  rw [show 1 + ((p : ℝ) - 1) = p by ring,
      show (p : ℝ) - 1 + 2 = (p : ℝ) + 1 by ring] at hs
  convert! hs using 1
  funext i
  simp only [logSummand, logRatio, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  ring

private theorem logLower (p l : ℕ) :
    ((logBounds l p).lo : ℝ) =
      ∑ i ∈ Finset.range l, logSummand (logRatio p) i := by
  simp only [logBounds, logSummand, logRatio]
  push_cast
  rw [Finset.mul_sum]

private theorem logUpper (p l : ℕ) :
    ((logBounds l p).hi : ℝ) =
      (∑ i ∈ Finset.range l, logSummand (logRatio p) i) +
        logSummand (logRatio p) l * (1 - (logRatio p) ^ 2)⁻¹ := by
  simp only [logBounds, logSummand, logRatio]
  push_cast
  rw [Finset.mul_sum]
  -- The omitted tail has a product in its denominator.
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem logTailTerm (z : ℝ) (hz : 0 ≤ z) (l i : ℕ) :
    logSummand z (i + l) ≤ logSummand z l * (z ^ 2) ^ i := by
  unfold logSummand
  rw [show 2 * (i + l) + 1 = (2 * l + 1) + 2 * i by omega, pow_add, pow_mul]
  push_cast
  calc
    _ ≤ 2 * (z ^ (2 * l + 1) * (z ^ 2) ^ i / (2 * (l : ℝ) + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ = _ := by ring

theorem logTracks (p : ℕ) (hp : 2 ≤ p) :
    Tracks (fun l => some (logBounds l p)) (Real.log p) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hz : 0 ≤ logRatio p := by
    unfold logRatio
    exact div_nonneg (by linarith) (by positivity)
  have hz' : logRatio p < 1 := by
    unfold logRatio
    rw [div_lt_one (show 0 < (p : ℝ) + 1 by positivity)]
    linarith
  have hs := logSeries p hp
  constructor
  · intro l _ a ha
    obtain rfl := Option.some.inj ha
    unfold Encloses
    rw [logLower, logUpper]
    constructor
    · refine sum_le_hasSum _ ?_ hs
      intro i _
      unfold logSummand
      positivity
    · have hq : (logRatio p) ^ 2 < 1 := by
        rw [sq]
        exact (mul_le_of_le_one_left hz hz'.le).trans_lt hz'
      have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg _) hq).mul_left
        (logSummand (logRatio p) l)
      have htail := (hasSum_nat_add_iff' l).mpr hs
      have hbound := hasSum_le (logTailTerm _ hz l) htail hgeom
      exact sub_le_iff_le_add'.mp hbound
  · refine ⟨fun l => logBounds l p, Eventually.of_forall (fun _ => rfl), ?_, ?_⟩
    · simp only [logLower]
      exact hs.tendsto_sum_nat
    · simp only [logUpper]
      simpa only [zero_mul, add_zero] using
        hs.tendsto_sum_nat.add
          (hs.summable.tendsto_atTop_zero.mul_const (1 - (logRatio p) ^ 2)⁻¹)

/-!
The exponential interval for nonnegative arguments. The first omitted
term controls the tail, even along a convergent sequence of arguments.
-/
private theorem exp_series (r : ℝ) :
    HasSum (fun i : ℕ => r ^ i / (Nat.factorial i : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

private theorem exp_upper (l : ℕ) (r : ℝ) (hr : 0 ≤ r) (hl : r < (l : ℝ) + 1) :
    Real.exp r ≤ (∑ i ∈ Finset.range l, r ^ i / (Nat.factorial i : ℝ)) +
      (r ^ l / (Nat.factorial l : ℝ)) / (1 - r / ((l : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun i => r ^ i / (Nat.factorial i : ℝ)
  let q := r / ((l : ℝ) + 1)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one (by positivity : 0 < (l : ℝ) + 1)).mpr hl
  have step (n : ℕ) : f (n + 1) = f n * (r / ((n : ℝ) + 1)) := by
    simp only [f, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_succ, div_mul_div_comm]
    rw [mul_comm ((n : ℝ) + 1)]
  have major (i : ℕ) : f (i + l) ≤ f l * q ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add]
      change f ((i + l) + 1) ≤ f l * q ^ (i + 1)
      rw [step, pow_succ, ← mul_assoc]
      have hratio : r / (((i + l : ℕ) : ℝ) + 1) ≤ q := by
        apply div_le_div_of_nonneg_left hr (show 0 < (l : ℝ) + 1 by positivity)
        rw [Nat.cast_add]
        have hnn : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith
      have hf : 0 ≤ f l := by unfold f; positivity
      exact mul_le_mul ih hratio (by positivity) (mul_nonneg hf (pow_nonneg hq i))
  have hs : HasSum (fun i => f (i + l)) (Real.exp r - ∑ i ∈ Finset.range l, f i) :=
    (hasSum_nat_add_iff' (f := f) l).mpr (exp_series r)
  have ht := hasSum_le major hs ((hasSum_geometric_of_lt_one hq hq').mul_left (f l))
  change Real.exp r ≤ (∑ i ∈ Finset.range l, f i) + f l / (1 - q)
  rw [add_comm, ← sub_le_iff_le_add, div_eq_mul_inv]
  exact ht

theorem expNonneg_sound (l : ℕ) (hl : 0 < l) (x : ℚ) (hx : 0 ≤ x)
    (a : Bounds) (ha : expNonneg l x = some a) : Encloses a (Real.exp (x : ℝ)) := by
  clear hl
  unfold expNonneg at ha
  split at ha
  · rename_i h
    have he := Option.some.inj ha
    subst a
    have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
    have h' : (x : ℝ) < (l : ℝ) + 1 := by exact_mod_cast h
    dsimp only [Encloses]
    push_cast
    exact ⟨Real.sum_le_exp_of_nonneg hx' l, exp_upper l _ hx' h'⟩
  · cases ha

theorem expNonneg_limit (x : ℕ → ℚ) (z : ℝ) (hx : ∀ l, 0 ≤ x l)
    (ht : Tendsto (fun l => (x l : ℝ)) atTop (𝓝 z)) :
    ∃ a : ℕ → Bounds, (∀ᶠ l in atTop, expNonneg l (x l) = some (a l)) ∧
      Tendsto (fun l => ((a l).lo : ℝ)) atTop (𝓝 (Real.exp z)) ∧
      Tendsto (fun l => ((a l).hi : ℝ)) atTop (𝓝 (Real.exp z)) := by
  let a : ℕ → Bounds := fun l =>
    let v := ∑ i ∈ Finset.range l, (x l) ^ i / (Nat.factorial i : ℚ)
    let w := ((x l) ^ l / (Nat.factorial l : ℚ)) / (1 - x l / ((l : ℚ) + 1))
    ⟨v, v + w⟩
  have hratio : Tendsto (fun l => (x l : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [← div_eq_mul_one_div, mul_zero] using
      ht.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hvalid : ∀ᶠ l in atTop, expNonneg l (x l) = some (a l) := by
    filter_upwards [hratio.eventually (gt_mem_nhds zero_lt_one)] with l hl
    have hl' : (x l : ℝ) < (l : ℝ) + 1 :=
      (div_lt_one (by positivity : 0 < (l : ℝ) + 1)).mp hl
    have hq : x l < (l : ℚ) + 1 := by exact_mod_cast hl'
    simp only [expNonneg, if_pos hq, a]
  have hx' (l : ℕ) : 0 ≤ (x l : ℝ) := by exact_mod_cast hx l
  have hnum : Tendsto (fun l => (x l : ℝ) ^ l / (Nat.factorial l : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (exp_series (z + 1)).summable.tendsto_atTop_zero ?_ ?_
    · filter_upwards with l
      exact div_nonneg (pow_nonneg (hx' l) l) (Nat.cast_nonneg _)
    · filter_upwards [ht.eventually (gt_mem_nhds (show z < z + 1 by linarith))] with l hl
      have hxl : (x l : ℝ) < z + 1 := hl
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hx' l) hxl.le l) (Nat.cast_nonneg _)
  have hden : Tendsto (fun l => 1 - (x l : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  have hwidth : Tendsto (fun l => ((a l).hi : ℝ) - ((a l).lo : ℝ)) atTop (𝓝 0) := by
    have heq : (fun l => ((a l).hi : ℝ) - ((a l).lo : ℝ)) =
        (fun l => ((x l : ℝ) ^ l / (Nat.factorial l : ℝ)) /
          (1 - (x l : ℝ) / ((l : ℝ) + 1))) := by
      funext l
      dsimp only [a]
      push_cast
      ring
    rw [heq]
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  have henc : ∀ᶠ l in atTop, Encloses (a l) (Real.exp (x l : ℝ)) := by
    filter_upwards [hvalid, eventually_gt_atTop 0] with l ha hl
    exact expNonneg_sound l hl (x l) (hx l) (a l) ha
  have hleft : Tendsto
      (fun l => Real.exp (x l : ℝ) - (((a l).hi : ℝ) - ((a l).lo : ℝ)))
      atTop (𝓝 (Real.exp z)) := by
    simpa only [sub_zero] using ht.rexp.sub hwidth
  have hlo : Tendsto (fun l => ((a l).lo : ℝ)) atTop (𝓝 (Real.exp z)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft ht.rexp ?_ ?_
    · filter_upwards [henc] with l hl
      linarith [hl.2]
    · filter_upwards [henc] with l hl
      exact hl.1
  refine ⟨a, hvalid, hlo, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hwidth.add hlo

/-!
For signed arguments the algorithm computes either a positive exponential
or its reciprocal. At a zero limit both candidates tend to one, so the
sign is allowed to change arbitrarily often.
-/
theorem expPoint_sound (l : ℕ) (hl : 0 < l) (q : ℚ) (a : Bounds)
    (ha : expPoint l q = some a) : Encloses a (Real.exp (q : ℝ)) := by
  by_cases h : q < 0
  · simp only [expPoint, if_pos h, Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
    obtain ⟨b, he, hd⟩ := ha
    have hb := expNonneg_sound l hl (-q) (neg_nonneg.mpr h.le) b he
    have hone : Encloses (point 1) (1 : ℝ) := by simp [Encloses, point]
    simpa only [Rat.cast_neg, Real.exp_neg, one_div, inv_inv] using divide_sound hone hb hd
  · exact expNonneg_sound l hl q (le_of_not_gt h) a (by simpa [expPoint, h] using ha)

private theorem expSwitch {q : ℕ → ℚ} {z : ℝ} {a b : ℕ → ℝ}
    (ht : Tendsto (fun l => (q l : ℝ)) atTop (𝓝 z))
    (ha : Tendsto a atTop (𝓝 (Real.exp |z|)))
    (hb : Tendsto b atTop (𝓝 (1 / Real.exp |z|))) :
    Tendsto (fun l => if q l < 0 then b l else a l) atTop (𝓝 (Real.exp z)) := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [abs_of_neg hz, Real.exp_neg, one_div, inv_inv] at hb
    refine hb.congr' ?_
    filter_upwards [ht.eventually (gt_mem_nhds hz)] with l hl
    have hq : q l < 0 := by exact_mod_cast (show (q l : ℝ) < 0 from hl)
    exact (if_pos hq).symm
  · subst z
    simp only [abs_zero, Real.exp_zero, div_one] at ha hb ⊢
    exact hb.if' (p := fun l => q l < 0) ha
  · rw [abs_of_pos hz] at ha
    refine ha.congr' ?_
    filter_upwards [ht.eventually (lt_mem_nhds hz)] with l hl
    have hq : 0 < q l := by exact_mod_cast (show 0 < (q l : ℝ) from hl)
    exact (if_neg (not_lt.mpr hq.le)).symm

theorem expPoint_limit (q : ℕ → ℚ) (z : ℝ)
    (ht : Tendsto (fun l => (q l : ℝ)) atTop (𝓝 z)) :
    ∃ a : ℕ → Bounds, (∀ᶠ l in atTop, expPoint l (q l) = some (a l)) ∧
      Ends a (Real.exp z) := by
  have ht' : Tendsto (fun l => ((|q l| : ℚ) : ℝ)) atTop (𝓝 |z|) := by
    simpa only [Rat.cast_abs] using ht.abs
  obtain ⟨a, ha, hlo, hhi⟩ :=
    expNonneg_limit (fun l => |q l|) |z| (fun l => abs_nonneg _) ht'
  have hone : Ends (fun _ => point 1) (1 : ℝ) := by
    simp only [Ends, point, Rat.cast_one]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  have hends : Ends a (Real.exp |z|) := ⟨hlo, hhi⟩
  obtain ⟨b, hb, hb'⟩ := divide_limit hone hends (Real.exp_pos _)
  let w : ℕ → Bounds := fun l => if q l < 0 then b l else a l
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [ha, hb] with l he hd
    by_cases h : q l < 0
    · rw [abs_of_neg h] at he
      simpa [w, expPoint, h, he] using hd
    · rw [abs_of_nonneg (le_of_not_gt h)] at he
      simp [w, expPoint, h, he]
  · constructor
    · refine (expSwitch ht hlo hb'.1).congr' (Eventually.of_forall fun l => ?_)
      dsimp only [w]
      split <;> rfl
    · refine (expSwitch ht hhi hb'.2).congr' (Eventually.of_forall fun l => ?_)
      dsimp only [w]
      split <;> rfl

theorem expPointTracks (z : ℚ) :
    Tracks (fun l => expPoint l z) (Real.exp (z : ℝ)) := by
  constructor
  · exact fun l hl a ha => expPoint_sound l hl z a ha
  · exact expPoint_limit (fun _ => z) (z : ℝ) tendsto_const_nhds

theorem Tracks.exp {f : ℕ → Option Bounds} {x : ℝ} (hf : Tracks f x) :
    Tracks (fun l => (f l).bind (expBounds l)) (Real.exp x) := by
  refine hf.lift expBounds ?_ ?_
  · intro l hl u v hu hv
    simp only [expBounds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ := hv
    exact ⟨(expPoint_sound l hl u.lo a ha).1.trans (Real.exp_le_exp.mpr hu.1),
      (Real.exp_le_exp.mpr hu.2).trans (expPoint_sound l hl u.hi b hb).2⟩
  · intro u hu
    obtain ⟨a, ha, ha'⟩ := expPoint_limit (fun l => (u l).lo) x hu.1
    obtain ⟨b, hb, hb'⟩ := expPoint_limit (fun l => (u l).hi) x hu.2
    refine ⟨fun l => ⟨(a l).lo, (b l).hi⟩, ?_, ha'.1, hb'.2⟩
    filter_upwards [ha, hb] with l hlo hhi
    simp [expBounds, hlo, hhi]

/-! Exact bisection and convergence for the two moving square-root arguments. -/
private def SqrtBox (q : ℚ) (a : Bounds) (r : ℚ) : Prop :=
  0 ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.lo ^ 2 ≤ q ∧ q ≤ a.hi ^ 2 ∧ a.hi - a.lo ≤ r

private theorem bisectBox {q r : ℚ} {a : Bounds} (ha : SqrtBox q a r) :
    let c := (a.lo + a.hi) / 2
    SqrtBox q (if c ^ 2 = q then point c
      else if c ^ 2 < q then ⟨c, a.hi⟩ else ⟨a.lo, c⟩) (r * (1/2)) := by
  obtain ⟨h0, hab, hl, hu, hw⟩ := ha
  dsimp only
  split
  · rename_i he
    dsimp only [SqrtBox, point]
    exact ⟨by linarith, le_rfl, he.le, he.ge, by linarith⟩
  · split
    · rename_i he
      dsimp only [SqrtBox]
      exact ⟨by linarith, by linarith, he.le, hu, by linarith⟩
    · rename_i he
      dsimp only [SqrtBox]
      exact ⟨h0, by linarith, hl, le_of_not_gt he, by linarith⟩

private theorem sqrtPointBox (q : ℚ) (hq : 0 ≤ q) (l : ℕ) :
    SqrtBox q (sqrtPoint q l) (max 1 q * (1/2) ^ l) := by
  induction l with
  | zero =>
    rw [sqrtPoint]
    dsimp only [SqrtBox]
    have hm : 1 ≤ max 1 q := le_max_left _ _
    have hm' : q ≤ max 1 q := le_max_right _ _
    refine ⟨le_rfl, hq.trans hm', by simpa using hq, ?_, by simp⟩
    rw [sq]
    exact hm'.trans (le_mul_of_one_le_left (hq.trans hm') hm)
  | succ l ih =>
    rw [pow_succ (1/2 : ℚ) l, ← mul_assoc, sqrtPoint]
    exact bisectBox ih

private theorem sqrtPointBounds (q : ℚ) (hq : 0 ≤ q) (l : ℕ) :
    Encloses (sqrtPoint q l) (Real.sqrt (q : ℝ)) ∧
    ((sqrtPoint q l).hi : ℝ) - ((sqrtPoint q l).lo : ℝ) ≤
      max 1 (q : ℝ) * (1/2 : ℝ) ^ l := by
  obtain ⟨h0, hab, hl, hu, hw⟩ := sqrtPointBox q hq l
  refine ⟨⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · exact_mod_cast hl
  · exact_mod_cast h0.trans hab
  · exact_mod_cast hu
  · simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_pow, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_mono (K := ℝ)) hw

private theorem sqrtPointEnds {a : ℕ → ℚ} {x : ℝ}
    (ha : Tendsto (fun l => (a l : ℝ)) atTop (𝓝 x)) (hx : 0 < x) :
    Ends (fun l => sqrtPoint (a l) l) (Real.sqrt x) := by
  have hh : ∀ᶠ l in atTop, Encloses (sqrtPoint (a l) l) (Real.sqrt (a l : ℝ)) ∧
      ((sqrtPoint (a l) l).hi : ℝ) - ((sqrtPoint (a l) l).lo : ℝ) ≤
        max 1 (a l : ℝ) * (1/2 : ℝ) ^ l := by
    filter_upwards [ha.eventually (lt_mem_nhds hx)] with l hl
    have hl' : 0 < (a l : ℝ) := hl
    exact sqrtPointBounds (a l) (by exact_mod_cast hl'.le) l
  have hrad : Tendsto (fun l => max 1 (a l : ℝ) * (1/2 : ℝ) ^ l) atTop (𝓝 0) := by
    have hmax : Tendsto (fun l => max 1 (a l : ℝ)) atTop (𝓝 (max 1 x)) :=
      (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from
        tendsto_const_nhds).max ha
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
    simpa only [mul_zero] using hmax.mul hp
  have hlower := ha.sqrt.sub hrad
  have hupper := ha.sqrt.add hrad
  rw [sub_zero] at hlower
  rw [add_zero] at hupper
  constructor
  · refine hlower.squeeze' ha.sqrt ?_ ?_
    · filter_upwards [hh] with l hl
      try dsimp only
      linarith only [hl.1.2, hl.2]
    · exact hh.mono fun _ hl => hl.1.1
  · refine ha.sqrt.squeeze' hupper ?_ ?_
    · exact hh.mono fun _ hl => hl.1.2
    · filter_upwards [hh] with l hl
      try dsimp only
      linarith only [hl.1.1, hl.2]

theorem Tracks.sqrt {f : ℕ → Option Bounds} {x : ℝ} (hf : Tracks f x) (hx : 0 < x) :
    Tracks (fun l => (f l).bind (sqrtBounds l)) (Real.sqrt x) := by
  refine hf.lift sqrtBounds ?_ ?_
  · intro l _ u v hu hv
    unfold sqrtBounds at hv
    split at hv
    · rename_i hlo
      have hhi : 0 ≤ u.hi := by exact_mod_cast hx.le.trans hu.2
      have h := Option.some.inj hv
      subst v
      exact ⟨(sqrtPointBounds _ hlo l).1.1.trans (Real.sqrt_le_sqrt hu.1),
        (Real.sqrt_le_sqrt hu.2).trans (sqrtPointBounds _ hhi l).1.2⟩
    · contradiction
  · intro u hu
    refine ⟨fun l => ⟨(sqrtPoint (u l).lo l).lo, (sqrtPoint (u l).hi l).hi⟩, ?_, ?_⟩
    · filter_upwards [hu.1.eventually (lt_mem_nhds hx)] with l hl
      have hl' : 0 < ((u l).lo : ℝ) := hl
      have hq : 0 ≤ (u l).lo := by exact_mod_cast hl'.le
      simp only [sqrtBounds, if_pos hq]
    · exact ⟨(sqrtPointEnds (a := fun l => (u l).lo) hu.1 hx).1,
        (sqrtPointEnds (a := fun l => (u l).hi) hu.2 hx).2⟩

private theorem square_sound {a : Bounds} {x : ℝ} (ha : Encloses a x) :
    Encloses (square a) (x ^ 2) := by
  obtain ⟨hl, hu⟩ := ha
  dsimp only [Encloses, square]
  constructor
  · split
    · simpa only [Rat.cast_zero] using sq_nonneg x
    next h =>
      simp only [Rat.cast_min, Rat.cast_pow]
      by_cases h₁ : a.lo ≤ 0
      · have h₂ : a.hi < 0 := lt_of_not_ge (fun he => h ⟨h₁, he⟩)
        have h₃ : (a.hi : ℝ) < 0 := by exact_mod_cast h₂
        refine (min_le_right _ _).trans ?_
        simpa only [neg_sq] using
          pow_le_pow_left₀ (neg_nonneg.mpr h₃.le) (neg_le_neg hu) 2
      · have h₂ : 0 < (a.lo : ℝ) := by exact_mod_cast lt_of_not_ge h₁
        exact (min_le_left _ _).trans (pow_le_pow_left₀ h₂.le hl 2)
  · simp only [Rat.cast_max, Rat.cast_pow]
    rcases le_total 0 x with hx | hx
    · exact (pow_le_pow_left₀ hx hu 2).trans (le_max_right _ _)
    · refine le_trans ?_ (le_max_left _ _)
      simpa only [neg_sq] using
        pow_le_pow_left₀ (neg_nonneg.mpr hx) (neg_le_neg hl) 2

private theorem square_ends {a : ℕ → Bounds} {x : ℝ} (ha : Ends a x) :
    Ends (fun l => square (a l)) (x ^ 2) := by
  have hm : Tendsto (fun l => min (((a l).lo : ℝ) ^ 2) (((a l).hi : ℝ) ^ 2))
      atTop (𝓝 (x ^ 2)) := by
    simpa only [inf_idem] using (ha.1.pow 2).min (ha.2.pow 2)
  constructor
  · rcases lt_trichotomy x 0 with hx | hx | hx
    · refine hm.congr' ?_
      filter_upwards [ha.2.eventually (gt_mem_nhds hx)] with l hl
      have h : (a l).hi < 0 := by exact_mod_cast (show ((a l).hi : ℝ) < 0 from hl)
      simp [square, not_le.mpr h]
    · subst x
      rw [zero_pow (by decide : 2 ≠ 0)] at hm ⊢
      have hc : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      refine (hc.if' (p := fun l => (a l).lo ≤ 0 ∧ 0 ≤ (a l).hi) hm).congr' ?_
      exact Eventually.of_forall fun l => by
        by_cases h : (a l).lo ≤ 0 ∧ 0 ≤ (a l).hi
        · simp only [square, if_pos h, Rat.cast_zero]
        · simp only [square, if_neg h, Rat.cast_min, Rat.cast_pow]
    · refine hm.congr' ?_
      filter_upwards [ha.1.eventually (lt_mem_nhds hx)] with l hl
      have h : 0 < (a l).lo := by exact_mod_cast (show 0 < ((a l).lo : ℝ) from hl)
      simp [square, not_le.mpr h]
  · simpa only [square, Rat.cast_max, Rat.cast_pow, sup_idem] using
      (ha.1.pow 2).max (ha.2.pow 2)

theorem Tracks.square {f : ℕ → Option Bounds} {x : ℝ} (hf : Tracks f x) :
    Tracks (fun l => (f l).bind (fun a => some (Enclosure.square a))) (x ^ 2) := by
  refine hf.lift (fun _ a => some (Enclosure.square a)) ?_ ?_
  · intro l _ a b ha hb
    cases hb
    exact square_sound ha
  · intro u hu
    exact ⟨fun l => Enclosure.square (u l), Eventually.of_forall fun _ => rfl,
      square_ends hu⟩

end Enclosure

section
open Enclosure
/-- All input-dependent conditions for the two families of approximants.
    Soundness applies to every successful precision, not just late trials. -/
structure TermEnclosures : Prop where
  main : ∀ t y : ℚ, 0 < t →
    Tracks (mainTerm t y) (Real.exp ((y : ℝ) / 2 + (t : ℝ) / 4))
  prime : ∀ t y : ℚ, 0 < t → ∀ p : ℕ, 2 ≤ p →
    Tracks (primeTerm t y p)
      (Real.log p * Real.exp (-((Real.log p - (y : ℝ)) ^ 2) / (4 * (t : ℝ))) /
        Real.sqrt (4 * Real.pi * (t : ℝ) * p))

theorem termRounding_of_enclosures (h : TermEnclosures) : TermRounding := by
  intro m _hm k _hk b
  have ht : 0 < timeParam k := by unfold timeParam; positivity
  refine ⟨(h.main _ (centerParam m k b) ht).accurate (scale_pos m), ?_⟩
  intro p hp
  have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
  exact (h.prime _ (centerParam m k b) ht p hprime.two_le).accurate (scale_pos m)
end

namespace Enclosure

theorem piTracks : Tracks (fun l => some (piBounds l)) Real.pi := by
  have ha := atanTracks (1/5) (by norm_num) (by norm_num)
  have hb := atanTracks (1/239) (by norm_num) (by norm_num)
  have hh := ((pointTracks 16).mul ha).sub ((pointTracks 4).mul hb)
  simp only [Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, machinIdentity] at hh
  exact hh

theorem mainTracks (t y : ℚ) :
    Tracks (mainTerm t y) (Real.exp ((y : ℝ) / 2 + (t : ℝ) / 4)) := by
  change Tracks (fun l => expPoint l (y / 2 + t / 4))
    (Real.exp ((y : ℝ) / 2 + (t : ℝ) / 4))
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using
    expPointTracks (y / 2 + t / 4)

theorem primeTracks (t y : ℚ) (ht : 0 < t) (p : ℕ) (hp : 2 ≤ p) :
    Tracks (primeTerm t y p)
      (Real.log p * Real.exp (-((Real.log p - (y : ℝ)) ^ 2) / (4 * (t : ℝ))) /
        Real.sqrt (4 * Real.pi * (t : ℝ) * p)) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog := logTracks p hp
  let exponent := fun l =>
    divide (neg (square (sub (logBounds l p) (point y)))) (point (4 * t))
  have he : Tracks exponent (-((Real.log p - (y : ℝ)) ^ 2) / (4 * (t : ℝ))) := by
    have h := (hlog.sub (pointTracks y)).square.neg.div
      (pointTracks (4 * t)) (by positivity)
    simp only [Rat.cast_mul, Rat.cast_ofNat] at h
    exact h
  let rad := fun l =>
    mul (mul (mul (point 4) (piBounds l)) (point t)) (point (p : ℚ))
  have hr : Tracks (fun l => some (rad l)) (4 * Real.pi * (t : ℝ) * p) := by
    have h := (((pointTracks 4).mul piTracks).mul (pointTracks t)).mul (pointTracks (p : ℚ))
    simp only [Rat.cast_ofNat, Rat.cast_natCast] at h
    exact h
  have hd : Tracks (fun l => sqrtBounds l (rad l))
      (Real.sqrt (4 * Real.pi * (t : ℝ) * p)) :=
    hr.sqrt (by positivity)
  have h := (hlog.mul he.exp).div hd (by positivity)
  -- Reassociate the two partial computations. The first can fail before
  -- a Gaussian interval is available, the second before the final division.
  let combine : ℕ → Option Bounds := fun l =>
    (((exponent l).bind (expBounds l)).bind
      (fun g => some (mul (logBounds l p) g))).bind
      (fun num => (sqrtBounds l (rad l)).bind (divide num))
  have eq : primeTerm t y p = combine := by
    funext l
    change (exponent l).bind (fun z =>
      (expBounds l z).bind (fun g =>
        (sqrtBounds l (rad l)).bind (divide (mul (logBounds l p) g)))) = combine l
    simp only [combine, Option.bind_assoc] <;> rfl
  rw [eq]
  exact h

end Enclosure

theorem termEnclosures : TermEnclosures :=
  ⟨fun t y _ => Enclosure.mainTracks t y, Enclosure.primeTracks⟩

theorem termRounding : TermRounding := termRounding_of_enclosures termEnclosures

end
end QQRHPrimeRootArithmetic.PartB
