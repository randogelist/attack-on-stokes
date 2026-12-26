import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX33
import EmporerAllDimensions.HerglotzDynamics.Spine.Shift
import Mathlib.Analysis.Complex.Basic

/-! BX33–34. Read the actual matrix on the binary subsystem of the original
compact shift. Disk traces and the coverage of the selected family enter
through separately named mathematical inputs. -/
set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.HerglotzDynamics.Cross
open Filter Topology
open scoped Classical

def binaryCoord (b : Bool) : Set.Icc (0 : ℝ) 1 :=
  if b then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

def binaryCube (x : ℕ → Bool) : Cube := fun n => binaryCoord (x n)

def siteI : Upper := ⟨Complex.I, by simp⟩

def sample (A : Model) : ℝ := 2 * (A.val siteI 0 1).re

private theorem dyad_identity (n : ℕ) :
    dyad n * dyad n * (4 : ℝ)^n = 1 := by
  unfold dyad
  rw [← mul_pow, ← mul_pow]
  norm_num

private theorem single_read (x : ℕ → Bool) (n : ℕ) :
    2 * (mass (coords (binaryCube x)) 0 1 n / ((dyad n : ℂ) - Complex.I)).re =
      if x n then digitWeight n else 0 := by
  change 2 * (((dyad n : ℂ) * coords (binaryCube x) n) /
    ((dyad n : ℂ) - Complex.I)).re = _
  cases hx : x n
  · simp [coords, binaryCube, binaryCoord, hx]
  · have hc : coords (binaryCube x) n = 1 := by
      simp [coords, binaryCube, binaryCoord, hx]
    rw [hc, mul_one, Complex.div_re, Complex.normSq_apply]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, sub_zero, zero_sub, neg_mul_neg, one_mul, zero_mul,
      zero_div, add_zero, if_true, digitWeight]
    rw [← mul_div_assoc]
    have hd := dyad_pos n
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    linarith only [dyad_identity n]

/-- Equation (72), for the original complex transform at the fixed point i. -/
theorem sample_binary (x : ℕ → Bool) :
    sample (chart (binaryCube x)) = reading x := by
  have hs := cauchy_summable dyad (cube_mass (binaryCube x) 0 1) siteI.property
  change 2 * (∑' n, mass (coords (binaryCube x)) 0 1 n /
    ((dyad n : ℂ) - siteI.val)).re = _
  rw [Complex.re_tsum hs, ← tsum_mul_left]
  exact tsum_congr (single_read x)

theorem sample_separates {x y : ℕ → Bool}
    (h : sample (chart (binaryCube x)) = sample (chart (binaryCube y))) : x = y := by
  rw [sample_binary, sample_binary] at h
  exact reading_injective h

abbrev Tests := ℕ → ℕ → Bool

def frame (b : Tests) (t n : ℕ) : Bool :=
  b (Nat.unpair n).2 ((Nat.unpair n).1 + t + 1)

def frozen (ε : ℕ → Bool) (n : ℕ) : Bool := ε (Nat.unpair n).2

def Stabilizes (b : Tests) (ε : ℕ → Bool) : Prop :=
  ∀ j, ∀ᶠ N in atTop, b j N = ε j

def origin (b : Tests) : Model := chart (binaryCube (frame b 0))
def basePoint : Model := chart (binaryCube (fun _ => false))

theorem shifted_frame (b : Tests) (t : ℕ) :
    shift^[t] (origin b) = chart (binaryCube (frame b t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, shift_chart]
    apply congrArg chart
    funext n
    simp only [advance, binaryCube, frame, Nat.unpair_pair]
    rw [Nat.add_right_comm (Nat.unpair n).1 1 t, Nat.add_assoc (Nat.unpair n).1 t 1]

theorem frame_stabilizes {b : Tests} {ε : ℕ → Bool} (h : Stabilizes b ε) (n : ℕ) :
    ∀ᶠ t in atTop, frame b t n = frozen ε n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h (Nat.unpair n).2)
  filter_upwards [eventually_ge_atTop N] with t ht
  exact hN ((Nat.unpair n).1 + t + 1) (by omega)

theorem frame_limit {b : Tests} {ε : ℕ → Bool} (h : Stabilizes b ε) :
    Tendsto (frame b) atTop (𝓝 (frozen ε)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  exact tendsto_const_nhds.congr' ((frame_stabilizes h n).mono (fun _ ht => ht.symm))

theorem orbit_limit {b : Tests} {ε : ℕ → Bool} (h : Stabilizes b ε) :
    Tendsto (fun t => shift^[t] (origin b)) atTop (𝓝 (chart (binaryCube (frozen ε)))) := by
  simp only [shifted_frame]
  have hc : Tendsto (fun t => binaryCube (frame b t)) atTop (𝓝 (binaryCube (frozen ε))) := by
    apply tendsto_pi_nhds.mpr
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [frame_stabilizes h n] with t ht
    exact congrArg binaryCoord ht.symm
  exact (chart.continuous.tendsto _).comp hc

theorem sample_limit {b : Tests} {ε : ℕ → Bool} (h : Stabilizes b ε) :
    Tendsto (fun t => sample (shift^[t] (origin b))) atTop (𝓝 (reading (frozen ε))) := by
  simp only [shifted_frame, sample_binary]
  exact (continuous_reading.tendsto _).comp (frame_limit h)

theorem frozen_zero (ε : ℕ → Bool) : reading (frozen ε) = 0 ↔ ∀ j, ε j = false := by
  rw [reading_eq_zero_iff]
  constructor
  · intro h j
    simpa [frozen] using h (Nat.pair 0 j)
  · intro h n
    exact h _

theorem orbit_base_iff {b : Tests} {ε : ℕ → Bool} (h : Stabilizes b ε) :
    Tendsto (fun t => shift^[t] (origin b)) atTop (𝓝 basePoint) ↔ ∀ j, ε j = false := by
  constructor
  · intro h0
    have e := congrArg sample (tendsto_nhds_unique (orbit_limit h) h0)
    rw [sample_binary, basePoint, sample_binary, reading_false] at e
    exact (frozen_zero ε).mp e
  · intro h0
    have he : frozen ε = fun _ => false := funext (fun n => h0 (Nat.unpair n).2)
    simpa only [he, basePoint] using orbit_limit h

/-- Analytic interface. The rows range over the chosen listed disks.
The mark predicate is allowed to be purely abstract. -/
structure LocationData where
  marked : ℂ → Prop
  stripZero : ℂ → Prop
  count : ℕ → ℕ
  traceValue : ℕ → ℕ → ℝ
  count_limit : ∀ i, Tendsto (traceValue i) atTop (𝓝 (count i : ℝ))
  sound : ∀ i, 0 < count i → ∃ z, stripZero z ∧ z.re ≠ 1/2
  cover : ∀ z, stripZero z → z.re ≠ 1/2 → ∃ i, 0 < count i

namespace LocationData
variable (D : LocationData)

def Line : Prop := ∀ z : ℂ, D.marked z ∨ D.stripZero z → z.re = 1/2

def grandFailure : Prop := ∃ z, D.marked z ∧ z.re ≠ 1/2

def slope (N : ℕ) : Prop :=
  ∃ z, D.marked z ∧ |z.im| < (N : ℝ) * |z.re - 1/2|

theorem slope_implies (N : ℕ) (h : D.slope N) : D.grandFailure := by
  obtain ⟨z,hz,hlt⟩ := h
  refine ⟨z,hz,fun eq => ?_⟩
  rw [eq, sub_self, abs_zero, mul_zero] at hlt
  exact (not_lt_of_ge (abs_nonneg z.im)) hlt

theorem slope_eventual (h : D.grandFailure) : ∀ᶠ N in atTop, D.slope N := by
  obtain ⟨z,hz,hn⟩ := h
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨k,hk⟩ := exists_nat_gt (|z.im| / |z.re - 1/2|)
  filter_upwards [eventually_ge_atTop k] with N hN
  exact ⟨z,hz,(div_lt_iff₀ hp).mp (hk.trans_le (Nat.cast_le.mpr hN))⟩

def rows : Tests
  | 0, N => if D.slope N then true else false
  | j+1, N => if (↑(Nat.unpair j).2 : ℝ) + 1/2 < D.traceValue (Nat.unpair j).1 N
      then true else false

def flags : ℕ → Bool
  | 0 => if D.grandFailure then true else false
  | j+1 => if (Nat.unpair j).2 < D.count (Nat.unpair j).1 then true else false

theorem disk_eventual (i l : ℕ) :
    ∀ᶠ N in atTop, ((l : ℝ) + 1/2 < D.traceValue i N ↔ l < D.count i) := by
  by_cases h : l < D.count i
  · have h' : (l : ℝ) + 1 ≤ D.count i := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hl : (l : ℝ) + 1/2 < D.count i := by linarith
    filter_upwards [(tendsto_order.1 (D.count_limit i)).1 _ hl] with N hN
    exact iff_of_true hN h
  · have h' : (D.count i : ℝ) ≤ l := Nat.cast_le.mpr (le_of_not_gt h)
    have hl : (D.count i : ℝ) < (l : ℝ) + 1/2 := by linarith
    filter_upwards [(tendsto_order.1 (D.count_limit i)).2 _ hl] with N hN
    exact iff_of_false (not_lt_of_ge (le_of_lt hN)) h

theorem stabilizes : Stabilizes D.rows D.flags := by
  intro j
  cases j with
  | zero =>
    by_cases h : D.grandFailure
    · filter_upwards [D.slope_eventual h] with N hN
      simp [rows, flags, hN, h]
    · filter_upwards with N
      have hn : ¬ D.slope N := fun hs => h (D.slope_implies N hs)
      simp [rows, flags, hn, h]
  | succ j =>
    filter_upwards [D.disk_eventual (Nat.unpair j).1 (Nat.unpair j).2] with N he
    simp only [rows, flags, he]

theorem flags_iff : D.Line ↔ ∀ j, D.flags j = false := by
  constructor
  · intro h j
    cases j with
    | zero =>
      have hn : ¬ D.grandFailure := by
        rintro ⟨z,hz,hne⟩
        exact hne (h z (.inl hz))
      simp [flags, hn]
    | succ j =>
      have hn : ¬ (Nat.unpair j).2 < D.count (Nat.unpair j).1 := by
        intro hlt
        obtain ⟨z,hz,hne⟩ := D.sound _ (Nat.zero_lt_of_lt hlt)
        exact hne (h z (.inr hz))
      simp [flags, hn]
  · intro h z hz
    by_contra hn
    rcases hz with hm | hs
    · have hbad : D.grandFailure := ⟨z,hm,hn⟩
      simpa [flags, hbad] using h 0
    · obtain ⟨i,hi⟩ := D.cover z hs hn
      simpa [flags, hi] using h (Nat.pair i 0 + 1)

theorem line_iff_orbit :
    D.Line ↔ Tendsto (fun t => shift^[t] (origin D.rows)) atTop (𝓝 basePoint) :=
  D.flags_iff.trans (orbit_base_iff D.stabilizes).symm

theorem line_iff_sample :
    D.Line ↔ Tendsto (fun t => sample (shift^[t] (origin D.rows))) atTop (𝓝 0) := by
  rw [D.flags_iff, ← frozen_zero D.flags]
  constructor
  · intro h
    rw [← h]
    exact sample_limit D.stabilizes
  · exact fun h => tendsto_nhds_unique (sample_limit D.stabilizes) h

end LocationData

end EmporerAllDimensions.HerglotzDynamics.Cross
end
