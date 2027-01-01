import CollatzDeltaOne.JointCharges.Core
import CollatzDeltaOne.JointCharges.Spine.Residue
import CollatzDeltaOne.PrimeTransfer.Prices.IntervalTransfer
import CollatzDeltaOne.Positive.Windows.Adaptive.Density

/-!
Native Lean 4.33 intermediate check for JointCharges r1. The certificate
for fast starts and the common density on all progressions are explicit
inputs to of_inputs. Neither is used in positive_defect. This module does
not declare the unconditional 4.35 main theorem.
-/
namespace CollatzDeltaOne.JointCharges.Prefix
open Filter Topology
open CollatzDeltaOne.PrimeTransfer.Prices
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-- Drop the first-hit restriction and both deadlines, preserving the
strict lower and upper endpoints of the interval. -/
theorem fast_le_band (n : ℕ) : Intervals.D n ≤ (band n).card := by
  unfold Intervals.D Intervals.fast band
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, h3, ho, t, _, ht, _⟩ := Finset.mem_filter.mp hx
  have he : CollatzDensity.C = step := rfl
  rw [he] at ht
  exact Finset.mem_filter.mpr ⟨hx, h3, ho, t, ht⟩

theorem band_of_fast_count
    (hf : ∀ n : ℕ, 4 ≤ n → n ≤ 2^38053 * Intervals.D n) : IntervalBound (2^38053) := by
  intro n hn
  exact (hf n hn).trans (Nat.mul_le_mul_left _ (fast_le_band n))

/-- The two inputs to the original r1 conclusion are visible in the type. -/
theorem of_inputs (hap : ∃ δ : ℝ, AllProgressions δ)
    (hf : ∀ n : ℕ, 4 ≤ n → n ≤ 2^38053 * Intervals.D n) :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧
      (1 : ℝ) / 2^38052 < δ ∧
      (2803024747825873177827174 : ℝ) / 10^14345 < δ ∧
      (1 : ℝ) / 2^47572 < δ := by
  obtain ⟨δ, ha⟩ := hap
  have hd := inclusive ha
  exact ⟨δ, hd, ha, upper ha, of_interval (band_of_fast_count hf) hd⟩

/-- The finite cutoffs need only the interval estimate. -/
theorem finite_bounds (hf : ∀ n : ℕ, 4 ≤ n → n ≤ 2^38053 * Intervals.D n)
    (n : ℕ) (hn : 1 ≤ n) :
    3 * (n+1) ≤ 2^38053 * count n ∧
    3 * (2*n+1) ≤ 2 * (2^38053 * apCount 3 2 n) := by
  have hi := band_of_fast_count hf
  exact ⟨finite_all (K := 2^38053) (by decide +kernel) hi n hn,
    progression_lower (K := 2^38053) (by decide +kernel) hi n hn⟩

theorem step_iterate_eq_ordinary (k n : ℕ) :
    (step^[k]) n = CollatzDensity.ordinaryOrbit k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    calc
      (step^[k + 1]) n = (step^[k]) (step n) := rfl
      _ = CollatzDensity.ordinaryOrbit k (step n) := ih _
      _ = CollatzDensity.ordinaryOrbit (k + 1) n :=
        (CollatzDensity.ordinaryOrbit_add k 1 n).symm

theorem reachesOne_iff_ordinary (n : ℕ) :
    reachesOne n ↔ CollatzDensity.OrdinaryTerminates n := by
  simp only [reachesOne, CollatzDensity.OrdinaryTerminates, step_iterate_eq_ordinary]

theorem count_eq_prefix (N : ℕ) :
    count N = DensityCounts.count (CollatzDensity.Predecessor 1) (N + 1) := by
  classical
  have he : (Finset.Icc 1 N).filter reachesOne =
      (DensityCounts.members (CollatzDensity.Predecessor 1) (N + 1)).toFinset := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, DensityCounts.mem_members,
      Nat.lt_succ_iff, reachesOne_iff_ordinary]
    change (1 ≤ n ∧ n ≤ N) ∧ CollatzDensity.OrdinaryTerminates n ↔
      n ≤ N ∧ 0 < n ∧ CollatzDensity.OrdinaryTerminates n
    exact ⟨fun ⟨⟨hl, hu⟩, ht⟩ => ⟨hu, hl, ht⟩,
      fun ⟨hu, hl, ht⟩ => ⟨⟨hl, hu⟩, ht⟩⟩
  unfold count
  rw [he]
  exact List.toFinset_card_of_nodup (DensityCounts.members_nodup _ _)

/-- The ordinary parity split determines just the progression 3j+2. -/
theorem count_split (n : ℕ) : count (2*n) = count n + apCount 3 2 n := by
  have he : odds (2*n) = oddHits n := by
    ext x
    rw [odds, Finset.mem_filter, Finset.mem_Icc, mem_oddHits, Nat.odd_iff,
      reachesOne_iff_ordinary]
    change (1 ≤ x ∧ x ≤ 2*n) ∧ x % 2 = 1 ∧ CollatzDensity.OrdinaryTerminates x ↔
      x ≤ 2*n ∧ (0 < x ∧ CollatzDensity.OrdinaryTerminates x) ∧ x % 2 = 1
    exact ⟨fun ⟨⟨hl,hu⟩,ho,hr⟩ => ⟨hu,⟨hl,hr⟩,ho⟩,
      fun ⟨hu,⟨hl,hr⟩,ho⟩ => ⟨⟨hl,hu⟩,ho,hr⟩⟩
  rw [count_eq_prefix, count_eq_prefix, progression_odds, he]
  exact (odd_count n).symm.trans (Nat.add_comm _ _)

theorem difference_limit {A B R : ℕ → ℕ} {p : ℝ}
    (ha : Tendsto (fun n => (A n : ℝ) / ((2*n : ℕ) : ℝ)) atTop (𝓝 p))
    (hb : Tendsto (fun n => (B n : ℝ) / n) atTop (𝓝 p))
    (e : ∀ᶠ n in atTop, A n = B n + R n) :
    Tendsto (fun n => (R n : ℝ) / n) atTop (𝓝 p) := by
  have hc : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have ht := (hc.mul ha).sub hb
  rw [show (2 : ℝ)*p-p = p by ring] at ht
  refine ht.congr' ?_
  filter_upwards [e, eventually_gt_atTop (0 : ℕ)] with n he hn
  change 2 * ((A n : ℝ) / ((2*n : ℕ) : ℝ)) - (B n : ℝ) / n = (R n : ℝ) / n
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hp.ne'] <;> ring

theorem two_mul_top : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  omega

theorem ap32_limit {δ : ℝ} (hd : HasDensity δ) :
    Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) := by
  unfold HasDensity at hd
  exact difference_limit (A := fun n => count (2*n)) (B := count) (R := apCount 3 2)
    (hd.comp two_mul_top) hd (Eventually.of_forall count_split)

/-- The project density bound suffices for the zero-defect criterion.
This proof uses no bound on fast starts and no equidistribution input. -/
theorem positive_defect :
    ∃ δ : ℝ, HasDensity δ ∧ 0 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
      Tendsto defectAt atTop (𝓝 (δ^2 * (1-δ))) ∧
      (δ^2 * (1-δ) = 0 ↔ δ = 1) ∧
      (Tendsto defectAt atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, hl, hu, ht⟩ := CollatzDeltaOne.Positive.Windows.Adaptive.natural_density
  have hd : HasDensity δ := by
    simpa only [HasDensity, count_eq_prefix] using ht
  have hp : 0 < δ :=
    lt_trans (div_pos zero_lt_one (pow_pos (by norm_num : (0 : ℝ) < 10) _)) hl
  have hr := ap32_limit hd
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hc : Tendsto defectAt atTop (𝓝 (δ^2 * (1-δ))) := by
    unfold HasDensity at hd
    exact (hd.pow 2).mul (h1.sub hr)
  have he : δ^2 * (1-δ) = 0 ↔ δ = 1 := by
    constructor
    · intro hz
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hp.ne'))).symm
    · intro h
      rw [h, sub_self, mul_zero]
  refine ⟨δ, hd, hp, hu, hr, hc, he, ?_⟩
  constructor
  · intro h
    exact he.mp (tendsto_nhds_unique hc h)
  · intro h
    rw [he.mpr h] at hc
    exact hc

end CollatzDeltaOne.JointCharges.Prefix
