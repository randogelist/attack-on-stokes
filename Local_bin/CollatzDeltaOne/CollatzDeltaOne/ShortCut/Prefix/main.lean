import CollatzDeltaOne.ShortCut.Prefix.Spine.Shift
import CollatzDeltaOne.ShortCut.Prefix.Spine.Scale

/-!
Theorems about positive starts reaching 1 under the ordinary map.
The equivalences have no arithmetic premises. Proving their right sides
would still be required to conclude positivity.
-/
namespace CollatzDeltaOne.ShortCut.Prefix
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000

private theorem denominator_pos (q l : ℕ) : 0 < denominator q l := by
  unfold denominator
  positivity

private theorem scale_identity (q l : ℕ) :
    (numerator q l : ℝ) / (denominator q l : ℝ) / Real.log (4/3) =
      99 / (2000 * Real.log (4/3)) * (((2*(l:ℝ))^q) / (4:ℝ)^(q*l)) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 4/3)
  unfold numerator denominator
  push_cast
  field_simp
  <;> ring

theorem exact_threshold :
    (numerator Q L : ℝ) / (denominator Q L : ℝ) / Real.log (4/3) = lower :=
  (scale_identity Q L).trans lower_formula.symm

def Exact (c : Counter) : Prop := Tests (numerator Q L) (denominator Q L) c

/-- Both counters give the same answer for any given limit, without
assuming that prefix counts converge effectively. -/
theorem exact_iff {c : Counter} {f : ℕ → ℝ} {δ : ℝ}
    (hc : Represents c f) (hf : Tendsto f atTop (𝓝 δ)) :
    lower ≤ δ ↔ Exact c := by
  rw [← exact_threshold]
  exact limit_iff_tests (denominator_pos Q L) hc hf (numerator Q L)

private theorem target_at {δ : ℝ} (h : Tendsto share atTop (𝓝 δ)) (hu : δ ≤ 1) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ lower ≤ δ := by
  constructor
  · rintro ⟨_,x,hx,_,ht⟩
    exact hx.trans_eq (tendsto_nhds_unique ht h)
  · intro hl
    exact ⟨lower_pos,δ,hl,hu,h⟩

private theorem positive_at {δ : ℝ} (h : Tendsto share atTop (𝓝 δ)) (hu : δ ≤ 1) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ 0 < δ := by
  constructor
  · rintro ⟨x,hx,_,ht⟩
    change Tendsto share atTop (𝓝 x) at ht
    exact hx.trans_eq (tendsto_nhds_unique ht h)
  · intro hp
    exact ⟨δ,hp,hu,h⟩

/-- The first X positive odd starts and all starts through X have
the same natural density of ordinary hits. -/
theorem joint_limit :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
      Tendsto (fun X : ℕ => (oddCount X : ℝ)/X) atTop (𝓝 δ) := by
  obtain ⟨δ,hp,hu,h⟩ := CollatzDeltaOne.prefix_limit
  change Tendsto share atTop (𝓝 δ) at h
  exact ⟨δ,hp,hu,h,odd_limit h⟩

theorem main :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ Exact allStarts := by
  obtain ⟨_,_,hu,h,_⟩ := joint_limit
  exact (target_at h hu).trans (exact_iff all_represents h)

theorem odd_exact :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ Exact oddStarts := by
  obtain ⟨_,_,hu,h,ho⟩ := joint_limit
  exact (target_at h hu).trans (exact_iff odd_represents ho)

theorem positive :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ Many allStarts := by
  obtain ⟨_,_,hu,h,_⟩ := joint_limit
  exact (positive_at h hu).trans (positive_iff_many all_represents h)

theorem odd_positive :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ Many oddStarts := by
  obtain ⟨_,_,hu,h,ho⟩ := joint_limit
  exact (positive_at h hu).trans (positive_iff_many odd_represents ho)


/-- Recover the older exclusive-cutoff formulation. The factor two
only absorbs the one-index change at positive cutoffs. -/
theorem positive_lower :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      DensityCounts.PositiveLower (CollatzDensity.Predecessor 1) := by
  constructor
  · rintro ⟨δ,hp,_,h⟩
    change Tendsto share atTop (𝓝 δ) at h
    obtain ⟨m,hm⟩ := exists_nat_gt (1/δ)
    have hm' : (0:ℝ) < m := (div_pos (by norm_num : (0:ℝ) < 1) hp).trans hm
    have hm₀ : 0 < m := Nat.cast_pos.mp hm'
    have hcut : (1:ℝ)/m < δ := by
      apply (div_lt_iff₀ hm').mpr
      rw [mul_comm δ]
      exact (div_lt_iff₀ hp).mp hm
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hcut))
    refine ⟨2*m, by omega, N+2, ?_⟩
    intro X hx
    cases X with
    | zero => omega
    | succ Y =>
      have hy : 0 < Y := by omega
      have hh : (1:ℝ)/m < share Y := hN Y (by omega)
      unfold share at hh
      have hxy : Y ≤ m * DensityCounts.count hit (Y+1) :=
        (scale_iff hm₀ hy _).mpr hh.le
      change Y+1 ≤ 2*m * DensityCounts.count hit (Y+1)
      rw [mul_assoc]
      omega
  · rintro ⟨m,hm,N,hN⟩
    apply positive.mpr
    refine ⟨m,hm,?_⟩
    intro d
    let j := max N d
    have hj : j < (2:ℕ)^j := Nat.lt_two_pow_self
    have hNj : N ≤ j := le_max_left _ _
    obtain ⟨T,ht⟩ := witnessed_eq (2^j)
    refine ⟨j,T,le_max_right _ _,?_⟩
    unfold allStarts
    rw [ht, hits_count]
    exact (Nat.le_succ (2^j)).trans (hN (2^j+1) (by omega))

/-- Both counters use one common multiplier. They may choose different
exponents inside a given block. -/
def JointBlocks : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ r : ℕ,
    checkBlock allStarts m r = true ∧ checkBlock oddStarts m r = true

private theorem both_of_positive (h : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY) :
    Blocks allStarts ∧ Blocks oddStarts := by
  obtain ⟨δ,hd,_,hf⟩ := h
  change Tendsto share atTop (𝓝 δ) at hf
  have hb := linear_blocks hd hf
  exact ⟨blocks_of_sum hd all_one (hb.mono fun _ hr => hr.1),
    blocks_of_sum hd odd_one (hb.mono fun _ hr => hr.2)⟩

theorem positive_blocks :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ Blocks allStarts :=
  ⟨fun h => (both_of_positive h).1,
   fun h => positive.mpr (many_of_fast (fast_of_blocks all_mono_time h))⟩

theorem odd_positive_blocks :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ Blocks oddStarts :=
  ⟨fun h => (both_of_positive h).2,
   fun h => odd_positive.mpr (many_of_fast (fast_of_blocks odd_mono_time h))⟩

theorem positive_joint :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ JointBlocks := by
  constructor
  · intro h
    obtain ⟨⟨a,ha,ha'⟩,⟨b,_,hb'⟩⟩ := both_of_positive h
    refine ⟨a+b,by omega,?_⟩
    intro r
    exact ⟨checkBlock_mono (by omega : a ≤ a+b) (ha' r),
      checkBlock_mono (by omega : b ≤ a+b) (hb' r)⟩
  · rintro ⟨m,hm,h⟩
    exact positive_blocks.mpr ⟨m,hm,fun r => (h r).1⟩

theorem positive_fast :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ Fast allStarts :=
  ⟨fun h => fast_of_blocks all_mono_time (positive_blocks.mp h),
   fun h => positive.mpr (many_of_fast h)⟩

theorem odd_positive_fast :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ Fast oddStarts :=
  ⟨fun h => fast_of_blocks odd_mono_time (odd_positive_blocks.mp h),
   fun h => odd_positive.mpr (many_of_fast h)⟩

/-- An arithmetic comparison sufficient for the explicit r7 scale, with
all exponents kept as variables while clearing denominators. -/
private theorem sufficient_scale (A B m : ℕ) (hB : 0 < B) (hm : 0 < m)
    (h : A*m*11 ≤ 3*B) :
    (A:ℝ)/B / Real.log (4/3) ≤ (1:ℝ)/m := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 4/3)
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hl := log_three_elevenths
  have hc : (A:ℝ)*m*11 ≤ 3*(B:ℝ) := by exact_mod_cast h
  rw [show (A:ℝ)/B / Real.log (4/3) = (A:ℝ) / (B * Real.log (4/3)) by
    field_simp <;> ring]
  apply (div_le_div_iff₀ (mul_pos hb hp) hm').mpr
  linarith only [hc,mul_le_mul_of_nonneg_left hl hb.le]

theorem explicit_of_blocks {m : ℕ} (hm : 0 < m)
    (hw : ∀ r : ℕ, checkBlock allStarts m r = true)
    (hs : numerator Q L * m * 11 ≤ 3 * denominator Q L) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨δ,_,hu,hf,_⟩ := joint_limit
  apply (target_at hf hu).mpr
  rw [← exact_threshold]
  exact (sufficient_scale (numerator Q L) (denominator Q L) m (denominator_pos Q L) hm hs).trans
    (density_of_blocks all_represents hf hm hw)

/-- The precision tail is equivalent to the original exact statement,
with the equality case preserved. -/
theorem reduced_exact :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ ReducedTail Q (2^34) fastAll := by
  have he : fastAll = allStarts := funext fun X => funext (fastAll_eq X)
  rw [he]
  exact main.trans (tests_iff_tail Q (2^34) allStarts)

theorem reduced_odd_exact :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ ReducedTail Q (2^34) fastOdd := by
  have he : fastOdd = oddStarts := funext fun X => funext (fastOdd_eq X)
  rw [he]
  exact odd_exact.trans (tests_iff_tail Q (2^34) oddStarts)

/-- A single positive shift suffices. Both counters use that shift.
For r ≤ k no call to either counter is required. -/
def Shifted : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ r : ℕ, k < r →
    shiftCheck fastAll k r = true ∧ shiftCheck fastOdd k r = true

theorem positive_shifted :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ Shifted := by
  rw [positive_joint]
  constructor
  · rintro ⟨m,hm,h⟩
    have hu : m ≤ 2^m := (show m < (2:ℕ)^m from Nat.lt_two_pow_self).le
    refine ⟨m,hm,?_⟩
    intro r _
    exact ⟨(shift_all m r).mpr (checkBlock_mono hu (h r).1),
      (shift_odd m r).mpr (checkBlock_mono hu (h r).2)⟩
  · rintro ⟨k,_,h⟩
    refine ⟨2^k,pow_pos (by decide) k,?_⟩
    intro r
    have hc : shiftCheck fastAll k r = true ∧ shiftCheck fastOdd k r = true := by
      by_cases hr : r ≤ k
      · constructor <;> rw [shiftCheck,if_pos hr]
      exact h r (lt_of_not_ge hr)
    exact ⟨(shift_all k r).mp hc.1,(shift_odd k r).mp hc.2⟩

/-- A fixed all-start shift no larger than 2^40 gives the full r7 bound.
The exponent comparison is the only scale input left to the caller. -/
theorem explicit_of_shift {k : ℕ} (hk : k ≤ 2^40)
    (hw : ∀ r : ℕ, k < r → shiftCheck fastAll k r = true) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  have hs := project_shift k hk
  refine explicit_of_blocks (m := 2^k) (pow_pos (by decide) k) ?_ hs
  intro r
  apply (shift_all k r).mp
  by_cases hr : r ≤ k
  · rw [shiftCheck,if_pos hr]
  exact hw r (lt_of_not_ge hr)

/-- Either half-count criterion alone forces a density of at least 1/2. -/
theorem half_density
    (hw : halfTest fastAll ∨ halfTest fastOdd) :
    ∃ δ : ℝ, (1:ℝ)/2 ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hf,ho⟩ := joint_limit
  refine ⟨δ,?_,hu,hf⟩
  rcases hw with ha | hb
  · have h := (halfTest_iff fastAll).mp ha
    exact density_of_blocks all_represents hf (m := 2) (by decide)
      (fun r => (shift_all 1 r).mp (h r))
  · have h := (halfTest_iff fastOdd).mp hb
    exact density_of_blocks odd_represents ho (m := 2) (by decide)
      (fun r => (shift_odd 1 r).mp (h r))

/-- The fixed-scale arithmetic is discharged independently of the
remaining half-count hypothesis. -/
theorem explicit_of_half
    (hw : halfTest fastAll ∨ halfTest fastOdd) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨δ,hd,hu,hf⟩ := half_density hw
  apply (target_at hf hu).mpr
  rw [← exact_threshold]
  exact (sufficient_scale (numerator Q L) (denominator Q L) 2
    (denominator_pos Q L) (by decide) (project_scale 2 (by decide))).trans hd

end CollatzDeltaOne.ShortCut.Prefix
