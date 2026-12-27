import FRONTIER10C.CFCore

/-!
Arithmetic of finite continued fractions with a tail from the evaluated jet field.
Each finite step preserves both field membership and irrationality. The closure
under arbitrary infinite continued fractions is deliberately not used.
-/

namespace FRONTIER10C.DTA
noncomputable section
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

private theorem cf_step_arithmetic (t : Input) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.range (ev t)) (hi : Irrational x) :
    cfStep k x ∈ Set.range (ev t) ∧ Irrational (cfStep k x) := by
  constructor
  · obtain ⟨y, rfl⟩ := hx
    refine ⟨((k : K) + 1 + y)⁻¹, ?_⟩
    rw [cfStep, map_inv₀, map_add, map_add, map_natCast, map_one]
  · unfold cfStep
    simpa only [Nat.cast_add, Nat.cast_one] using (hi.natCast_add (k + 1)).inv

/-- All input digits are unrestricted. The induction is uniform in the tail. -/
theorem cf_prefix_arithmetic (t : Input) (a : ℕ → ℕ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.range (ev t)) (hi : Irrational x) :
    cfPrefix a n x ∈ Set.range (ev t) ∧ Irrational (cfPrefix a n x) := by
  induction n generalizing x with
  | zero =>
    rw [cfPrefix_zero]
    exact ⟨hx, hi⟩
  | succ n ih =>
    rw [cfPrefix_succ]
    obtain ⟨hm, hirr⟩ := cf_step_arithmetic t (a n) hx hi
    exact ih (x := cfStep (a n) x) hm hirr

private theorem cf_transcendental_of_mem (t : Input) {x : ℝ}
    (hx : x ∈ Set.range (ev t)) (hi : Irrational x) :
    Transcendental ℚ x := by
  obtain ⟨y, rfl⟩ := hx
  let f : K →ₐ[ℚ] ℝ := { toRingHom := ev t, commutes' := (ev t).map_rat_algebraMap }
  intro ha
  have hy : IsAlgebraic ℚ y := (isAlgebraic_algHom_iff f (ev_injective t)).mp ha
  obtain ⟨q, hq⟩ := (jet_algebraic_iff_rat y).mp hy
  exact hi.ne_rat q (by rw [hq, map_ratCast])

/-- The integer part preserves the same pair of properties. -/
theorem cf_stage_arithmetic (t : Input) (τ : ℝ) (hτ : CFSeed t τ)
    (a : CFCode) (n : ℕ) :
    cfStage a τ n ∈ Set.range (ev t) ∧ Irrational (cfStage a τ n) := by
  rw [cfStage_eq]
  obtain ⟨hm, hi⟩ := cf_prefix_arithmetic t a.2 n hτ.1 hτ.2.2
  refine ⟨?_, hi.intCast_add a.1⟩
  obtain ⟨y, hy⟩ := hm
  exact ⟨(a.1 : K) + y, by rw [map_add, map_intCast, hy]⟩

/-- T02 includes the initial stage with the original tail. -/
theorem cf_finite_transcendence : T02 := by
  intro t τ hτ a n
  obtain ⟨hm, hi⟩ := cf_stage_arithmetic t τ hτ a n
  exact ⟨hm, cf_transcendental_of_mem t hm hi⟩

/-- T03 concerns the full orbit of each individual finite stage. -/
theorem cf_finite_independence : T03 := by
  intro t τ hτ a n
  obtain ⟨hm, hi⟩ := cf_stage_arithmetic t τ hτ a n
  exact (orbitAt_over_real_algebraics_iff t hm).mpr hi

/-- The fractional part of a nonzero-path generator provides a seed at
every algebraic input. Its irrationality excludes both endpoints. -/
theorem cf_seed_exists (t : Input) : ∃ τ : ℝ, CFSeed t τ := by
  let w : Branch := ⟨fun _ => true, by
    intro he
    have h : true = false := congrFun he 0
    cases h⟩
  let i : Label := ((⟨2, le_rfl⟩, w), 0)
  let x := ev t (gen i)
  have hx : Irrational x := by
    change Irrational (ev t (gen i))
    rw [ev_gen]
    exact ((independent t).transcendental i).irrational
  have hi : Irrational (Int.fract x) := hx.sub_intCast ⌊x⌋
  have hp : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) hi.ne_zero.symm
  refine ⟨Int.fract x, ?_, ⟨hp, Int.fract_lt_one x⟩, hi⟩
  refine ⟨gen i - (⌊x⌋ : K), ?_⟩
  rw [map_sub, map_intCast] <;> rfl

end
end FRONTIER10C.DTA
