import PreLean.Spine.Admission.PAHVRBRExtraction
import PreLean.Spine.Admission.PAHVRBRSupport

/-!
# The next surviving prime power after finitely many shifts

For a fixed polynomial with nonzero gradient every fixed order retains
exponential growth. The order can pass any prescribed initial block.
-/

namespace Secondgen.Admission

open Filter MvPolynomial
open scoped Topology

structure BRShiftAsymptotics (p : Poly) (u : ℕ → ℂ) (d m : ℕ) : Prop where
  beyond : d < m
  primePower : IsPrimePow (m + 1)
  gap : ∀ i, d < i → i < m → mangoldtBeta p.vars p i = 0
  nonzero : mangoldtBeta p.vars p m ≠ 0
  leading : Tendsto (fun N => brShift d u N / brBase m ^ N) atTop
    (𝓝 ((8 / 27 : ℂ) * mangoldtBeta p.vars p m * brFactor d m))
  eventuallyNe : ∀ᶠ N in atTop, brShift d u N ≠ 0
  ratio : Tendsto (fun N => brShift d u (N + 1) / brShift d u N) atTop (𝓝 (brBase m))
  recovered : Tendsto (fun N => Real.sqrt ((‖brShift d u (N + 1) / brShift d u N‖ - 1)⁻¹))
    atTop (𝓝 ((m + 1 : ℕ) : ℝ))
  growth : Tendsto (fun N => Real.log (1 + ‖brShift d u N‖) / (N : ℝ))
    atTop (𝓝 (Real.log (1 + point m)))
  positive : 0 < Real.log (1 + point m)

variable (p : Poly) (k l : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) (hl : ∀ᶠ N in atTop, k N < l N)

include hk hl

theorem brShift_asymptotics_of_gap (d m : ℕ) (hd : d < m) (hp : IsPrimePow (m + 1))
    (hz : ∀ i, d < i → i < m → mangoldtBeta p.vars p i = 0)
    (hne : mangoldtBeta p.vars p m ≠ 0) :
    BRShiftAsymptotics p (brAdjusted p k l) d m := by
  have ht := brShift_tail_limit p (brAdjusted p k l) d m hz (brAdjusted_tail_limit p k l hk hl m)
  have hc := mul_ne_zero (mul_ne_zero (by norm_num : (8 / 27 : ℂ) ≠ 0) hne) (brFactor_ne hd)
  obtain ⟨hev, hr, hq, hg⟩ :=
    brRatio_and_rate (u := brShift d (brAdjusted p k l)) (m := m) hc ht
  exact ⟨hd, hp, hz, hne, ht, hev, hr, hq, hg,
    Real.log_pos (lt_add_of_pos_right _ (by unfold point; positivity))⟩

/-- Each fixed order d recovers the first surviving prime power larger than d + 1. -/
theorem brShift_fixed_asymptotics (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) (d : ℕ) :
    ∃ m, BRShiftAsymptotics p (brAdjusted p k l) d m := by
  obtain ⟨m, hd, hp, hz, hne⟩ := brSupport_next p hg d
  exact ⟨m, brShift_asymptotics_of_gap p k l hk hl d m hd hp hz hne⟩

/-- Every sufficiently large prime power can be recovered by its prescribed order. -/
theorem brShift_eventually_prime_powers (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∀ᶠ m in atTop, IsPrimePow (m + 1) →
      BRShiftAsymptotics p (brAdjusted p k l) (m - 1) m := by
  filter_upwards [brSupport_eventually p hg, eventually_gt_atTop 0] with m hm hpos
  intro hp
  exact brShift_asymptotics_of_gap p k l hk hl _ _ (by omega) hp (by intros; omega) (hm.mpr hp)

/-- The coordinate at ζ(3) admits no exceptional prime powers. -/
theorem brShift_X00 (m : ℕ) (hm : 0 < m) (hp : IsPrimePow (m + 1)) :
    BRShiftAsymptotics (X (0, 0)) (brAdjusted (X (0, 0)) k l) (m - 1) m :=
  brShift_asymptotics_of_gap (X (0, 0)) k l hk hl _ _ (by omega) hp (by intros; omega)
    ((brSupport_X00 m).mpr hp)

/-- Three consecutive corrected readings suffice to expose the prime square 4. -/
theorem brShift_X00_four :
    let u := brShift 2 (brAdjusted (X (0, 0)) k l)
    Tendsto (fun N => u (N + 1) / u N) atTop (𝓝 (17 / 16 : ℂ)) ∧
      Tendsto (fun N => Real.log (1 + ‖u N‖) / (N : ℝ)) atTop (𝓝 (Real.log (17 / 16))) := by
  have hp : IsPrimePow (3 + 1 : ℕ) := Nat.prime_two.isPrimePow.pow (by decide : (2 : ℕ) ≠ 0)
  have h := brShift_X00 k l hk hl 3 (by decide) hp
  have hr := h.ratio
  have hg := h.growth
  rw [show brBase 3 = 17 / 16 by norm_num [brBase, point]] at hr
  rw [show 1 + point 3 = 17 / 16 by norm_num [point]] at hg
  exact ⟨hr, hg⟩

end Secondgen.Admission
