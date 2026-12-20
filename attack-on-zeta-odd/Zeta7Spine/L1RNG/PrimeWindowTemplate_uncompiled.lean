import Zeta7Spine.L1RNG.AsymptoticTransfer_uncompiled
import Mathlib.NumberTheory.Chebyshev

/-!
E08. Fixed rational-window transfer from ordinary prime number theorem.
The classical theta asymptotic is a single shared attachment interface,
not a new seed-specific prime distribution conjecture. The vendored
StrongPNT/MediumPNT donor lives in the separate attack-on-zeta package;
this module does not add that package or assert its compilation.
Prepared B-Tier source, uncompiled.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Zeta7Spine.L1RNG.PrimeWindowTemplate

def ThetaPNT : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 0 ≤ X ∧
    ∀ x : ℝ, X ≤ x → |Chebyshev.theta x - x| ≤ ε * x

/-- Uniform error at every scaled endpoint in [0,1], including zero.
The bounded initial theta range is absorbed by enlarging the cutoff. -/
theorem scaled_error (h : ThetaPNT) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |Chebyshev.theta (x * (k : ℝ)) - x * (k : ℝ)| ≤ ε * (k : ℝ) := by
  obtain ⟨X, hX, hlarge⟩ := h ε he
  obtain ⟨N, hN⟩ := exists_nat_gt ((Chebyshev.theta X + X) / ε)
  refine ⟨N, ?_⟩
  intro k hk x hx0 hx1
  let t : ℝ := x * (k : ℝ)
  have ht0 : 0 ≤ t := mul_nonneg hx0 (Nat.cast_nonneg k)
  have htk : t ≤ (k : ℝ) := by
    simpa [t] using mul_le_mul_of_nonneg_right hx1 (Nat.cast_nonneg k)
  change |Chebyshev.theta t - t| ≤ ε * (k : ℝ)
  by_cases ht : X ≤ t
  · exact (hlarge t ht).trans (mul_le_mul_of_nonneg_left htk he.le)
  · have htX : t ≤ X := (lt_of_not_ge ht).le
    have hθ0 := Chebyshev.theta_nonneg t
    have hθX0 := Chebyshev.theta_nonneg X
    have hmono := Chebyshev.theta_mono htX
    have hbounded : |Chebyshev.theta t - t| ≤ Chebyshev.theta X + X := by
      apply abs_le.mpr
      constructor <;> linarith
    have hkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hbound := (div_le_iff₀ he).mp (hN.le.trans hkR)
    exact hbounded.trans (by simpa only [mul_comm (k : ℝ) ε] using hbound)

/-- The finite window in the actual profile equals the prime-support
difference between its real scaled endpoints. The cutoff p<=K/5
is redundant here because the profile right endpoint is <=1/5. -/
theorem windowPrimes_eq_sdiff (P : RationalProfile) (hP : P.Valid)
    (k : ℕ) (hk : 0 < k) (i : P.Index) :
    P.windowPrimes k i =
      Nat.primesLE ⌊((P.cell i).right : ℝ) * (k : ℝ)⌋₊ \
        Nat.primesLE ⌊((P.cell i).left : ℝ) * (k : ℝ)⌋₊ := by
  let a : ℝ := ((P.cell i).left : ℝ) * (k : ℝ)
  let b : ℝ := ((P.cell i).right : ℝ) * (k : ℝ)
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have ha0 : (0 : ℝ) ≤ ((P.cell i).left : ℝ) := by
    exact_mod_cast hP.left_nonneg i
  have hab0 : ((P.cell i).left : ℝ) ≤ ((P.cell i).right : ℝ) := by
    exact_mod_cast hP.ordered i
  have ha : 0 ≤ a := mul_nonneg ha0 (Nat.cast_nonneg k)
  have hab : a ≤ b := mul_le_mul_of_nonneg_right hab0 (Nat.cast_nonneg k)
  have hb : 0 ≤ b := ha.trans hab
  ext p
  change p ∈ P.windowPrimes k i ↔
    p ∈ Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊
  constructor
  · intro hp
    obtain ⟨_, hp', hlo, hhi⟩ := Finset.mem_filter.mp hp
    have hloQ := (lt_div_iff₀ hkQ).mp hlo
    have hhiQ := (div_le_iff₀ hkQ).mp hhi
    have hloR : a < (p : ℝ) := by
      dsimp [a]
      exact_mod_cast hloQ
    have hhiR : (p : ℝ) ≤ b := by
      dsimp [b]
      exact_mod_cast hhiQ
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff hb).mpr hhiR, hp'⟩, ?_⟩
    intro hbad
    exact (not_le_of_gt hloR)
      ((Nat.le_floor_iff ha).mp (Nat.mem_primesLE.mp hbad).1)
  · intro hp
    obtain ⟨hupper, hnotlower⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hupper, hprime⟩ := Nat.mem_primesLE.mp hupper
    have hhiR : (p : ℝ) ≤ b := (Nat.le_floor_iff hb).mp hupper
    have hloR : a < (p : ℝ) := by
      apply lt_of_not_ge
      intro hbad
      exact hnotlower (Nat.mem_primesLE.mpr
        ⟨(Nat.le_floor_iff ha).mpr hbad, hprime⟩)
    have hloQ : (P.cell i).left * (k : ℚ) < (p : ℚ) := by
      dsimp [a] at hloR
      exact_mod_cast hloR
    have hhiQ : (p : ℚ) ≤ (P.cell i).right * (k : ℚ) := by
      dsimp [b] at hhiR
      exact_mod_cast hhiR
    have hcutQ := hhiQ.trans
      (mul_le_mul_of_nonneg_right (hP.right_le_cut i) hkQ.le)
    have hfiveQ : (p : ℚ) * 5 ≤ (k : ℚ) := by linarith only [hcutQ]
    have hfive : p * 5 ≤ k := by exact_mod_cast hfiveQ
    have hcut : p ≤ k / 5 := by omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcut),
        hprime, (lt_div_iff₀ hkQ).mpr hloQ, (div_le_iff₀ hkQ).mpr hhiQ⟩

theorem windowMass_eq_theta_difference (P : RationalProfile) (hP : P.Valid)
    (k : ℕ) (hk : 0 < k) (i : P.Index) :
    P.windowMass k i =
      Chebyshev.theta (((P.cell i).right : ℝ) * (k : ℝ)) -
      Chebyshev.theta (((P.cell i).left : ℝ) * (k : ℝ)) := by
  let a : ℝ := ((P.cell i).left : ℝ) * (k : ℝ)
  let b : ℝ := ((P.cell i).right : ℝ) * (k : ℝ)
  have hleft : (0 : ℝ) ≤ ((P.cell i).left : ℝ) := by
    exact_mod_cast hP.left_nonneg i
  have horder : ((P.cell i).left : ℝ) ≤ ((P.cell i).right : ℝ) := by
    exact_mod_cast hP.ordered i
  have ha : 0 ≤ a := mul_nonneg hleft (Nat.cast_nonneg k)
  have hab : a ≤ b := mul_le_mul_of_nonneg_right horder (Nat.cast_nonneg k)
  have hb : 0 ≤ b := ha.trans hab
  have hsub : Nat.primesLE ⌊a⌋₊ ⊆ Nat.primesLE ⌊b⌋₊ := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff hb).mpr (((Nat.le_floor_iff ha).mp hle).trans hab), hprime⟩
  rw [RationalProfile.windowMass, windowPrimes_eq_sdiff P hP k hk i]
  change (∑ p ∈ Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊,
    Real.log (p : ℝ)) = Chebyshev.theta b - Chebyshev.theta a
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  have hs := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
  linarith only [hs]

/-- Every valid rational profile gets the precise width-plus-slack
upper bound from a single classical theta-PNT attachment. -/
theorem window_bound (h : ThetaPNT) (P : RationalProfile) (hP : P.Valid)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ i : P.Index,
      P.windowMass k i ≤ ((P.width i : ℝ) + ε) * (k : ℝ) := by
  obtain ⟨N, hN⟩ := scaled_error h (ε / 2) (half_pos he)
  refine ⟨max N 1, ?_⟩
  intro k hk i
  have hkN := (le_max_left N 1).trans hk
  have hkp : 0 < k := (by decide : 0 < 1).trans_le ((le_max_right N 1).trans hk)
  have hl0 : (0 : ℝ) ≤ ((P.cell i).left : ℝ) := by
    exact_mod_cast hP.left_nonneg i
  have hlr : ((P.cell i).left : ℝ) ≤ ((P.cell i).right : ℝ) := by
    exact_mod_cast hP.ordered i
  have hr5 : ((P.cell i).right : ℝ) ≤ (1 : ℝ) / 5 := by
    simpa using (Rat.cast_le (K := ℝ)).2 (hP.right_le_cut i)
  have hr1 : ((P.cell i).right : ℝ) ≤ 1 := hr5.trans (by norm_num)
  have hl := hN k hkN ((P.cell i).left : ℝ) hl0 (hlr.trans hr1)
  have hr := hN k hkN ((P.cell i).right : ℝ) (hl0.trans hlr) hr1
  rw [windowMass_eq_theta_difference P hP k hkp i]
  have hw : (P.width i : ℝ) =
      ((P.cell i).right : ℝ) - ((P.cell i).left : ℝ) := by
    simp [RationalProfile.width]
  rw [hw]
  nlinarith only [(abs_le.mp hl).1, (abs_le.mp hr).2]

end Zeta7Spine.L1RNG.PrimeWindowTemplate
