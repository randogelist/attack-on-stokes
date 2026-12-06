import ZetaOddExceptionalPhase
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr

/-!
# Odd-zeta soft conditional master

A new arithmetic route uses the actual determinant phase at m = k*k.
The only analytical input of this route is the determinant error limit.
The factorial recurrence and separation criterion are proved below, not
assumed as rationality obstructions. The cofinal separation itself is
OPEN. The two previously native-compiled conditional receivers and a
direct von Mangoldt saving receiver are alternative inputs, not extra
hypotheses of the factorial route.

See Zeta7-Soft-Master.txt for the derivation and evidence boundaries.
Prepared source; no native pass or certification for this module yet.
-/

set_option autoImplicit false
noncomputable section

open scoped Topology BigOperators
open Filter

namespace ZetaOdd.SoftMaster

def gridSize (k : ℕ) : ℕ := 2 ^ (k * k)

def factorialPhase (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * (ZetaOdd.determinantApproximant (gridSize k) : ℝ)

/-- No independent phase sequence is selected: this is the existing
determinant phase restricted to square indices. -/
theorem factorialPhase_eq_original (k : ℕ) :
    factorialPhase k = (ZetaOdd.phase (k * k) : ℝ) := by
  simp only [factorialPhase, gridSize, ZetaOdd.phase, Nat.sqrt_eq, Rat.cast_mul,
    Rat.cast_natCast]

/-- The on-paper Christoffel determinant limit, separated from all circle
and prime-counting providers. -/
def DeterminantRate : Prop :=
  Tendsto (fun n : ℕ =>
    (n : ℝ) ^ 12 * (ZetaOdd.zetaSeven - (ZetaOdd.determinantApproximant n : ℝ)))
    atTop (𝓝 (120 : ℝ))

def FactorialAccuracy : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ((k : ℝ) + 1) *
      |factorialPhase k - (k.factorial : ℝ) * ZetaOdd.zetaSeven| ≤ (1 / 8 : ℝ)

private theorem gridSize_ge (k : ℕ) (hk : 1 ≤ k) :
    k ≤ gridSize k := by
  unfold gridSize
  calc
    k ≤ k * k := by simpa using Nat.mul_le_mul_left k hk
    _ ≤ 2 * (k * k) := by omega
    _ ≤ (2 : ℕ) ^ (k * k) := Nat.mul_le_pow (by decide : (2 : ℕ) ≠ 1) _

private theorem weightedFactorialBound (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) + 1) * (k.factorial : ℝ) ≤ (gridSize k : ℝ) ^ 4 := by
  have hb : k + 1 ≤ (2 : ℕ) ^ (k + 1) :=
    (show k + 1 ≤ 2 * (k + 1) by omega).trans
      (Nat.mul_le_pow (by decide : (2 : ℕ) ≠ 1) _)
  have he : k + 1 ≤ 2 * k := by omega
  have hs : (k + 1) * (k + 1) ≤ k * k * 4 := by
    calc
      _ ≤ (2 * k) * (2 * k) := Nat.mul_le_mul he he
      _ = _ := by ring
  have hn : (k + 1).factorial ≤ (gridSize k) ^ 4 := by
    unfold gridSize
    calc
      _ ≤ (k + 1) ^ (k + 1) := Nat.factorial_le_pow _
      _ ≤ ((2 : ℕ) ^ (k + 1)) ^ (k + 1) := Nat.pow_le_pow_left hb _
      _ = (2 : ℕ) ^ ((k + 1) * (k + 1)) := (Nat.pow_mul _ _ _).symm
      _ ≤ (2 : ℕ) ^ (k * k * 4) := Nat.pow_le_pow_right (by decide) hs
      _ = _ := Nat.pow_mul _ _ _
  have hr : ((k + 1).factorial : ℝ) ≤ (gridSize k : ℝ) ^ 4 := by
    exact_mod_cast hn
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at hr
  exact hr

/-- Derive the accuracy needed by the integer locking argument from the
actual determinant rate, rather than taking an implication from rationality
as a new input. -/
theorem factorialAccuracy_of_determinantRate (H : DeterminantRate) :
    FactorialAccuracy := by
  unfold DeterminantRate at H
  obtain ⟨N₁, h₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp H).1 (-121 : ℝ) (by norm_num))
  obtain ⟨N₂, h₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp H).2 (121 : ℝ) (by norm_num))
  refine ⟨max 32 (max N₁ N₂), ?_⟩
  intro k hk
  have hk32 : 32 ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := (show 1 ≤ (32 : ℕ) by decide).trans hk32
  have hkn := gridSize_ge k hk1
  have hN₁ : N₁ ≤ gridSize k :=
    ((le_max_left N₁ N₂).trans ((le_max_right 32 (max N₁ N₂)).trans hk)).trans hkn
  have hN₂ : N₂ ≤ gridSize k :=
    ((le_max_right N₁ N₂).trans ((le_max_right 32 (max N₁ N₂)).trans hk)).trans hkn
  have hn32 : (32 : ℝ) ≤ (gridSize k : ℝ) := by
    exact_mod_cast hk32.trans hkn
  have hnpos : 0 < (gridSize k : ℝ) := by linarith
  have hnabs :
      (gridSize k : ℝ)^12 *
        |ZetaOdd.zetaSeven - (ZetaOdd.determinantApproximant (gridSize k) : ℝ)| ≤ 121 := by
    calc
      _ = |(gridSize k : ℝ)^12 *
          (ZetaOdd.zetaSeven - (ZetaOdd.determinantApproximant (gridSize k) : ℝ))| := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hnpos.le _)]
      _ ≤ _ := abs_le.mpr ⟨(h₁ _ hN₁).le, (h₂ _ hN₂).le⟩
  have hp8 : (32 : ℝ)^8 ≤ (gridSize k : ℝ)^8 := by gcongr
  calc
    ((k : ℝ) + 1) *
        |factorialPhase k - (k.factorial : ℝ) * ZetaOdd.zetaSeven| =
      (((k : ℝ) + 1) * (k.factorial : ℝ)) *
        |ZetaOdd.zetaSeven - (ZetaOdd.determinantApproximant (gridSize k) : ℝ)| := by
      unfold factorialPhase
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
      ring
    _ ≤ (gridSize k : ℝ)^4 *
        |ZetaOdd.zetaSeven - (ZetaOdd.determinantApproximant (gridSize k) : ℝ)| :=
      mul_le_mul_of_nonneg_right (weightedFactorialBound k hk1) (abs_nonneg _)
    _ ≤ 121 / (gridSize k : ℝ)^8 := by
      apply (le_div_iff₀ (pow_pos hnpos _)).2
      calc
        _ = (gridSize k : ℝ)^12 *
            |ZetaOdd.zetaSeven - (ZetaOdd.determinantApproximant (gridSize k) : ℝ)| := by ring
        _ ≤ _ := hnabs
    _ ≤ (1 / 8 : ℝ) := by
      apply (div_le_iff₀ (pow_pos hnpos _)).2
      exact (show (121 : ℝ) ≤ (1 / 8 : ℝ) * 32^8 by norm_num).trans
        (mul_le_mul_of_nonneg_left hp8 (by norm_num))

/-- The new open arithmetic admission, involving only rational determinant
phases and the integer lattice, not primes, GRH, or the value of zeta. -/
def CofinalFactorialSeparation : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∀ b : ℤ,
    (1 / 4 : ℝ) ≤ ((k : ℝ) + 1) * |factorialPhase k - (b : ℝ)|

/-- Rational denominator clearing by the factorial, with no analytic
provider. -/
theorem factorialClearsRat (r : ℚ) (k : ℕ) (hk : r.den ≤ k) :
    ∃ b : ℤ, (k.factorial : ℝ) * (r : ℝ) = (b : ℝ) := by
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero r.den_nz) hk
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  refine ⟨(t : ℤ) * r.num, ?_⟩
  rw [Rat.cast_def, ht]
  push_cast
  field_simp [hd] <;> ring

/-- The easy, sufficient direction of the new certificate. -/
theorem irrational_of_factorialSeparation
    (A : FactorialAccuracy) (D : CofinalFactorialSeparation) :
    Irrational ZetaOdd.zetaSeven := by
  classical
  by_contra hirr
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hirr
  obtain ⟨N, hN⟩ := A
  obtain ⟨k, hk, hsep⟩ := D (max N r.den)
  obtain ⟨b, hb⟩ := factorialClearsRat r k ((le_max_right _ _).trans hk)
  have h := hN k ((le_max_left _ _).trans hk)
  rw [hr, hb] at h
  linarith [hsep b]

/-- If two successive factorial multiples are sufficiently close to
integers, those integers are forced to obey the factorial recurrence. -/
theorem factorialLockStep (x : ℝ) (b : ℕ → ℤ) (k : ℕ)
    (h₀ : ((k : ℝ) + 1) * |(k.factorial : ℝ) * x - (b k : ℝ)| ≤ (3 / 8 : ℝ))
    (h₁ : (((k + 1 : ℕ) : ℝ) + 1) *
      |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| ≤ (3 / 8 : ℝ)) :
    b (k + 1) = ((k + 1 : ℕ) : ℤ) * b k := by
  have ha : |((k : ℝ) + 1) * ((k.factorial : ℝ) * x - (b k : ℝ))| ≤
      (3 / 8 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
    exact h₀
  have hb : |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| ≤
      (3 / 8 : ℝ) := by
    calc
      _ = 1 * |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| := by ring
      _ ≤ (((k + 1 : ℕ) : ℝ) + 1) *
          |((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)| := by
        have hnonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hscale : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by linarith
        exact mul_le_mul_of_nonneg_right hscale (abs_nonneg _)
      _ ≤ _ := h₁
  let d : ℤ := b (k + 1) - ((k + 1 : ℕ) : ℤ) * b k
  have hd : (d : ℝ) =
      ((k : ℝ) + 1) * ((k.factorial : ℝ) * x - (b k : ℝ)) -
      (((k + 1).factorial : ℝ) * x - (b (k + 1) : ℝ)) := by
    dsimp [d]
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hla := (abs_le.mp ha).1
  have hua := (abs_le.mp ha).2
  have hlb := (abs_le.mp hb).1
  have hub := (abs_le.mp hb).2
  have hlo : (-1 : ℝ) < (d : ℝ) := by linarith
  have hhi : (d : ℝ) < 1 := by linarith
  have hli : (-1 : ℤ) < d := by exact_mod_cast hlo
  have hri : d < (1 : ℤ) := by exact_mod_cast hhi
  have hd0 : d = 0 := by omega
  exact sub_eq_zero.mp hd0

/-- Eventual factorial locking forces a single rational limit. This lemma
is independent of zeta and of all determinant and prime-power inputs. -/
theorem not_irrational_of_eventual_factorialNear
    (x : ℝ) (N : ℕ) (b : ℕ → ℤ)
    (h : ∀ k : ℕ, N ≤ k →
      ((k : ℝ) + 1) * |(k.factorial : ℝ) * x - (b k : ℝ)| ≤ (3 / 8 : ℝ)) :
    ¬ Irrational x := by
  let u : ℕ → ℝ := fun k => (b k : ℝ) / (k.factorial : ℝ)
  have hstep : ∀ k : ℕ, N ≤ k → u (k + 1) = u k := by
    intro k hk
    have hb := factorialLockStep x b k (h k hk) (h (k + 1) (by omega))
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hkpos : 0 < (k : ℝ) + 1 := by positivity
    dsimp [u]
    rw [hb, Nat.factorial_succ]
    push_cast
    field_simp [hf.ne', hkpos.ne'] <;> ring
  have hconst : ∀ j : ℕ, u (N + j) = u N := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, hstep (N + j) (by omega), ih]
  have hconst' : ∀ k : ℕ, N ≤ k → u k = u N := by
    intro k hk
    have he : N + (k - N) = k := by omega
    simpa only [he] using hconst (k - N)
  have hbounded : ∀ k : ℕ, N ≤ k → ((k : ℝ) + 1) * |x - u N| ≤ (3 / 8 : ℝ) := by
    intro k hk
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hf1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast (Nat.one_le_of_lt (Nat.factorial_pos k))
    have he : (k.factorial : ℝ) * (x - u k) =
        (k.factorial : ℝ) * x - (b k : ℝ) := by
      dsimp [u]
      field_simp [hf.ne'] <;> ring
    have hu := h k hk
    rw [← he, abs_mul, abs_of_nonneg hf.le] at hu
    have hsmall : |x - u k| ≤ (k.factorial : ℝ) * |x - u k| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hf1 (abs_nonneg (x - u k))
    rw [← hconst' k hk]
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans hu
  have hlim : x = u N := by
    by_contra hn
    have hd : 0 < |x - u N| := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / |x - u N|)
    let k := max N M
    have hNk : N ≤ k := le_max_left _ _
    have hMk : M ≤ k := le_max_right _ _
    have hcast : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMk
    have hlarge : (1 : ℝ) < (M : ℝ) * |x - u N| :=
      (div_lt_iff₀ hd).mp hM
    have hsmall := hbounded k hNk
    have hmono : (M : ℝ) * |x - u N| ≤ ((k : ℝ) + 1) * |x - u N| :=
      mul_le_mul_of_nonneg_right (by linarith) hd.le
    linarith
  intro hi
  have hden : (N.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  apply (irrational_iff_ne_rational x).mp hi (b N) (N.factorial : ℤ) hden
  simpa only [u, Int.cast_natCast] using hlim

/-- The converse uses the factorial recurrence, not a prime-counting
equidistribution assertion. Under the determinant approximation provider,
the cofinal arithmetic criterion is necessary as well as sufficient. -/
theorem factorialSeparation_of_irrational
    (A : FactorialAccuracy) (I : Irrational ZetaOdd.zetaSeven) :
    CofinalFactorialSeparation := by
  classical
  by_contra hnot
  unfold CofinalFactorialSeparation at hnot
  push_neg at hnot
  obtain ⟨N, hN⟩ := hnot
  obtain ⟨M, hM⟩ := A
  have hchoose : ∀ k : ℕ, ∃ b : ℤ, max N M ≤ k →
      ((k : ℝ) + 1) * |(k.factorial : ℝ) * ZetaOdd.zetaSeven - (b : ℝ)| ≤ (3 / 8 : ℝ) := by
    intro k
    by_cases hk : max N M ≤ k
    · obtain ⟨b, hb⟩ := hN k ((le_max_left _ _).trans hk)
      refine ⟨b, fun _ => ?_⟩
      have hw : 0 ≤ (k : ℝ) + 1 := by positivity
      have h₀ : |((k : ℝ) + 1) * (factorialPhase k - (b : ℝ))| ≤ (1 / 4 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hw]
        exact hb.le
      have h₁ : |((k : ℝ) + 1) *
          (factorialPhase k - (k.factorial : ℝ) * ZetaOdd.zetaSeven)| ≤ (1 / 8 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hw]
        exact hM k ((le_max_right _ _).trans hk)
      have he : ((k : ℝ) + 1) * ((k.factorial : ℝ) * ZetaOdd.zetaSeven - (b : ℝ)) =
          ((k : ℝ) + 1) * (factorialPhase k - (b : ℝ)) -
          ((k : ℝ) + 1) * (factorialPhase k - (k.factorial : ℝ) * ZetaOdd.zetaSeven) := by ring
      have ht : |((k : ℝ) + 1) * ((k.factorial : ℝ) * ZetaOdd.zetaSeven - (b : ℝ))| ≤
          (3 / 8 : ℝ) := by
        rw [he]
        have hl₀ := (abs_le.mp h₀).1
        have hu₀ := (abs_le.mp h₀).2
        have hl₁ := (abs_le.mp h₁).1
        have hu₁ := (abs_le.mp h₁).2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [abs_mul, abs_of_nonneg hw] at ht
    · exact ⟨0, fun h => (hk h).elim⟩
  choose b hb using hchoose
  exact not_irrational_of_eventual_factorialNear ZetaOdd.zetaSeven (max N M) b hb I

theorem ZETA7_FACTORIAL_SEPARATION_IFF
    (H : DeterminantRate) :
    Irrational ZetaOdd.zetaSeven ↔ CofinalFactorialSeparation := by
  let A := factorialAccuracy_of_determinantRate H
  exact ⟨factorialSeparation_of_irrational A, irrational_of_factorialSeparation A⟩

/-- A direct single-cutoff von Mangoldt admission. No mean-square domination
is required. The Vaughan intermediate-denominator route is a paper-level
sufficient way to obtain this exact admission. -/
def CofinalVonMangoldtSaving : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    ‖ExceptionalPhase.residuePrimeSum (ExceptionalPhase.modulus m)
      (ExceptionalPhase.selectedNumerator m) (ExceptionalPhase.cutoff m)‖ ≤
        (1 / 4 : ℝ) * (ExceptionalPhase.cutoff m : ℝ) ∧
    ‖ExceptionalPhase.residueCorrection (ExceptionalPhase.modulus m)‖ ≤ (1 / 8 : ℝ)

theorem exclusion_of_vonMangoldtSaving (S : CofinalVonMangoldtSaving) :
    ExceptionalPhase.CofinalExceptionalExclusion := by
  intro N
  obtain ⟨m, hm, hsum, hc⟩ := S N
  have hX : 0 < (ExceptionalPhase.cutoff m : ℝ) := by
    exact_mod_cast ExceptionalPhase.cutoff_pos m
  have herr :
      ‖ExceptionalPhase.residuePrimeError (ExceptionalPhase.modulus m)
        (ExceptionalPhase.selectedNumerator m) (ExceptionalPhase.cutoff m)‖ ≤
          (3 / 8 : ℝ) * (ExceptionalPhase.cutoff m : ℝ) := by
    unfold ExceptionalPhase.residuePrimeError
    calc
      _ ≤ ‖ExceptionalPhase.residuePrimeSum (ExceptionalPhase.modulus m)
          (ExceptionalPhase.selectedNumerator m) (ExceptionalPhase.cutoff m)‖ +
          ‖ExceptionalPhase.residueCorrection (ExceptionalPhase.modulus m) *
            (ExceptionalPhase.cutoff m : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_natCast]
        linarith [mul_le_mul_of_nonneg_right hc hX.le]
  refine ⟨m, hm, ?_⟩
  intro he
  have hh := ((ExceptionalPhase.mem_exceptionalSet _ _ _).mp he).2
  unfold ExceptionalPhase.normalizedMagnitude at hh
  have hl := (le_div_iff₀ hX).mp hh
  linarith

theorem ZETA7_IRRATIONAL_OF_VON_MANGOLDT_SAVING
    (P : ExceptionalPhase.CoherenceProviders) (S : CofinalVonMangoldtSaving) :
    Irrational ZetaOdd.zetaSeven :=
  ExceptionalPhase.ZETA7_IRRATIONAL_OF_COFINAL_EXCEPTIONAL_EXCLUSION P
    (exclusion_of_vonMangoldtSaving S)

/-- The master is a disjunction of independently sufficient, exact
conditional routes. No route is asserted to be inhabited. The earlier
native proofs are imported unchanged. -/
inductive ClosureRoute : Prop
  | factorial (rate : DeterminantRate) (admission : CofinalFactorialSeparation)
  | vonMangoldt (P : ExceptionalPhase.CoherenceProviders) (S : CofinalVonMangoldtSaving)
  | exceptional (P : ExceptionalPhase.CoherenceProviders)
      (E : ExceptionalPhase.CofinalExceptionalExclusion)
  | grh (P : ExceptionalPhase.CoherenceProviders)
      (H : ExceptionalPhase.GRHSpecializedMeanSquare)
      (D : ExceptionalPhase.CofinalMeanSquareDominance)
  | circle (R : ℕ → ℂ → ℂ) (P : ZetaOdd.CircleProviders R)
      (H : ZetaOdd.CofinalSubexponential (ZetaOdd.mixedCircleEnergy R))

theorem ZETA7_SOFT_A_TIER_MASTER (route : ClosureRoute) :
    Irrational ZetaOdd.zetaSeven := by
  cases route with
  | factorial H D => exact (ZETA7_FACTORIAL_SEPARATION_IFF H).2 D
  | vonMangoldt P S => exact ZETA7_IRRATIONAL_OF_VON_MANGOLDT_SAVING P S
  | exceptional P E => exact ExceptionalPhase.ZETA7_IRRATIONAL_OF_COFINAL_EXCEPTIONAL_EXCLUSION P E
  | grh P H D => exact ExceptionalPhase.GRH_AHVRPNT_ZETA7_EXCEPTIONAL_PHASE_EXCLUSION P H D
  | circle R P H => exact ZetaOdd.HVR_GP_AHVRPNT_ZETA7_IRRATIONALITY R P H

end ZetaOdd.SoftMaster
