import ConditionalClosure
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace AdaptiveEndpoint

open CollatzAP
open scoped BigOperators

/-- The actual odd part, with its standard harmless extension to zero. -/
def core (n : Nat) : Nat := n / 2 ^ n.factorization 2

theorem core_pos {n : Nat} (hn : 0 < n) : 0 < core n :=
  Nat.ordCompl_pos 2 (by omega)

theorem core_odd {n : Nat} (hn : 0 < n) : core n % 2 = 1 := by
  have hd : ¬ 2 ∣ core n := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hm := Nat.mod_lt (core n) (by decide : 0 < 2)
  have hz : core n % 2 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
  omega

theorem core_of_odd {n : Nat} (ho : n % 2 = 1) : core n = n := by
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr
  right
  intro hd
  have := Nat.mod_eq_zero_of_dvd hd
  omega

theorem core_factorization (n : Nat) : 2 ^ n.factorization 2 * core n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

@[simp] theorem core_one : core 1 = 1 := core_of_odd (by decide)

theorem core_two : core 2 = 1 := by
  simpa only [core, pow_one] using
    (Nat.ordCompl_self_pow (p := 2) (k := 1) Nat.prime_two)

theorem core_four : core 4 = 1 := by
  simpa only [core, show (2 : Nat) ^ 2 = 4 from rfl] using
    (Nat.ordCompl_self_pow (p := 2) (k := 2) Nat.prime_two)

theorem core_double (n : Nat) : core (2 * n) = core n := by
  have h := Nat.ordCompl_mul 2 n 2
  change core (2 * n) = core 2 * core n at h
  simpa only [core_two, one_mul] using h

theorem terminates_double (n : Nat) : Terminates (2 * n) ↔ Terminates n := by
  have hm : Meets (2 * n) n := ⟨1, 0, h_double n⟩
  exact ⟨terminates_of_meets (meets_symm hm), terminates_of_meets hm⟩

theorem bad_double (n : Nat) :
    ConditionalClosure.Bad (2 * n) ↔ ConditionalClosure.Bad n := by
  constructor
  · rintro ⟨hp, ht⟩
    exact ⟨by omega, fun h => ht ((terminates_double n).mpr h)⟩
  · rintro ⟨hp, ht⟩
    exact ⟨by omega, fun h => ht ((terminates_double n).mp h)⟩

theorem terminates_pow_two (k n : Nat) :
    Terminates (2 ^ k * n) ↔ Terminates n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by rw [pow_succ]; ring
    rw [he, terminates_double, ih]

theorem terminates_core {n : Nat} (hn : 0 < n) :
    Terminates (core n) ↔ Terminates n := by
  have h := terminates_pow_two (n.factorization 2) (core n)
  rw [core_factorization] at h
  exact h.symm

def syracuse (n : Nat) : Nat := core (3 * n + 1)
def valuation (n : Nat) : Nat := (3 * n + 1).factorization 2

theorem valuation_eq_padic (n : Nat) : valuation n = padicValNat 2 (3 * n + 1) :=
  Nat.factorization_def _ Nat.prime_two

theorem syracuse_pos (n : Nat) : 0 < syracuse n := core_pos (by omega)
theorem syracuse_odd (n : Nat) : syracuse n % 2 = 1 := core_odd (by omega)

theorem syracuse_factorization (n : Nat) :
    2 ^ valuation n * syracuse n = 3 * n + 1 := core_factorization _

theorem valuation_pos {n : Nat} (ho : n % 2 = 1) : 0 < valuation n := by
  apply Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega)
  apply Nat.dvd_of_mod_eq_zero
  omega

@[simp] theorem syracuse_one : syracuse 1 = 1 := by
  change core 4 = 1
  exact core_four

theorem terminates_odd_affine {n : Nat} (ho : n % 2 = 1) :
    Terminates (3 * n + 1) ↔ Terminates n := by
  have hm := CollatzDensity.ordinary_step_meets n
  have hc : CollatzDensity.C n = 3 * n + 1 := by
    simp only [CollatzDensity.C, if_neg (show n % 2 ≠ 0 by omega)]
  rw [hc] at hm
  exact ⟨terminates_of_meets hm, terminates_of_meets (meets_symm hm)⟩

theorem terminates_syracuse {n : Nat} (hn : 0 < n) (ho : n % 2 = 1) :
    Terminates (syracuse n) ↔ Terminates n :=
  (terminates_core (by omega : 0 < 3 * n + 1)).trans (terminates_odd_affine ho)

def sOrbit : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => syracuse (sOrbit k n)

@[simp] theorem sOrbit_zero (n : Nat) : sOrbit 0 n = n := rfl
@[simp] theorem sOrbit_succ (k n : Nat) : sOrbit (k + 1) n = syracuse (sOrbit k n) := rfl

theorem sOrbit_add (a b n : Nat) : sOrbit (a + b) n = sOrbit a (sOrbit b n) := by
  induction a with
  | zero => simp
  | succ a ih => simpa only [Nat.succ_add, sOrbit_succ] using congrArg syracuse ih

theorem sOrbit_succ_first (k n : Nat) : sOrbit (k + 1) n = sOrbit k (syracuse n) := by
  simpa only [sOrbit_succ, sOrbit_zero] using sOrbit_add k 1 n

theorem sOrbit_pos (k : Nat) {n : Nat} (hn : 0 < n) : 0 < sOrbit k n := by
  cases k with
  | zero => exact hn
  | succ k => exact syracuse_pos _

theorem sOrbit_odd (k : Nat) {n : Nat} (ho : n % 2 = 1) : sOrbit k n % 2 = 1 := by
  cases k with
  | zero => exact ho
  | succ k => exact syracuse_odd _

@[simp] theorem sOrbit_one (k : Nat) : sOrbit k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sOrbit_succ, ih, syracuse_one]

theorem terminates_sOrbit (k : Nat) {n : Nat} (hn : 0 < n) (ho : n % 2 = 1) :
    Terminates (sOrbit k n) ↔ Terminates n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (terminates_syracuse (sOrbit_pos k hn) (sOrbit_odd k ho)).trans ih

theorem core_H_even {n : Nat} (he : n % 2 = 0) : core (H n) = core n := by
  have hn2 : n = 2 * (n / 2) := by omega
  rw [H, if_pos he]
  conv_rhs => rw [hn2, core_double]

theorem core_H_odd {n : Nat} (ho : n % 2 = 1) : core (H n) = syracuse n := by
  have he : n % 2 ≠ 0 := by omega
  have hn2 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
  rw [H, if_neg he]
  change core ((3 * n + 1) / 2) = core (3 * n + 1)
  conv_rhs => rw [hn2, core_double]

theorem shortcut_hit_implies_syr_hit (t n : Nat) (hn : 0 < n)
    (hh : orbit t n = 1) : ∃ k, sOrbit k (core n) = 1 := by
  induction t generalizing n with
  | zero =>
    have he : n = 1 := hh
    subst n
    exact ⟨0, core_one⟩
  | succ t ih =>
    rw [orbit_succ_first] at hh
    obtain ⟨k, hk⟩ := ih (H n) (CollatzDensity.h_positive n hn) hh
    by_cases he : n % 2 = 0
    · exact ⟨k, by simpa only [core_H_even he] using hk⟩
    · have ho : n % 2 = 1 := by omega
      refine ⟨k + 1, ?_⟩
      rw [core_of_odd ho, sOrbit_succ_first]
      simpa only [core_H_odd ho] using hk

theorem terminates_iff_syr_hit {n : Nat} (hn : 0 < n) :
    Terminates n ↔ ∃ k, sOrbit k (core n) = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    exact shortcut_hit_implies_syr_hit t n hn ht
  · rintro ⟨k, hk⟩
    apply (terminates_core hn).mp
    apply (terminates_sOrbit k (core_pos hn) (core_odd hn)).mp
    rw [hk]
    exact ⟨0, rfl⟩

theorem bad_core {n : Nat} (hb : ConditionalClosure.Bad n) :
    ConditionalClosure.Bad (core n) :=
  ⟨core_pos hb.1, fun h => hb.2 ((terminates_core hb.1).mp h)⟩

theorem bad_sOrbit (k : Nat) {n : Nat} (hb : ConditionalClosure.Bad n)
    (ho : n % 2 = 1) : ConditionalClosure.Bad (sOrbit k n) :=
  ⟨sOrbit_pos k hb.1, fun h => hb.2 ((terminates_sOrbit k hb.1 ho).mp h)⟩

theorem bad_ne_one {n : Nat} (hb : ConditionalClosure.Bad n) : n ≠ 1 := by
  intro he
  apply hb.2
  rw [he]
  exact ⟨0, rfl⟩

theorem bad_sOrbit_core_ne_one (k : Nat) {n : Nat} (hb : ConditionalClosure.Bad n) :
    sOrbit k (core n) ≠ 1 :=
  bad_ne_one (bad_sOrbit k (bad_core hb) (core_odd hb.1))

noncomputable def stepLoss (n : Nat) : Real :=
  Real.log ((4 * (n : Real)) / (3 * (n : Real) + 1))

noncomputable def kappa : Real := Real.log ((6 : Real) / 5)

theorem kappa_pos : 0 < kappa := Real.log_pos (by norm_num)

noncomputable abbrev stepGap : Real := kappa

theorem stepGap_pos : 0 < stepGap := kappa_pos

theorem stepLoss_nonneg {n : Nat} (hn : 0 < n) : 0 ≤ stepLoss n := by
  apply Real.log_nonneg
  apply (le_div_iff₀ (by positivity : (0 : Real) < 3 * n + 1)).mpr
  have hnR : (1 : Real) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  nlinarith

theorem stepLoss_ge_kappa {n : Nat} (hn : 3 ≤ n) : kappa ≤ stepLoss n := by
  apply Real.log_le_log (by norm_num : (0 : Real) < 6 / 5)
  apply (div_le_div_iff₀ (by norm_num : (0 : Real) < 5)
    (by positivity : (0 : Real) < 3 * n + 1)).mpr
  have hnR : (3 : Real) ≤ n := by exact_mod_cast hn
  nlinarith

@[simp] theorem stepLoss_one : stepLoss 1 = 0 := by norm_num [stepLoss]

def valuationSum (T n : Nat) : Nat := ∑ j ∈ Finset.range T, valuation (sOrbit j n)
noncomputable def lossSum (T n : Nat) : Real :=
  ∑ j ∈ Finset.range T, stepLoss (sOrbit j n)
noncomputable def numerator (T n : Nat) : Real := Real.log (sOrbit T n) + lossSum T n

theorem valuationSum_succ (T n : Nat) :
    valuationSum (T + 1) n = valuationSum T n + valuation (sOrbit T n) := by
  simp only [valuationSum, Finset.sum_range_succ]

theorem valuationSum_succ_first (T n : Nat) :
    valuationSum (T + 1) n = valuation n + valuationSum T (syracuse n) := by
  induction T with
  | zero => simp [valuationSum]
  | succ T ih =>
    rw [valuationSum_succ, ih, sOrbit_succ_first, valuationSum_succ]
    omega

theorem lossSum_succ (T n : Nat) :
    lossSum (T + 1) n = lossSum T n + stepLoss (sOrbit T n) := by
  simp only [lossSum, Finset.sum_range_succ]

theorem step_log {n : Nat} (hn : 0 < n) :
    Real.log (syracuse n) + stepLoss n =
      (2 - (valuation n : Real)) * Real.log 2 + Real.log n := by
  have hnR : (0 : Real) < n := by exact_mod_cast hn
  have hsR : (0 : Real) < syracuse n := by exact_mod_cast syracuse_pos n
  have hid : (2 : Real) ^ valuation n * (syracuse n : Real) = 3 * n + 1 := by
    exact_mod_cast syracuse_factorization n
  have hlog := congrArg Real.log hid
  rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (ne_of_gt hsR), Real.log_pow] at hlog
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_pow (2 : Real) 2
    norm_num at h
    exact h
  have hp : stepLoss n = Real.log 4 + Real.log n - Real.log (3 * (n : Real) + 1) := by
    rw [stepLoss, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt hnR)]
  rw [hp, h4]
  linarith

theorem valuation_telescope (T : Nat) {n : Nat} (hn : 0 < n) :
    numerator T n = (2 * (T : Real) - (valuationSum T n : Real)) * Real.log 2 +
      Real.log n := by
  induction T with
  | zero => simp [numerator, lossSum, valuationSum]
  | succ T ih =>
    have hs := step_log (sOrbit_pos T hn)
    dsimp only [numerator] at ih ⊢
    rw [lossSum_succ, valuationSum_succ, sOrbit_succ]
    push_cast
    linarith

theorem valuationSum_ge (T : Nat) {n : Nat} (ho : n % 2 = 1) : T ≤ valuationSum T n := by
  calc
    T = ∑ _j ∈ Finset.range T, (1 : Nat) := by simp
    _ ≤ valuationSum T n := Finset.sum_le_sum (by
      intro j _
      exact valuation_pos (sOrbit_odd j ho))

theorem numerator_nonneg (T : Nat) {n : Nat} (hn : 0 < n) : 0 ≤ numerator T n := by
  exact add_nonneg (Real.log_natCast_nonneg _)
    (Finset.sum_nonneg (by intro j _; exact stepLoss_nonneg (sOrbit_pos j hn)))

theorem sOrbit_after_hit {t n : Nat} (hh : sOrbit t n = 1) (r : Nat) :
    sOrbit (t + r) n = 1 := by
  rw [Nat.add_comm t r, sOrbit_add, hh, sOrbit_one]

theorem sOrbit_ne_one_before {T n : Nat} (hh : sOrbit T n ≠ 1)
    {j : Nat} (hj : j ≤ T) : sOrbit j n ≠ 1 := by
  intro he
  have h := sOrbit_after_hit he (T - j)
  have hsum : j + (T - j) = T := by omega
  rw [hsum] at h
  exact hh h

theorem survivor_ge_three {T n : Nat} (hn : 0 < n) (ho : n % 2 = 1)
    (hh : sOrbit T n ≠ 1) {j : Nat} (hj : j ≤ T) : 3 ≤ sOrbit j n := by
  have hp := sOrbit_pos j hn
  have hod := sOrbit_odd j ho
  have hne := sOrbit_ne_one_before hh hj
  omega

theorem survivor_loss_bound {T n : Nat} (hn : 0 < n) (ho : n % 2 = 1)
    (hh : sOrbit T n ≠ 1) : (T : Real) * kappa ≤ lossSum T n := by
  calc
    (T : Real) * kappa = ∑ _j ∈ Finset.range T, kappa := by simp [nsmul_eq_mul]
    _ ≤ lossSum T n := Finset.sum_le_sum (by
      intro j hj
      exact stepLoss_ge_kappa (survivor_ge_three hn ho hh
        (Nat.le_of_lt (Finset.mem_range.mp hj))))

/-- A finite survivor pays a fixed positive loss at every preceding step. -/
theorem finite_survivor_bound (T : Nat) {n : Nat} (hn : 0 < n) (ho : n % 2 = 1) :
    kappa * (T : Real) * (if sOrbit T n ≠ 1 then (1 : Real) else 0) ≤
      Real.log n + (2 * (T : Real) - (valuationSum T n : Real)) * Real.log 2 := by
  have ht := valuation_telescope T hn
  by_cases hh : sOrbit T n ≠ 1
  · rw [if_pos hh, mul_one]
    have hsum := survivor_loss_bound hn ho hh
    have hlog := Real.log_natCast_nonneg (sOrbit T n)
    dsimp only [numerator] at ht
    nlinarith
  · rw [if_neg hh, mul_zero]
    have hnonneg := numerator_nonneg T hn
    linarith

theorem finite_survivor_budget {m T : Nat} (hm : 0 < m) (ho : m % 2 = 1) :
    stepGap * (T : Real) * (if sOrbit T m ≠ 1 then (1 : Real) else 0) ≤
      Real.log (m : Real) +
        (2 * (T : Real) - (valuationSum T m : Real)) * Real.log 2 :=
  finite_survivor_bound T hm ho

end AdaptiveEndpoint
