import FactorExtrema
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic

/-!
# Prime-support endpoint structure

Prime support turns multiplication into union.  Its least and greatest
endpoints therefore turn multiplication into `min` and `max`, respectively.
This is the intrinsic semilattice structure behind `Nat.minFac` and the
greatest prime factor.

The greatest proper factor is deliberately absent from these union laws: it is
a divisor-complement coatom, not a prime-support endpoint.

Prepared source is universal and example-free.  It is not a native work pass
or final certification claim.
-/

set_option autoImplicit false
noncomputable section

namespace FactorExtrema
namespace PrimeSupport

/-- Least endpoint of a finite support, with fallback `1` for the empty set. -/
def supportMin (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.min' h else 1

/-- Greatest endpoint of a finite support, with fallback `1` for the empty set. -/
def supportMax (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h else 1

/-- A number has one-point prime support. -/
def HasSinglePrimeSupport (n : ℕ) : Prop :=
  ∃ p, p.Prime ∧ n.primeFactors = {p}

/-- Least support endpoint converts union into minimum. -/
theorem supportMin_union {S T : Finset ℕ}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    supportMin (S ∪ T) = min (supportMin S) (supportMin T) := by
  classical
  have hU : (S ∪ T).Nonempty := hS.mono Finset.subset_union_left
  simpa only [supportMin, dif_pos hU, dif_pos hS, dif_pos hT, inf_eq_min] using
    (Finset.min'_union hS hT)

/-- Greatest support endpoint converts union into maximum. -/
theorem supportMax_union {S T : Finset ℕ}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    supportMax (S ∪ T) = max (supportMax S) (supportMax T) := by
  classical
  have hU : (S ∪ T).Nonempty := hS.mono Finset.subset_union_left
  simpa only [supportMax, dif_pos hU, dif_pos hS, dif_pos hT, sup_eq_max] using
    (Finset.max'_union hS hT)

/-- The least prime-support endpoint is `Nat.minFac`. -/
theorem supportMin_primeFactors_eq_minFac {n : ℕ} (hn : 1 < n) :
    supportMin n.primeFactors = n.minFac := by
  classical
  have hS : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  rw [supportMin, dif_pos hS]
  apply le_antisymm
  · exact n.primeFactors.min'_le _ (minFac_mem_primeFactors hn)
  · have hm : n.primeFactors.min' hS ∈ n.primeFactors :=
      n.primeFactors.min'_mem hS
    exact Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactors hm).two_le
      (Nat.dvd_of_mem_primeFactors hm)

/-- The greatest prime-support endpoint is `maxPrimeFactor`. -/
theorem supportMax_primeFactors_eq_maxPrimeFactor {n : ℕ} (hn : 1 < n) :
    supportMax n.primeFactors = maxPrimeFactor n := by
  classical
  have hS : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  simp [supportMax, maxPrimeFactor, hS]

/-- Least prime factor is a tropical minimum under multiplication. -/
theorem MINFAC_MUL_EQ_MIN {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    (a * b).minFac = min a.minFac b.minFac := by
  classical
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab : 1 < a * b := by
    exact lt_of_lt_of_le ha (Nat.le_mul_of_pos_right a (by omega))
  have hA : a.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr ha
  have hB : b.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hb
  calc
    (a * b).minFac = supportMin (a * b).primeFactors :=
      (supportMin_primeFactors_eq_minFac hab).symm
    _ = supportMin (a.primeFactors ∪ b.primeFactors) := by
      rw [Nat.primeFactors_mul ha0 hb0]
    _ = min (supportMin a.primeFactors) (supportMin b.primeFactors) :=
      supportMin_union hA hB
    _ = min a.minFac b.minFac := by
      rw [supportMin_primeFactors_eq_minFac ha,
        supportMin_primeFactors_eq_minFac hb]

/-- Greatest prime factor is a tropical maximum under multiplication. -/
theorem MAX_PRIME_FACTOR_MUL_EQ_MAX {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    maxPrimeFactor (a * b) = max (maxPrimeFactor a) (maxPrimeFactor b) := by
  classical
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab : 1 < a * b := by
    exact lt_of_lt_of_le ha (Nat.le_mul_of_pos_right a (by omega))
  have hA : a.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr ha
  have hB : b.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hb
  calc
    maxPrimeFactor (a * b) = supportMax (a * b).primeFactors :=
      (supportMax_primeFactors_eq_maxPrimeFactor hab).symm
    _ = supportMax (a.primeFactors ∪ b.primeFactors) := by
      rw [Nat.primeFactors_mul ha0 hb0]
    _ = max (supportMax a.primeFactors) (supportMax b.primeFactors) :=
      supportMax_union hA hB
    _ = max (maxPrimeFactor a) (maxPrimeFactor b) := by
      rw [supportMax_primeFactors_eq_maxPrimeFactor ha,
        supportMax_primeFactors_eq_maxPrimeFactor hb]

/-- The endpoint functions are unchanged by positive powers. -/
theorem endpoints_pow {n k : ℕ} (hn : 1 < n) (hk : k ≠ 0) :
    (n ^ k).minFac = n.minFac ∧
      maxPrimeFactor (n ^ k) = maxPrimeFactor n := by
  classical
  have hpow : 1 < n ^ k := by
    exact one_lt_pow₀ hn hk
  have hpf : (n ^ k).primeFactors = n.primeFactors :=
    Nat.primeFactors_pow n hk
  constructor
  · rw [← supportMin_primeFactors_eq_minFac hpow,
      hpf, supportMin_primeFactors_eq_minFac hn]
  · rw [← supportMax_primeFactors_eq_maxPrimeFactor hpow,
      hpf, supportMax_primeFactors_eq_maxPrimeFactor hn]

/-- Equality of the prime-support endpoints is exactly one-point support. -/
theorem minFac_eq_maxPrimeFactor_iff_single_support {n : ℕ} (hn : 1 < n) :
    n.minFac = maxPrimeFactor n ↔ HasSinglePrimeSupport n := by
  constructor
  · intro h
    refine ⟨n.minFac, Nat.minFac_prime (by omega), ?_⟩
    ext q
    constructor
    · intro hq
      have hlo : n.minFac ≤ q :=
        Nat.minFac_le_of_dvd
          (Nat.prime_of_mem_primeFactors hq).two_le
          (Nat.dvd_of_mem_primeFactors hq)
      have hhi : q ≤ n.minFac := by
        rw [h]
        exact primeFactor_le_maxPrimeFactor hn hq
      exact Finset.mem_singleton.mpr (le_antisymm hhi hlo)
    · intro hq
      have hqeq : q = n.minFac := Finset.mem_singleton.mp hq
      simpa [hqeq] using minFac_mem_primeFactors hn
  · rintro ⟨p, hp, hs⟩
    have hmin : n.minFac = p := by
      have hm := minFac_mem_primeFactors hn
      rw [hs] at hm
      exact Finset.mem_singleton.mp hm
    have hmax : maxPrimeFactor n = p := by
      have hm := maxPrimeFactor_mem hn
      rw [hs] at hm
      exact Finset.mem_singleton.mp hm
    exact hmin.trans hmax.symm

/-- One-point prime support is the standard prime-power condition. -/
theorem single_support_iff_isPrimePow {n : ℕ} :
    HasSinglePrimeSupport n ↔ IsPrimePow n := by
  rw [isPrimePow_iff_card_primeFactors_eq_one]
  constructor
  · rintro ⟨p, hp, hs⟩
    simp [hs]
  · intro hcard
    obtain ⟨p, hs⟩ := Finset.card_eq_one.mp hcard
    have hpMem : p ∈ n.primeFactors := by simp [hs]
    exact ⟨p, Nat.prime_of_mem_primeFactors hpMem, hs⟩

/-- Structural prime-power criterion from the two prime-support extrema. -/
theorem MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER {n : ℕ} (hn : 1 < n) :
    n.minFac = maxPrimeFactor n ↔ IsPrimePow n := by
  rw [minFac_eq_maxPrimeFactor_iff_single_support hn,
    single_support_iff_isPrimePow]

/-- Logarithmic width of prime support. -/
def primeSupportWidth (n : ℕ) : ℝ :=
  Real.log (maxPrimeFactor n : ℝ) - Real.log (n.minFac : ℝ)

/-- Prime-support width is nonnegative. -/
theorem primeSupportWidth_nonneg {n : ℕ} (hn : 1 < n) :
    0 ≤ primeSupportWidth n := by
  unfold primeSupportWidth
  apply sub_nonneg.mpr
  have hpos : (0 : ℝ) < (n.minFac : ℝ) := by
    exact_mod_cast Nat.minFac_pos n
  have hle : (n.minFac : ℝ) ≤ (maxPrimeFactor n : ℝ) := by
    exact_mod_cast minFac_le_maxPrimeFactor hn
  exact Real.log_le_log hpos hle

/-- Width zero is equivalent to prime-power support. -/
theorem primeSupportWidth_eq_zero_iff_primePower {n : ℕ} (hn : 1 < n) :
    primeSupportWidth n = 0 ↔ IsPrimePow n := by
  have hminpos : (0 : ℝ) < (n.minFac : ℝ) := by
    exact_mod_cast Nat.minFac_pos n
  have hmaxpos : (0 : ℝ) < (maxPrimeFactor n : ℝ) := by
    exact_mod_cast (maxPrimeFactor_prime hn).pos
  constructor
  · intro hwidth
    have hlog :
        Real.log (maxPrimeFactor n : ℝ) = Real.log (n.minFac : ℝ) := by
      unfold primeSupportWidth at hwidth
      linarith
    have hcast : (maxPrimeFactor n : ℝ) = (n.minFac : ℝ) :=
      Real.log_injOn_pos hmaxpos hminpos hlog
    have hnat : maxPrimeFactor n = n.minFac := by
      exact_mod_cast hcast
    exact (MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER hn).mp hnat.symm
  · intro hpow
    have hEq : n.minFac = maxPrimeFactor n :=
      (MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER hn).mpr hpow
    unfold primeSupportWidth
    rw [← hEq, sub_self]

/-- Bundled tropical endpoint laws. -/
def TropicalPrimeSupportLaws : Prop :=
  (∀ a b, 1 < a → 1 < b →
    (a * b).minFac = min a.minFac b.minFac) ∧
  (∀ a b, 1 < a → 1 < b →
    maxPrimeFactor (a * b) = max (maxPrimeFactor a) (maxPrimeFactor b))

/-- Universal tropical endpoint package. -/
theorem TROPICAL_PRIME_SUPPORT_LAWS : TropicalPrimeSupportLaws := by
  constructor
  · intro a b ha hb
    exact MINFAC_MUL_EQ_MIN ha hb
  · intro a b ha hb
    exact MAX_PRIME_FACTOR_MUL_EQ_MAX ha hb

end PrimeSupport
end FactorExtrema
