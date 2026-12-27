import HLChan.PrimeRoot.Spine.KinGap
import HLChan.PrimeRoot.Spine.Factorial
import HLChan.PrimeRoot.Spine.Doubling
import HLChan.PrimeRoot.Spine.Calibration

/-!
The sparse integer criterion. D contains positive shifts in this file.
All divisions in the score and the one-sided differences are in ℕ.
The equivalence of the full criterion with WX01 is a paper result.
-/

open MasterPackage.HardyLittlewood.Composite194

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def smallPrimes (a : ℕ) : Finset ℕ := (Finset.Icc 2 a).filter Nat.Prime

def occupied (D : Finset ℕ) (p : ℕ) : ℕ := (D.image (fun d => d % p)).card

def localTicks (k t : ℕ) (D : Finset ℕ) : ℕ :=
  (t * ∏ p ∈ smallPrimes t, ((p - occupied D p) * p ^ (k - 1))) /
    (∏ p ∈ smallPrimes t, (p - 1) ^ k)

def referenceCount (k t : ℕ) (D : Finset ℕ) : ℕ :=
  (localTicks k t D * ∑ r ∈ Finset.Icc 1 t,
    ∏ d ∈ D, inverseTick t (r * t + d)) / t ^ k

def largeOrigin (t q : ℕ) : Prop :=
  q.Prime ∧ 3 ≤ q ∧ ∀ p ∈ Finset.Icc 3 (2 * t), p.Prime →
    ∀ a ∈ Finset.range q, step^[a] p ≠ q

def goodStart (t : ℕ) (D : Finset ℕ) (n : ℕ) : Prop :=
  2 * t < n ∧ (∀ d ∈ D, largeOrigin t (n + d)) ∧
    ∀ d ∈ D, ∀ e ∈ D, d < e → ¬ Along (n + d) (n + e)

theorem no_shared_seed {t n : ℕ} {D : Finset ℕ} (h : goodStart t D n)
    {d e : ℕ} (hd : d ∈ D) (he : e ∈ D) (hlt : d < e)
    {p a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : step^[a] p = n + d) (hb : step^[b] p = n + e) : False := by
  apply h.2.2 d hd e he hlt
  rw [← ha, ← hb]
  exact along_of_shared_seed hp hp3 (by rw [ha, hb]; omega)

def trimmedCount (t : ℕ) (D : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 (t ^ 2)).filter (goodStart t D)).card

def score (k t : ℕ) (D : Finset ℕ) : ℕ :=
  (t ^ 2 * trimmedCount t D) / max 1 (referenceCount k t D)

def roster (k t U : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 U).powersetCard k).filter (fun D =>
    (∀ p ∈ smallPrimes k, occupied D p < p) ∧
    ∃ a ∈ D, (∀ d ∈ D, a ≤ d) ∧ (min t U) ∣ a - 1)

def rowCode (D : Finset ℕ) : ℕ := ∑ d ∈ D, 2 ^ d

def rowRank (k t U : ℕ) (D : Finset ℕ) : ℕ :=
  ((roster k t U).filter (fun E => rowCode E < rowCode D)).card

/-- In range there is one row of each rank. Outside the list this returns ∅. -/
def orderedRow (k t U i : ℕ) : Finset ℕ :=
  ((roster k t U).filter (fun D => rowRank k t U D = i)).biUnion id

def padSize (k t U : ℕ) : ℕ := upperWidth (roster k t U).card

def label (k t U : ℕ) (R : ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  score k t (R ((x % padSize k t U) % (roster k t U).card))

def sparseEnergy (k t U : ℕ) (R : ℕ → Finset ℕ) : ℕ :=
  min t U * ∑ x ∈ Finset.range (2 * padSize k t U),
    (label k t U R x - label k t U R (x / 2)) ^ 2

def SparseAt (k : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 2 ≤ t →
    ∀ U : ℕ, 2 * k * (∏ p ∈ smallPrimes k, p) ≤ U → U ≤ 8 * t ^ 2 →
    IsDyadic U →
      sparseEnergy k t U (orderedRow k t U) ^ j ≤ t ^ 2 * (t ^ 2 * U ^ k) ^ j

def SPARSE_ROOT : Prop := ∀ k : ℕ, 2 ≤ k → SparseAt k

def labelReal (k t U : ℕ) (R : ℕ → Finset ℕ) (x : ℕ) : ℝ := label k t U R x

theorem label_periodic (k t U : ℕ) (R : ℕ → Finset ℕ) :
    BlockPeriodic (padSize k t U) (labelReal k t U R) := by
  intro a b
  let M := padSize k t U
  have he : (a * M + b) % M = b % M := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]
  unfold labelReal label
  rw [he]

private theorem cast_rise (a b : ℕ) :
    ((a - b : ℕ) : ℝ) = max ((a : ℝ) - (b : ℝ)) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem sparse_cast (k t U : ℕ) (R : ℕ → Finset ℕ) :
    (sparseEnergy k t U R : ℝ) =
    ((min t U : ℕ) : ℝ) * edgeSum (padSize k t U) (labelReal k t U R) := by
  unfold sparseEnergy edgeSum edgeSquare labelReal
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, cast_rise]

theorem sparse_controls_pairs (k t U : ℕ) (R : ℕ → Finset ℕ) {L : ℕ}
    (hL : padSize k t U = 2 ^ L) :
    ((min t U : ℕ) : ℝ) * upperPairs (padSize k t U) (labelReal k t U R) ≤
      (L : ℝ) ^ 2 * ((padSize k t U : ℝ) / 2) * (sparseEnergy k t U R : ℝ) := by
  rw [sparse_cast]
  refine (mul_le_mul_of_nonneg_left (doubling_comparison (label_periodic k t U R) hL)
    (Nat.cast_nonneg (min t U))).trans_eq ?_
  ring

theorem sparse_le_deviations (k t U : ℕ) (R : ℕ → Finset ℕ) (c : ℝ) :
    (sparseEnergy k t U R : ℝ) ≤
      8 * ((min t U : ℕ) : ℝ) * ∑ x ∈ Finset.range (padSize k t U),
        (labelReal k t U R x - c) ^ 2 := by
  rw [sparse_cast]
  refine (mul_le_mul_of_nonneg_left (edgeSum_le (label_periodic k t U R) c)
    (Nat.cast_nonneg (min t U))).trans_eq ?_
  ring

/-- The unnormalized variance of the padded scores, multiplied by h. -/
theorem sparse_variance (k t U : ℕ) (R : ℕ → Finset ℕ) {L : ℕ}
    (hL : padSize k t U = 2 ^ L) (c : ℝ)
    (hc : (∑ i ∈ Finset.range (padSize k t U), (labelReal k t U R i - c)) = 0) :
    ((min t U : ℕ) : ℝ) * (∑ i ∈ Finset.range (padSize k t U),
       (labelReal k t U R i - c) ^ 2) ≤
      ((L : ℝ) ^ 2 / 2) * (sparseEnergy k t U R : ℝ) := by
  have hp : 0 < (padSize k t U : ℝ) := by
    rw [hL]
    positivity
  have h := sparse_controls_pairs k t U R hL
  rw [upperPairs_eq _ c hc] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [h]

end MasterPackage.HardyLittlewood.PrimeRoot
