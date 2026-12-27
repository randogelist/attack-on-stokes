import HLChan.PrimeRoot.Spine.Sparse

/-! The integer criterion and the real bound on exactly the same widths.
Adapt the r4 power argument to the larger box and its lower cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

def firstWidth (k : ℕ) := 2 * k * (∏ p ∈ smallPrimes k, p)

theorem firstWidth_pos {k : ℕ} (hk : 2 ≤ k) : 0 < firstWidth k := by
  have hp : 0 < ∏ p ∈ smallPrimes k, p :=
    Finset.prod_pos fun _ h => (Finset.mem_filter.mp h).2.pos
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hp

def InGrid (k t U : ℕ) : Prop :=
  firstWidth k ≤ U ∧ U ≤ 8 * t ^ 2 ∧ IsDyadic U

def SparseRatio (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → 2 ≤ t →
    ∀ B : ℕ, firstWidth k ≤ B → B ≤ 8 * t ^ 2 → IsDyadic B →
      (sparseEnergy k t B (orderedRow k t B) : ℝ) / ((t ^ 2 * B ^ k : ℕ) : ℝ) ≤
        C * ((t : ℝ) ^ 2) ^ ε

private theorem row_ratio_pow_iff (n d t j : ℕ) (hd : 0 < d) :
    n ^ j ≤ t ^ 2 * d ^ j ↔ ((n : ℝ) / (d : ℝ)) ^ j ≤ (t : ℝ) ^ 2 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [div_pow, div_le_iff₀ (pow_pos hd' j)]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- In the forward implication one may take the constant to be one.
For the converse, use exponent 1/(2j) and increase the threshold past C^j. -/
theorem sparse_power_iff {k : ℕ} (hk : 2 ≤ k) :
    SparseAt k ↔ SparseRatio k := by
  let N := fun t U => sparseEnergy k t U (orderedRow k t U)
  let D := fun t U : ℕ => t ^ 2 * U ^ k
  have hD (t B : ℕ) (ht : 2 ≤ t) (hB : firstWidth k ≤ B) : 0 < D t B := by
    have hu := (firstWidth_pos hk).trans_le hB
    have ht' : 0 < t := by omega
    unfold D
    positivity
  constructor
  · intro h ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt ε⁻¹
    have hjr : 0 < (j : ℝ) := lt_trans (inv_pos.mpr hε) hj
    have hjn : 0 < j := by exact_mod_cast hjr
    have hsmall : (j : ℝ)⁻¹ ≤ ε := by
      calc
        (j : ℝ)⁻¹ ≤ (ε⁻¹)⁻¹ := (inv_le_inv₀ hjr (inv_pos.mpr hε)).mpr hj.le
        _ = ε := inv_inv ε
    obtain ⟨t₀, hpow⟩ := h j hjn
    refine ⟨1, zero_lt_one, t₀, ?_⟩
    intro t ht₀ ht B hB hBt hdy
    have hp := (row_ratio_pow_iff (N t B) (D t B) t j (hD t B ht hB)).mp
      (hpow t ht₀ ht B hB hBt hdy)
    have hq : 0 ≤ (N t B : ℝ) / (D t B : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have ht₁ : 1 ≤ (t : ℝ) := by
      exact_mod_cast (show 1 ≤ t from le_trans (by decide : 1 ≤ 2) ht)
    have ht₂ : 1 ≤ (t : ℝ) ^ 2 := one_le_pow₀ ht₁
    rw [one_mul]
    calc
      (N t B : ℝ) / (D t B : ℝ)
          = (((N t B : ℝ) / (D t B : ℝ)) ^ j) ^ ((j : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast hq hjn.ne').symm
      _ ≤ ((t : ℝ) ^ 2) ^ ((j : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hq j) hp (inv_nonneg.mpr hjr.le)
      _ ≤ ((t : ℝ) ^ 2) ^ ε := Real.rpow_le_rpow_of_exponent_le ht₂ hsmall
  · intro h j hj
    have hjn : 0 < j := hj
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hjn
    obtain ⟨C, _, t₀, hreal⟩ := h ((j : ℝ)⁻¹ / 2) (half_pos (inv_pos.mpr hjr))
    obtain ⟨u, hu⟩ := exists_nat_gt (C ^ j)
    refine ⟨max t₀ u, ?_⟩
    intro t ht₀ ht B hB hBt hdy
    have hu' : u ≤ t := (le_max_right t₀ u).trans ht₀
    have hC : C ^ j ≤ (t : ℝ) := hu.le.trans (by exact_mod_cast hu')
    have hq : 0 ≤ (N t B : ℝ) / (D t B : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hle := hreal t ((le_max_left t₀ u).trans ht₀) ht B hB hBt hdy
    apply (row_ratio_pow_iff (N t B) (D t B) t j (hD t B ht hB)).mpr
    calc
      ((N t B : ℝ) / (D t B : ℝ)) ^ j
          ≤ (C * ((t : ℝ) ^ 2) ^ ((j : ℝ)⁻¹ / 2)) ^ j :=
            pow_le_pow_left₀ hq hle j
      _ = C ^ j * (t : ℝ) := by
        rw [mul_pow, Real.rpow_div_two_eq_sqrt _ (sq_nonneg _),
            Real.sqrt_sq (Nat.cast_nonneg t),
            Real.rpow_inv_natCast_pow (Nat.cast_nonneg t) hjn.ne']
      _ ≤ (t : ℝ) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg t)


def sparseBudget (k t U : ℕ) (ε : ℝ) :=
  ((t : ℝ) ^ 2) ^ (1 + ε) * (U : ℝ) ^ k

def EdgeAt (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ t : ℕ in atTop, ∀ U : ℕ, InGrid k t U →
      (sparseEnergy k t U (orderedRow k t U) : ℝ) ≤ C * sparseBudget k t U ε

theorem sparse_budget_nonneg (k t U : ℕ) (ε : ℝ) : 0 ≤ sparseBudget k t U ε := by
  unfold sparseBudget
  positivity

theorem sparse_iff_edge {k : ℕ} (hk : 2 ≤ k) : SparseAt k ↔ EdgeAt k := by
  have he (t U : ℕ) (ht : 2 ≤ t) (hu : firstWidth k ≤ U) (C ε : ℝ) :
      (sparseEnergy k t U (orderedRow k t U) : ℝ) / ((t ^ 2 * U ^ k : ℕ) : ℝ) ≤
        C * ((t : ℝ) ^ 2) ^ ε ↔
      (sparseEnergy k t U (orderedRow k t U) : ℝ) ≤ C * sparseBudget k t U ε := by
    have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hu' : 0 < (U : ℝ) := by exact_mod_cast ((firstWidth_pos hk).trans_le hu)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      div_le_iff₀ (mul_pos (pow_pos ht' 2) (pow_pos hu' k)),
      sparseBudget, Real.rpow_add (pow_pos ht' 2) 1 ε, Real.rpow_one]
    ring_nf
  rw [sparse_power_iff hk]
  constructor
  · intro h ε hε
    obtain ⟨C, hC, n, hh⟩ := h ε hε
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (2 : ℕ)] with t hn ht
    rintro U ⟨hu, hb, hd⟩
    exact (he t U ht hu C ε).mp (hh t hn ht U hu hb hd)
  · intro h ε hε
    obtain ⟨C, hC, hh⟩ := h ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.1 hh
    refine ⟨C, hC, n, ?_⟩
    intro t hn' ht U hu hb hd
    exact (he t U ht hu C ε).mpr (hn t hn' U ⟨hu, hb, hd⟩)

end MasterPackage.HardyLittlewood.PrimeRoot
