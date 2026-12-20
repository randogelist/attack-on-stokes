import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.Level
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03FullSplit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# O02. The count before any logarithmic weighting

The fixed-field identity class of effective Chebotarev is a statement
about unramified rational primes. The project tests e=f=1 at every
prime above p. See WX03.Descent.split_galois. Grenié and Molteni use
the inclusive cutoff of the project. The alternative strict cutoff in
Bellaïche needs a one-prime correction.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02

open Filter MeasureTheory SplitPNT NumberField Ideal IsDedekindDomain WX03.Cyclotomic
open scoped Classical

def liFromTwo (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

variable (K : Type) [Field K] [NumberField K]

def hit (n : ℕ) : ℝ := if n.Prime ∧ splits K n then 1 else 0

def countLT (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, hit K n

def degreeR : ℝ := (Module.finrank ℚ K : ℝ)

/-- The fixed-field specialization of the Lagarias–Odlyzko / Serre estimate
as in Bellaïche, arXiv:1305.5498, §1 (1), D = {1}. No group-uniform saving.
The cutoff is strict since n < x iff n < ⌈x⌉₊ for natural n and x ≥ 2. -/
def StrictCount : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    |countLT K ⌈x⌉₊ - liFromTwo x / degreeR K| ≤
      C * x ^ ((1 : ℝ) / 2) * Real.log x

/-- Fixed-field asymptotic consequence of Grenié–Molteni, arXiv:1709.07609,
Corollary 1.2. Take base ℚ and the identity class. This version counts
unramified p ≤ x, has degree scaling outside the count, and uses Li from 2. -/
def IdentityCount : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    |degreeR K * countLT K (⌊x⌋₊ + 1) - liFromTwo x| ≤
      C * x ^ ((1 : ℝ) / 2) * Real.log x

/-- The arithmetic entrance uses the indices of the rational prime ideal,
independently of the project's split-prime weight. -/
def identityPrime (n : ℕ) : Prop :=
  ∃ hp : n.Prime, (below ⟨n, hp⟩).inertiaDegIn (𝓞 K) = 1 ∧
    (below ⟨n, hp⟩).ramificationIdxIn (𝓞 K) = 1

def identityPi (x : ℝ) : ℝ :=
  (((Finset.range (⌊x⌋₊ + 1)).filter (identityPrime K)).card : ℝ)

def ArithmeticCount : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    |(Module.finrank ℚ K : ℝ) * identityPi K x - liFromTwo x| ≤
      C * x ^ ((1 : ℝ) / 2) * Real.log x

/-- The arithmetic input alone. Fixed fields may have different constants. -/
def CX_CHEBOTAREV_IDENTITY : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L], ArithmeticCount L

theorem identityPrime_iff [IsGalois ℚ K] (n : ℕ) :
    identityPrime K n ↔ n.Prime ∧ splits K n := by
  constructor
  · rintro ⟨hp, hf, he⟩
    exact ⟨hp, hp, (WX03.Descent.split_galois K ⟨n, hp⟩).mpr ⟨hf, he⟩⟩
  · rintro ⟨_, hp, hs⟩
    exact ⟨hp, (WX03.Descent.split_galois K ⟨n, hp⟩).mp hs⟩

theorem identityPi_eq [IsGalois ℚ K] (x : ℝ) :
    identityPi K x = countLT K (⌊x⌋₊ + 1) := by
  unfold identityPi countLT
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl ?_
  intro n _
  by_cases hn : n.Prime ∧ splits K n
  · rw [if_pos ((identityPrime_iff K n).mpr hn), hit, if_pos hn]
  · rw [if_neg (mt (identityPrime_iff K n).mp hn), hit, if_neg hn]

theorem arithmetic_iff_count [IsGalois ℚ K] :
    ArithmeticCount K ↔ IdentityCount K := by
  unfold ArithmeticCount IdentityCount degreeR
  simp only [identityPi_eq K]

def discrepancy (n : ℕ) : ℝ :=
  degreeR K * countLT K (n + 1) - liFromTwo (n : ℝ)

def weighted (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), fieldWeight K p

theorem degreeR_pos : 0 < degreeR K := by
  unfold degreeR
  exact Nat.cast_pos.mpr (Module.finrank_pos : 0 < Module.finrank ℚ K)

theorem countLT_succ (n : ℕ) :
    countLT K (n + 1) = countLT K n + hit K n := by
  unfold countLT
  rw [Finset.sum_range_succ]

theorem hit_bounds (n : ℕ) : 0 ≤ hit K n ∧ hit K n ≤ 1 := by
  unfold hit
  split <;> norm_num

theorem weight_eq (n : ℕ) :
    fieldWeight K n = degreeR K * hit K n * Real.log (n : ℝ) := by
  unfold fieldWeight weight degreeR hit
  by_cases h : n.Prime ∧ splits K n <;> simp [h]

theorem weighted_nonneg (n : ℕ) : 0 ≤ weighted K n := by
  unfold weighted
  refine Finset.sum_nonneg ?_
  intro p _
  unfold fieldWeight weight
  split
  · rename_i h
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast h.1.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp)
  · exact le_rfl

/-- Each positive power gap can pay for one logarithm. -/
theorem absorb_log {x b a : ℝ} (hx : 0 < x) (h : b < a) :
    x ^ b * Real.log x ≤ (1 / (a - b)) * x ^ a := by
  have ht := sub_pos.mpr h
  have hl : Real.log x ≤ x ^ (a - b) / (a - b) := Real.log_le_rpow_div hx.le ht
  calc
    _ ≤ x ^ b * (x ^ (a - b) / (a - b)) :=
      mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hx.le b)
    _ = _ := by
      rw [← mul_div_assoc, ← Real.rpow_add hx, show b + (a - b) = a by ring]
      ring

/-- Common integer consequence of either real prime count. -/
def PowerCount : Prop :=
  ∀ b : ℝ, 1/2 < b → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
    |discrepancy K n| ≤ B * (n : ℝ) ^ b

/-- The primary path. At integer cutoffs the count is already inclusive. -/
theorem power_of_count (h : IdentityCount K) : PowerCount K := by
  intro b hb
  obtain ⟨C, hC, hc⟩ := h
  have ht := sub_pos.mpr hb
  refine ⟨C * (1 / (b - 1/2)), by positivity, ?_⟩
  have hc' := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hc
  filter_upwards [hc', eventually_gt_atTop (0 : ℕ)] with n hn hn0
  change |degreeR K * countLT K (⌊(n : ℝ)⌋₊ + 1) - liFromTwo (n : ℝ)| ≤
      C * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ) at hn
  rw [Nat.floor_natCast, mul_assoc C] at hn
  rw [discrepancy, mul_assoc C]
  exact hn.trans (mul_le_mul_of_nonneg_left (absorb_log (Nat.cast_pos.mpr hn0) hb) hC)

/-- Change from the strict real cutoff to the inclusive integer prefix.
The additional rational prime can cost at most the field degree. -/
theorem power_of_strict (h : StrictCount K) : PowerCount K := by
  intro b hb
  obtain ⟨C, hC, hc⟩ := h
  have hd := degreeR_pos K
  have ht : 0 < b - 1/2 := by linarith
  refine ⟨degreeR K * C * (1 / (b - 1/2)) + degreeR K, by positivity, ?_⟩
  have hc' := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually hc
  filter_upwards [hc', eventually_ge_atTop (2 : ℕ)] with n hn hn2
  change |countLT K ⌈(n : ℝ)⌉₊ - liFromTwo (n : ℝ) / degreeR K| ≤
      C * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ) at hn
  rw [Nat.ceil_natCast] at hn
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have nx := lt_of_lt_of_le zero_lt_one hx
  have hp := Real.one_le_rpow hx (show 0 ≤ b by linarith)
  have hi := hit_bounds K n
  have he : discrepancy K n =
      degreeR K * (countLT K n - liFromTwo (n : ℝ) / degreeR K) +
        degreeR K * hit K n := by
    rw [discrepancy, countLT_succ, mul_add, mul_sub, mul_div_cancel₀ _ hd.ne']
    ring
  calc
    _ ≤ degreeR K * |countLT K n - liFromTwo (n : ℝ) / degreeR K| +
        degreeR K * hit K n := by
      rw [he]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_of_pos hd, abs_of_nonneg (mul_nonneg hd.le hi.1)])
    _ ≤ degreeR K * (C * (n : ℝ) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ)) +
        degreeR K * (n : ℝ) ^ b :=
      add_le_add (mul_le_mul_of_nonneg_left hn hd.le)
        (mul_le_mul_of_nonneg_left (hi.2.trans hp) hd.le)
    _ = degreeR K * C * ((n : ℝ) ^ ((1 : ℝ) / 2) * Real.log (n : ℝ)) +
        degreeR K * (n : ℝ) ^ b := by ring
    _ ≤ degreeR K * C * ((1 / (b - 1/2)) * (n : ℝ) ^ b) +
        degreeR K * (n : ℝ) ^ b := by
      exact add_le_add (mul_le_mul_of_nonneg_left (absorb_log nx hb)
        (mul_nonneg hd.le hC)) le_rfl
    _ = _ := by ring

/-- Extend the asymptotic estimate over all earlier integer prefixes.
No cutoff uniform in the field is required. -/
theorem discrepancy_bound (h : PowerCount K) {b : ℝ} (hb : 1/2 < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 2 ≤ n →
      |discrepancy K n| ≤ B * (n : ℝ) ^ b := by
  obtain ⟨C, hC, hc⟩ := h b hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  let S := ∑ n ∈ Finset.range N, |discrepancy K n|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C + S, add_nonneg hC hS, ?_⟩
  intro n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := Real.one_le_rpow h1 (show 0 ≤ b by linarith)
  by_cases hlarge : N ≤ n
  · exact (hN n hlarge).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hS) (zero_le_one.trans hp))
  have hsmall : |discrepancy K n| ≤ S :=
    Finset.single_le_sum (f := fun k => |discrepancy K k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge hlarge))
  exact hsmall.trans ((le_add_of_nonneg_left hC).trans
    (le_mul_of_one_le_right (add_nonneg hC hS) hp))

end Secondgen.Admission.OddURH.O02

end
