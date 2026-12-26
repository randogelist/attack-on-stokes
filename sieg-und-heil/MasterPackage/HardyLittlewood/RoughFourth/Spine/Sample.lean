import MasterPackage.HardyLittlewood.RoughFourth.Spine.Weights
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Energy

/-!
# The common restriction on both masses in §39

All cutoffs here are integer inequalities. The estimates for the mass
removed by these restrictions are separate analytic statements.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace MasterPackage.HardyLittlewood.RoughFourth

def largest (m : ℕ) : ℕ := m.primeFactors.sup id

/-- Conditions (112) and (i)–(iii) imposed at a single entry. -/
structure Keep (j X m : ℕ) : Prop where
  squarefree : Squarefree m
  rough : Rough j X m
  gt_one : 1 < m
  not_prime : ¬ Nat.Prime m
  cofactor : X < (m / largest m) ^ 4
  two : m.primeFactors.card = 2 → 3 * X < (largest m) ^ 2
  four : 4 ≤ m.primeFactors.card → (belowQuarter X m.primeFactors).Nonempty
  three : m.primeFactors.card = 3 → belowQuarter X m.primeFactors = ∅ →
    (largest m) ^ 2 ≤ 3 * X

def Araw (h j X n : ℕ) : ℝ := W j X n * W j X (n + h)

def total (h j X n : ℕ) : ℝ := K j X n * K j X (n + h)

def Braw (h j X n : ℕ) : ℝ := total h j X n - Araw h j X n

def A0 (h j X n : ℕ) : ℝ :=
  if Keep j X n ∧ Keep j X (n + h) then Araw h j X n else 0

def B0 (h j X n : ℕ) : ℝ :=
  if Keep j X n ∧ Keep j X (n + h) then Braw h j X n else 0

theorem Braw_eq (h j X n : ℕ) :
    Braw h j X n =
      E j X n * W j X (n + h) + W j X n * E j X (n + h) +
        E j X n * E j X (n + h) := by
  unfold Braw total Araw
  rw [K_eq j X n, K_eq j X (n + h)]
  exact energy_pair_expansion _ _ _ _

theorem A0_add_B0 (h j X n : ℕ) :
    A0 h j X n + B0 h j X n =
      if Keep j X n ∧ Keep j X (n + h) then total h j X n else 0 := by
  by_cases hk : Keep j X n ∧ Keep j X (n + h)
  · simp only [A0, B0, if_pos hk, Braw]
    ring
  · simp [A0, B0, hk]

theorem A0_ne_zero {h j X n : ℕ} :
    A0 h j X n ≠ 0 ↔
      (Keep j X n ∧ Keep j X (n + h)) ∧ Araw h j X n ≠ 0 := by
  by_cases hk : Keep j X n ∧ Keep j X (n + h) <;> simp [A0, hk]

theorem B0_ne_zero {h j X n : ℕ} :
    B0 h j X n ≠ 0 ↔
      (Keep j X n ∧ Keep j X (n + h)) ∧ Braw h j X n ≠ 0 := by
  by_cases hk : Keep j X n ∧ Keep j X (n + h) <;> simp [B0, hk]

theorem A0_support {h j X n : ℕ} (ha : A0 h j X n ≠ 0) :
    Keep j X n ∧ Keep j X (n + h) :=
  (A0_ne_zero.mp ha).1

theorem B0_support {h j X n : ℕ} (hb : B0 h j X n ≠ 0) :
    Keep j X n ∧ Keep j X (n + h) :=
  (B0_ne_zero.mp hb).1

theorem raw_nonneg {h j X n : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X) (hh : h ≤ X)
    (hn : n ∈ Finset.Ioc X (2 * X)) :
    0 ≤ Araw h j X n ∧ 0 ≤ Braw h j X n := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
  obtain ⟨hw, he, _⟩ := weights_nonneg hj hX hl (by omega)
  obtain ⟨hw', he', _⟩ := weights_nonneg (m := n + h) hj hX (by omega) (by omega)
  constructor
  · exact mul_nonneg hw hw'
  · rw [Braw_eq]
    exact add_nonneg (add_nonneg (mul_nonneg he hw') (mul_nonneg hw he'))
      (mul_nonneg he he')

theorem sample_nonneg {h j X n : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X) (hh : h ≤ X)
    (hn : n ∈ Finset.Ioc X (2 * X)) :
    0 ≤ A0 h j X n ∧ 0 ≤ B0 h j X n := by
  by_cases hk : Keep j X n ∧ Keep j X (n + h)
  · simp only [A0, B0, if_pos hk]
    exact raw_nonneg hj hX hh hn
  · simp [A0, B0, hk]

theorem masses_nonneg {h j X : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X) (hh : h ≤ X) :
    0 ≤ mean2 X (A0 h j X) ∧ 0 ≤ mean2 X (B0 h j X) := by
  constructor
  · exact mean2_nonneg X _ fun _ hn => (sample_nonneg hj hX hh hn).1
  · exact mean2_nonneg X _ fun _ hn => (sample_nonneg hj hX hh hn).2

end MasterPackage.HardyLittlewood.RoughFourth
