import PNorm.SCBAnalysis.Spine.Density

/-!
The common lattice and the arithmetic side of (231), (236), (237).
A row code includes its length. A certificate is a value at the width of
its row, so leading zeroes can be reconstructed by the verifier.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace PNorm.SCBAnalysis

abbrev Mode := Fin 3 → ℤ

def q (d : ℕ) : ℝ := (2 : ℝ) ^ ((d : ℝ) ^ 2 / 4)

theorem one_le_q (d : ℕ) : 1 ≤ q d := by
  unfold q
  exact Real.one_le_rpow (by norm_num) (by positivity)

theorem q_pos (d : ℕ) : 0 < q d :=
  lt_of_lt_of_le zero_lt_one (one_le_q d)

/-- A finite family of charts, a common row verifier, and the complete
clocked answer relation. No selector-success bit is supplied separately. -/
structure Spectrum where
  verify : ℕ → ℕ → Prop
  answers : ℕ → ℕ → ℕ → Prop
  zero_inactive : ∀ x z, ¬ answers 0 x z
  row : Mode → ℕ
  cert : Mode → ℕ
  cones : Finset ℕ
  charts : ℕ → Finset ℕ
  image : ℕ → Mode → Mode
  modes : ℕ → ℕ → Finset Mode
  weight : ℕ → ℕ → Mode → ℝ
  shells : ℕ → Finset ℕ
  shell_spec : ∀ d P : ℕ, P ∈ shells d ↔
    (∃ n : ℕ, P = 2 ^ n) ∧ q (d - 1) < Real.log P ∧ Real.log P < q d
  sampleConstant : ℝ
  sample_pos : 0 < sampleConstant

namespace Spectrum
variable (S : Spectrum)

def missed (d : ℕ) (k : Mode) : Prop :=
  Miss S.verify S.answers d (S.row k) (S.cert k)

/-- Index zero is a formal empty slot. The live list is 1 through 2^d. -/
theorem missed_iff (d : ℕ) (k : Mode) :
    S.missed d k ↔ S.verify (S.row k) (S.cert k) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 ^ d → ∀ z, S.answers j (S.row k) z → ¬ S.verify (S.row k) z := by
  constructor
  · exact fun h => ⟨h.1, fun j _ hj => h.2 j hj⟩
  · rintro ⟨h, hx⟩
    refine ⟨h, ?_⟩
    intro j hj z hz
    cases j with
    | zero => exact (S.zero_inactive _ _ hz).elim
    | succ j => exact hx (j + 1) (Nat.succ_pos j) hj z hz

/-- Membership in the two-image mask of (200), with arbitrary finite
chart lists allowed. The very same image must verify and be missed. -/
def selected (a P d : ℕ) (k : Mode) : Prop :=
  k ∈ S.modes a P ∧ ∃ M ∈ S.charts a, S.missed d (S.image M k)

def sampleCount (P : ℕ) (Y : ℝ) : ℕ :=
  ⌈S.sampleConstant * ((P : ℝ) / Y) ^ 2 * (Real.log P) ^ 7⌉₊

abbrev Node (P : ℕ) := (Fin 3 → Fin (P ^ 4)) × Fin (P ^ 4)

def wave (P : ℕ) (x : Node P) (k : Mode) : ℝ :=
  Real.cos (2 * Real.pi *
    (((∑ i : Fin 3, (k i : ℝ) * ((x.1 i).val : ℝ)) + (x.2.val : ℝ)) /
      (P : ℝ) ^ 4))

def probe (P : ℕ) (Y : ℝ) (nodes : Fin (S.sampleCount P Y) → Node P)
    (k : Mode) : ℝ :=
  (∑ i, wave P (nodes i) k) / (S.sampleCount P Y : ℝ)

def mean (a P : ℕ) (f : Mode → ℝ) : ℝ :=
  (∑ k ∈ S.modes a P, S.weight a P k * f k) / (P : ℝ) ^ 3

def feasible231 (P d : ℕ) (Y : ℝ) : Prop :=
  ∃ a ∈ S.cones, ∃ nodes : Fin (S.sampleCount P Y) → Node P,
    let f := S.probe P Y nodes
    Y / (2 * (P : ℝ)) ≤ S.mean a P f ∧
    ∀ k, S.selected a P d k → |f k| ≤ S.mean a P f / (2 * (Real.log P) ^ 3)

/-- Supremum with the empty case assigned zero. -/
def levels (P d : ℕ) : Set ℝ :=
  {Y | Y = 0 ∨ ((∃ j : ℕ, Y = (2 : ℝ) ^ j) ∧ S.feasible231 P d Y)}

def E (P d : ℕ) : ℝ := max 0 (sSup (S.levels P d))

theorem E_nonneg (P d : ℕ) : 0 ≤ S.E P d := le_max_left _ _

def total (d : ℕ) : ℝ := ∑ P ∈ S.shells d, S.E P d

theorem total_nonneg (d : ℕ) : 0 ≤ S.total d :=
  Finset.sum_nonneg fun P _ => S.E_nonneg P d

def passes (C : ℝ) (d : ℕ) : Prop := S.total d ≤ C * q d ^ 2

/-- Equation (237), with the constant fixed before the budgets. -/
def passesOften : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℕ, ∃ d ≥ D, S.passes C d

def cost (d : ℕ) : ℝ := q d ^ 2 / (q d + S.total d)

theorem den_pos (d : ℕ) : 0 < q d + S.total d :=
  add_pos_of_pos_of_nonneg (q_pos d) (S.total_nonneg d)

theorem cost_nonneg (d : ℕ) : 0 ≤ S.cost d :=
  div_nonneg (sq_nonneg _) (S.den_pos d).le

theorem cost_of_pass {C : ℝ} (hc : 0 ≤ C) {d : ℕ} (hp : S.passes C d) :
    1 / (1 + C) ≤ S.cost d := by
  unfold cost
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + C) (S.den_pos d)).2
  unfold passes at hp
  nlinarith [mul_le_mul_of_nonneg_left (one_le_q d) (q_pos d).le]

end Spectrum
end PNorm.SCBAnalysis
end
