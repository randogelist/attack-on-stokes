import PNorm.SCBAnalysis.Spine.Levels
import PNorm.SCBAnalysis.Spine.Dissipation
import PNorm.SCBAnalysis.Spine.Geometry
import PNorm.SCBAnalysis.Spine.CellMean

/-!
BX72–74 and BX86, arithmetic mean case. We retain disjoint finite
cell sets, so the estimate applies to arbitrary subcollections of late
budgets. The signed integral and geometric information are separate.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace PNorm.SCBAnalysis

/-- D is a majorant for the cap-four defect. The condition on its
comparison with E is the separation estimate (236). -/
structure Accounting (S : Spectrum) where
  onset : ℕ
  cells : ℕ → Finset ℕ
  separate : ∀ d e, d ≠ e → Disjoint (cells d) (cells e)
  K : ℝ
  Kpos : 0 < K
  many : ∀ d ≥ onset, q d ≤ K * ((cells d).card : ℝ)
  few : ∀ d ≥ onset, ((cells d).card : ℝ) ≤ K * q d
  shellCap : ∀ d ≥ onset, ((S.shells d).card : ℝ) ≤ K * q d
  D : ℕ → ℕ → ℝ
  Dnonneg : ∀ d ≥ onset, ∀ P ∈ S.shells d, 0 ≤ D d P
  separation236 : ∀ d ≥ onset, ∀ P ∈ S.shells d,
    D d P ≤ 2 * max 1 (S.E P d)
  A : ℕ → ℕ → ℝ
  Apos : ∀ d ≥ onset, ∀ i ∈ cells d, 0 ≤ A d i
  start : ℕ → ℕ → ℕ
  r : ℝ
  r0 : 0 ≤ r
  r1 : r < 1
  /-- Cubed form of the maximizing shell in (208). R and R₀ are
  the ratio at i and at its first eligible cell, respectively. -/
  envelope208 : ∀ d ≥ onset, ∀ i ∈ cells d, A d i ≤ 1 ∨
    ∃ P ∈ S.shells d, ∃ R R₀ : ℝ, start d P ≤ i ∧
      R₀ ≤ K ^ 3 * D d P ∧ R ≤ R₀ * (r ^ (i - start d P)) ^ 3 ∧
      (A d i - 1) ^ 3 ≤ R * (D d P) ^ 2
  loss : ℕ → ℝ
  loss0 : ∀ i, 0 ≤ loss i
  L : ℝ
  kinetic205 : ∀ s : Finset ℕ, ∑ i ∈ s, loss i ≤ L
  w : ℝ
  w0 : 0 ≤ w
  w1 : w < 1
  c : ℝ
  cpos : 0 < c
  /-- A normalized height-cell upper bound for F. Constants in
  (205) and (211) are absorbed into the scaling of F and c. -/
  F : ℕ → ℝ
  reciprocal205 : ∀ d ≥ onset, ∀ i ∈ cells d, c ^ 7 ≤ loss i ^ 4 * F i ^ 4

namespace Accounting
variable {S : Spectrum} (B : Accounting S)

def b (i : ℕ) : ℝ := smoothLoss B.w B.loss i

def payment (d : ℕ) : ℝ := ∑ i ∈ B.cells d, B.b i

def H : ℝ := B.K + B.K / (1 - B.r) * (2 * (B.K + 1))

def factor : ℝ := B.K ^ 2 * B.H / B.c

/-- Remaining signed integral inequality on one quiet budget. -/
def cellEstimate (d : ℕ) : Prop :=
  ∀ i ∈ B.cells d, B.F i ^ 4 ≤ B.b i ^ 3 * B.A d i ^ 7

theorem b_nonneg (i : ℕ) : 0 ≤ B.b i :=
  smoothLoss_nonneg B.w0 B.loss0 i

theorem payment_nonneg (d : ℕ) : 0 ≤ B.payment d :=
  Finset.sum_nonneg fun i _ => B.b_nonneg i

theorem factor_nonneg : 0 ≤ B.factor := by
  have hk := B.Kpos
  have hc := B.cpos
  have hden := sub_pos.mpr B.r1
  unfold factor H
  positivity

theorem sumD (d : ℕ) (hd : B.onset ≤ d) :
    ∑ P ∈ S.shells d, B.D d P ≤ 2 * (B.K + 1) * (q d + S.total d) := by
  calc
    _ ≤ ∑ P ∈ S.shells d, 2 * (1 + S.E P d) := by
      refine Finset.sum_le_sum fun P hp => (B.separation236 d hd P hp).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      exact max_le (le_add_of_nonneg_right (S.E_nonneg P d))
        (le_add_of_nonneg_left zero_le_one)
    _ = 2 * (((S.shells d).card : ℝ) + S.total d) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp [Spectrum.total]
    _ ≤ _ := by
      nlinarith only [B.shellCap d hd, q_pos d, mul_nonneg B.Kpos.le (S.total_nonneg d)]

theorem sumA (d : ℕ) (hd : B.onset ≤ d) :
    ∑ i ∈ B.cells d, B.A d i ≤ B.H * (q d + S.total d) := by
  have wit : ∀ i ∈ B.cells d, B.A d i ≤ 1 ∨
      ∃ P ∈ S.shells d, B.A d i ≤ 1 +
        charge B.r (B.start d P) (B.K * B.D d P) i := by
    intro i hi
    rcases B.envelope208 d hd i hi with h | ⟨P, hp, R, R₀, h₁, h₂, h₃, h₄⟩
    · exact Or.inl h
    · exact Or.inr ⟨P, hp, charge_of_cubic h₁ B.r0 B.Kpos.le
        (B.Dnonneg d hd P hp) h₂ h₃ h₄⟩
  have hm := charge_sum_bound_of_witness (B.cells d) (S.shells d) (B.A d)
    (B.D d) (B.start d) B.r B.K B.r0 B.r1 B.Kpos.le (B.Dnonneg d hd) wit
  have h₁ := (B.few d hd).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (S.total_nonneg d)) B.Kpos.le)
  have h₂ := mul_le_mul_of_nonneg_left (B.sumD d hd)
    (div_nonneg B.Kpos.le (sub_nonneg.mpr B.r1.le))
  refine hm.trans ((add_le_add h₁ h₂).trans ?_)
  apply le_of_eq
  unfold H
  ring

theorem cell_lower (d : ℕ) (hd : B.onset ≤ d) (he : B.cellEstimate d)
    (i : ℕ) (hi : i ∈ B.cells d) : B.c ≤ B.A d i * B.b i := by
  refine cell_product_lower (B.loss0 i) (loss_le_smoothLoss B.w0 B.loss0 i)
    (B.Apos d hd i hi) B.cpos.le ?_
  calc
    _ ≤ B.loss i ^ 4 * B.F i ^ 4 := B.reciprocal205 d hd i hi
    _ ≤ B.loss i ^ 4 * (B.b i ^ 3 * B.A d i ^ 7) :=
      mul_le_mul_of_nonneg_left (he i hi) (pow_nonneg (B.loss0 i) _)
    _ = _ := by unfold b; ring

/-- One budget pays its (242) term out of the smoothed kinetic loss. -/
theorem cost_bound (d : ℕ) (hd : B.onset ≤ d) (he : B.cellEstimate d) :
    S.cost d ≤ B.factor * B.payment d := by
  have hj : B.c * ((B.cells d).card : ℝ) ^ 2 ≤
      (∑ i ∈ B.cells d, B.A d i) * B.payment d :=
    cell_mean (B.cells d) (B.A d) B.b B.c (B.Apos d hd)
      (fun i _ => B.b_nonneg i) (B.cell_lower d hd he)
  have h := hj.trans (mul_le_mul_of_nonneg_right (B.sumA d hd) (B.payment_nonneg d))
  unfold Spectrum.cost factor
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (S.den_pos d) B.cpos).2
  calc
    q d ^ 2 * B.c ≤ (B.K * ((B.cells d).card : ℝ)) ^ 2 * B.c :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (q_pos d).le (B.many d hd) 2)
        B.cpos.le
    _ = B.K ^ 2 * (B.c * ((B.cells d).card : ℝ) ^ 2) := by ring
    _ ≤ B.K ^ 2 * (B.H * (q d + S.total d) * B.payment d) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- Each cell belongs to at most one budget. -/
theorem payment_bound (s : Finset ℕ) :
    ∑ d ∈ s, B.payment d ≤ B.L / (1 - B.w) := by
  have hp : Set.PairwiseDisjoint (↑s : Set ℕ) B.cells :=
    fun d _ e _ hne => B.separate d e hne
  unfold payment
  rw [← Finset.sum_biUnion hp]
  exact smoothLoss_bound B.w0 B.w1 B.loss0 B.kinetic205 _

end Accounting
end PNorm.SCBAnalysis
end
