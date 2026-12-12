import KTheta6N.Spine.KThetaHighRowExpansion
import KTheta6N.Spine.KThetaHighQuotientMoments
import KTheta6N.Spine.KThetaThirdBandRegularizedDepth

/-!
Third-band valuation bounds for the actual quotient matrix and individual
row-choice terms. They use only the already established quotient moment
bound. A separate regrouping theorem is needed to obtain both Vandermonde
gains for pairs of pole nodes. These candidate declarations require external
Lean compilation and theorem-level axiom audit; they do not close a high
band or the high coefficient input.
-/

open Polynomial Finset
open scoped BigOperators
namespace KTheta.ThirdBandMixedTerm
noncomputable section

/-- Each entry of the actual quotient matrix is p-integral in the third
high band. No restriction on the individual matrix indices is needed. -/
theorem quotient_entry_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (i j : Fin (6*n)) :
    Apery.GV p (HighRankOne.quotientMatrix n i j) 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hk : i.val + j.val ≤ 12*n-2 := by omega
  have h := HighQuotientMoments.quotientMoment_third_band n p
    (i.val+j.val) hn h16 hk
  simpa only [HighRankOne.quotientMatrix, Matrix.of_apply] using Apery.GV.C h

/-- All square minors of the actual quotient contribution are p-integral.
The row and column maps need not be injective. -/
theorem quotient_minor_integral (n p h : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p)
    (rows cols : Fin h → Fin (6*n)) :
    Apery.GV p ((HighRankOne.quotientMatrix n).submatrix rows cols).det 0 := by
  have hd := Apery.det_GV (p := p) ((HighRankOne.quotientMatrix n).submatrix rows cols)
    (fun _ => 0) (fun _ => 0) (by
      intro i j
      change Apery.GV p (HighRankOne.quotientMatrix n (rows i) (cols j)) (0 + 0)
      simpa only [zero_add] using
        quotient_entry_integral n p hn h16 (rows i) (cols j))
  simpa only [Finset.sum_const_zero, zero_add] using hd

/-- Removing scalar weights from the concrete row choice leaves a matrix
with p-integral entries in the third band. -/
theorem bare_entry_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p)
    (f : Fin (6*n) → Option ℕ) (i j : Fin (6*n)) :
    Apery.GV p (HighRowExpansion.bareMatrix n f i j) 0 := by
  cases hf : f i with
  | none =>
      simpa only [HighRowExpansion.bareMatrix, Matrix.of_apply,
        HighRowExpansion.bareRow, hf] using quotient_entry_integral n p hn h16 i j
  | some a =>
      have hj := Apery.GV.C (Phase5Tail.node_power_integral p a j.val)
      simpa only [HighRowExpansion.bareMatrix, Matrix.of_apply,
        HighRowExpansion.bareRow, hf, HighRankOne.poleVector] using hj

/-- The bare determinant is integral for every actual row choice. -/
theorem bare_determinant_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p)
    (f : Fin (6*n) → Option ℕ) :
    Apery.GV p (HighRowExpansion.bareMatrix n f).det 0 := by
  have hd := Apery.det_GV (p := p) (HighRowExpansion.bareMatrix n f)
    (fun _ => 0) (fun _ => 0) (by
      intro i j
      simpa only [add_zero] using bare_entry_integral n p hn h16 f i j)
  simpa only [Finset.sum_const_zero, zero_add] using hd

/-- Depth assigned to a row's scalar, with zero cost for quotient rows. -/
def rowDepth {n : ℕ} (f : Fin (6*n) → Option ℕ)
    (r : Fin (6*n) → ℚ) (i : Fin (6*n)) : ℚ :=
  match f i with
  | none => 0
  | some _ => r i

/-- Actual chosen-row determinants inherit every supplied pole scalar depth;
all quotient and geometric-vector factors are already shown integral.
This is a one-sided row expansion bound. It does not assert a paired
Vandermonde gain. -/
theorem chosen_determinant_depth (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p)
    (f : Fin (6*n) → Option ℕ) (r : Fin (6*n) → ℚ)
    (hw : ∀ i a, f i = some a →
      Apery.GV p (HighRankOne.poleWeight n a) (r i)) :
    Apery.GV p (HighRowExpansion.chosenMatrix n f).det
      (∑ i, rowDepth f r i) := by
  have hs (i : Fin (6*n)) :
      Apery.GV p (HighRowExpansion.scalar n i (f i)) (rowDepth f r i) := by
    cases hf : f i with
    | none =>
        simpa [HighRowExpansion.scalar, hf, rowDepth] using
          (Apery.GV.C (p := p) (Apery.VG.one (p := p)))
    | some a =>
        have hv := Apery.GV.C (Phase5Tail.node_power_integral p a i.val)
        have h := (hw i a hf).mul hv
        simpa only [HighRowExpansion.scalar, hf, rowDepth,
          HighRankOne.poleVector, add_zero] using h
  have hp := Apery.GV.prod (p := p) Finset.univ
    (f := fun i => HighRowExpansion.scalar n i (f i))
    (r := fun i => rowDepth f r i) (by intro i hi; exact hs i)
  have hd := bare_determinant_integral n p hn h16 f
  rw [HighRowExpansion.chosen_det_factor]
  simpa only [add_zero] using hp.mul hd

/-- A row choice containing only quotient rows and actual high-pole rows
has an explicit valuation bound, without any pole-depth hypothesis. -/
theorem chosen_high_poles_depth (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (f : Fin (6*n) → Option ℕ)
    (hhigh : ∀ i a, f i = some a → a ∈ Family.poles n ∧ p < a) :
    Apery.GV p (HighRowExpansion.chosenMatrix n f).det
      (∑ i, rowDepth f (fun _ => -7) i) := by
  apply chosen_determinant_depth n p hn h16 f (fun _ => -7)
  intro i a hi
  have ha := hhigh i a hi
  exact ThirdBandRegularizedDepth.high_pole_weight n p a hn h16 h8 ha.1 ha.2

/-- For protected high poles the same concrete determinant estimate gains
five depth units for each selected pole row. -/
theorem chosen_protected_high_poles_depth (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (h8 : p ≤ 8*n)
    (f : Fin (6*n) → Option ℕ)
    (hhigh : ∀ i a, f i = some a → ∃ s,
      s ∈ Icc 1 (8*n-p) ∧ s ≤ n ∧ a = p+s) :
    Apery.GV p (HighRowExpansion.chosenMatrix n f).det
      (∑ i, rowDepth f (fun _ => -2) i) := by
  apply chosen_determinant_depth n p hn h16 f (fun _ => -2)
  intro i a hi
  obtain ⟨s, hs, hsn, ha⟩ := hhigh i a hi
  subst a
  exact ThirdBandRegularizedDepth.protected_high_pole_weight n p s
    hn h16 h8 hs hsn

end
end KTheta.ThirdBandMixedTerm
