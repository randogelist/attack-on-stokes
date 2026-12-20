import FRONTIER_WITNESS.Spine.JetDetVandermonde
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The 16-column lower bound, with explicit natural-number constants. -/

noncomputable section
namespace FrontierWitness

def jetMatrix (s : Fin 16 → ℝ) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun j k => s j ^ (k.val % 4) * Real.exp (-(2 * ((k.val / 4 : ℕ) : ℝ)) * s j)

namespace Jet

private def pivots (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => pivots a n * pivot a n

private theorem pivots_eq (a n : ℕ) : pivotProd a n = pivots a n := by
  induction n with
  | zero => simp [pivotProd, pivots]
  | succ n ih =>
    unfold pivotProd at ih ⊢
    rw [Fin.prod_univ_castSucc, pivots]
    simp only [Fin.val_castSucc, Fin.val_last, ih]

private def integerMass : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, a => pivots a n * integerMass n (a+1)

private theorem mass_eq (n a : ℕ) : mass n a = integerMass n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [mass, integerMass, pivots_eq, ih]

private theorem mass16 : mass 16 0 = 12^4 * 768^16 := by
  rw [mass_eq]
  decide

private def reverseBlocks (j : Fin 16) : Fin 16 :=
  ⟨(3 - j.val / 4) * 4 + j.val % 4, by omega⟩

private def perm : Equiv.Perm (Fin 16) where
  toFun := reverseBlocks
  invFun := reverseBlocks
  left_inv := by intro i; apply Fin.ext; simp only [reverseBlocks]; omega
  right_inv := by intro i; apply Fin.ext; simp only [reverseBlocks]; omega

private theorem evaluation_eq (s : Fin 16 → ℝ) :
    evaluation 0 s =
      Matrix.of (fun i j => Real.exp (6 * s i) *
        ((jetMatrix s).submatrix (Equiv.refl _) perm i j)) := by
  ext i j
  have hm : (perm j).val % 4 = degree 0 j.val := by
    change (reverseBlocks j).val % 4 = _
    simp only [reverseBlocks, degree]
    omega
  have hr : rate 0 j.val + 2 * ((perm j).val / 4) = 6 := by
    change rate 0 j.val + 2 * ((reverseBlocks j).val / 4) = 6
    simp only [reverseBlocks, rate]
    omega
  have hcast : (rate 0 j.val : ℝ) + 2 * (((perm j).val / 4 : ℕ) : ℝ) = 6 := by
    exact_mod_cast hr
  have he : (rate 0 j.val : ℝ) * s i =
      6 * s i + -(2 * (((perm j).val / 4 : ℕ) : ℝ)) * s i := by
    rw [show (rate 0 j.val : ℝ) = 6 - 2 * (((perm j).val / 4 : ℕ) : ℝ) by
      linarith only [hcast]]
    ring
  simp only [evaluation, Matrix.of_apply, basis, Matrix.submatrix_apply, Equiv.refl_apply,
    jetMatrix, hm, he, Real.exp_add]
  ring

theorem upper_by_jet (s : Fin 16 → ℝ) (hs : ∀ i, s i ≤ Real.log 2) :
    (evaluation 0 s).det ≤ (2 : ℝ)^96 * |(jetMatrix s).det| := by
  have hb (i : Fin 16) : Real.exp (6*s i) ≤ (2 : ℝ)^6 := by
    calc
      _ ≤ Real.exp (6 * Real.log 2) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hs i) (by norm_num))
      _ = _ := by
        simpa only [Nat.cast_ofNat, Real.exp_log (show (0:ℝ) < 2 by norm_num)] using
          Real.exp_nat_mul (Real.log 2) 6
  have hp : (∏ i : Fin 16, Real.exp (6 * s i)) ≤ (2 : ℝ)^96 := by
    calc
      _ ≤ ∏ _i : Fin 16, (2:ℝ)^6 :=
        Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun i _ => hb i)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hp0 : 0 ≤ ∏ i : Fin 16, Real.exp (6 * s i) :=
    Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  refine (le_abs_self _).trans ?_
  rw [evaluation_eq, Matrix.det_mul_column (fun i : Fin 16 => Real.exp (6 * s i))
    ((jetMatrix s).submatrix (Equiv.refl _) perm), abs_mul, abs_of_nonneg hp0,
    Matrix.abs_det_submatrix_equiv_equiv]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

theorem lower_unscaled {s : Fin 16 → ℝ} (hs0 : ∀ j, 0 ≤ s j)
    (hgap : ∀ i j : Fin 16, i < j → ((j.val : ℝ) - i.val)/24 ≤ s j - s i) :
    ((12:ℝ)^4 * 768^16) / 24^120 ≤ (evaluation 0 s).det := by
  have hm : Monotone s := by
    intro i j h
    rcases h.eq_or_lt with he|hl
    · exact le_of_eq (congrArg s he)
    · exact sub_nonneg.mp ((div_nonneg
        (sub_nonneg.mpr (Nat.cast_le.mpr (show i.val ≤ j.val from h)))
        (by norm_num : (0:ℝ) ≤ 24)).trans (hgap i j hl))
  have h := (mul_le_mul_of_nonneg_left (ordinary_gap s hgap)
    (Nat.cast_nonneg (α := ℝ) (mass 16 0))).trans (evaluation_lower 0 s hs0 hm)
  have hg : gridDen 16 = 24^120 := by decide
  rw [hg, mass16, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at h
  simp only [Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (volume_pos 16)
  calc
    (volume 16 : ℝ) * ((12^4 * 768^16) / 24^120) =
        (12:ℝ)^4 * 768^16 * ((volume 16:ℝ) / 24^120) := by ring
    _ ≤ _ := h

end Jet

-- The final rational comparison contains 2^479. Scope the larger limit to this theorem.
set_option exponentiation.threshold 512 in
/-- Uniform in the absolute location of the frame. The scale is absorbed into the
choice of coordinates before defining the jet matrix. -/
theorem det_lower {s : Fin 16 → ℝ} (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ Real.log 2)
    (hgap : ∀ i j : Fin 16, i < j → ((j.val : ℝ) - i.val)/24 ≤ s j - s i) :
    (1:ℝ)/2^479 < |(jetMatrix s).det| := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^96 by norm_num)
  exact (show (2:ℝ)^96 * (1 / 2^479) < (12^4 * 768^16) / 24^120 by norm_num).trans_le
    ((Jet.lower_unscaled hs0 hgap).trans (Jet.upper_by_jet s hs1))

end FrontierWitness
end
