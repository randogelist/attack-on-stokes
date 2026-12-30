import CollatzUniformPrefixBound.Spine.Fourier

/-!
Use the positive-phase additive character on the residue ring. Both the
payoff and the normalized coefficients are indexed by their representatives
in Fin, as in the weighted window bound.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows
open Finset CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The normalized Fourier coefficients of a payoff on ternary residues. -/
def normalized (h : ℕ) (P : Fin (3^h) → ℝ) : Fin (3^h) → ℂ :=
  fun i => (∑ a : Fin (3^h), (P a : ℂ) *
    ZMod.stdAddChar ((i.val : ZMod (3^h)) * (a.val : ZMod (3^h)))) / (3:ℂ)^h

private def residueEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

/-- Transport both indices of the unnormalized transform along the same
equivalence. In particular no multiplicity is introduced on either side. -/
private theorem fin_parseval (n : ℕ) [NeZero n] (P : Fin n → ℝ) :
    (∑ i : Fin n, ‖∑ a : Fin n, (P a : ℂ) *
      ZMod.stdAddChar ((i.val : ZMod n) * (a.val : ZMod n))‖ ^ 2) =
    (n:ℝ) * (∑ a, P a ^ 2) := by
  let e := residueEquiv n
  let f : ZMod n → ℝ := fun x => P (e.symm x)
  have hf (a : Fin n) : f (e a) = P a := congrArg P (e.symm_apply_apply a)
  have hft (i : Fin n) :
      (∑ a : Fin n, (P a : ℂ) *
        ZMod.stdAddChar ((i.val : ZMod n) * (a.val : ZMod n))) =
      cyclicFT f (e i) := by
    unfold cyclicFT
    refine Fintype.sum_equiv e _ _ ?_
    intro a
    exact congrArg (fun z : ℝ => (z:ℂ) * ZMod.stdAddChar (e i * e a)) (hf a).symm
  have hs : (∑ a, P a ^ 2) = ∑ x, f x ^ 2 := by
    refine Fintype.sum_equiv e _ _ ?_
    intro a
    exact congrArg (fun z : ℝ => z ^ 2) (hf a).symm
  calc
    _ = ∑ x, ‖cyclicFT f x‖ ^ 2 := by
      refine Fintype.sum_equiv e _ _ ?_
      intro i
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hft i)
    _ = (n:ℝ) * (∑ x, f x ^ 2) := cyclicFT_parseval f
    _ = _ := congrArg (fun z : ℝ => (n:ℝ) * z) hs.symm

theorem normalized_parseval (h : ℕ) (P : Fin (3^h) → ℝ) :
    (∑ i, ‖normalized h P i‖ ^ 2) = (∑ a, P a ^ 2) / (3:ℝ)^h := by
  simp only [normalized, norm_div, norm_pow, Complex.norm_ofNat, div_pow]
  rw [← sum_div, fin_parseval (3^h) P, Nat.cast_pow, Nat.cast_ofNat,
    pow_two ((3:ℝ)^h)]
  exact mul_div_mul_left _ _ (by positivity : (3:ℝ)^h ≠ 0)

end CollatzDeltaOne.Positive.Windows
end
