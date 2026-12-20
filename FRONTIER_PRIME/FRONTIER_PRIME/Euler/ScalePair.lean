import FRONTIER_PRIME.Euler.GaussianPoisson

/-! Opposite dilations of a dual pair preserve its pairing. Dividing the
logarithmic scale by the dimension gives the volume multiplier exp(t). -/

namespace FrontierPrime.Expanded
open MeasureTheory
open scoped RealInnerProductSpace
set_option autoImplicit false

variable {d : Type} [Fintype d]

noncomputable def scaleFrame (A : LatticeFrame d) (t : ℝ) : LatticeFrame d :=
  Units.mk0 (Real.exp (t / (Fintype.card d : ℝ))) (Real.exp_pos _).ne' • A

theorem scaleFrame_apply (A : LatticeFrame d) (t : ℝ) (x : d → ℝ) :
    scaleFrame A t x = Real.exp (t / (Fintype.card d : ℝ)) • A x := rfl

theorem scale_pair [Nonempty d] {A B : LatticeFrame d} (h : LatticePair A B 1) (t : ℝ) :
    LatticePair (scaleFrame A (-t)) (scaleFrame B t) (Real.exp t) := by
  constructor
  · let a := Real.exp (-t / (Fintype.card d : ℝ))
    have ha : a ≠ 0 := (Real.exp_pos _).ne'
    have hn : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hp : a ^ Fintype.card d = Real.exp (-t) := by
      unfold a
      rw [← Real.exp_nat_mul, mul_comm, div_mul_cancel₀ _ hn]
    have hs : |(a ^ Module.finrank ℝ (EuclideanSpace ℝ d))⁻¹| = Real.exp t := by
      rw [finrank_euclideanSpace, hp, Real.exp_neg, inv_inv, abs_of_pos (Real.exp_pos t)]
    have hm : Measurable (fun v : EuclideanSpace ℝ d => a • v) := measurable_const_smul a
    have he : (scaleFrame A (-t) : (d → ℝ) → EuclideanSpace ℝ d) =
        (fun v : EuclideanSpace ℝ d => a • v) ∘ A := rfl
    rw [he, ← Measure.map_map hm A.continuous.measurable, h.1, ENNReal.ofReal_one,
      one_smul, Measure.map_addHaar_smul _ ha, hs]
  · intro x y
    rw [scaleFrame_apply, scaleFrame_apply, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, one_mul, h.2]

end FrontierPrime.Expanded
