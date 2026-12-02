import ModifiedNSE.PhysicalFourierSynthesis

/-! Spatial derivatives of the real torus Fourier synthesis. -/

set_option autoImplicit false

namespace ModifiedNSE.PhysicalFourierSynthesis
noncomputable section
open scoped BigOperators ContDiff

variable {d : ℕ}

/-- Multiplier for the derivative in the unit torus coordinate. -/
def derivativeSymbol (j : Fin d) (k : Mode d) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (k j : ℂ)

theorem derivative_moments (b : Mode d → ℂ)
    (hb : ∀ m : ℕ, Summable (fun k => LatticeMoments.wienerWeight m k * ‖b k‖))
    (j : Fin d) (m : ℕ) :
    Summable (fun k => LatticeMoments.wienerWeight m k * ‖derivativeSymbol j k * b k‖) := by
  let C := ‖2 * (Real.pi : ℂ) * Complex.I‖
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (LatticeMoments.weight_nonneg m k) (norm_nonneg _)) _
    ((hb (m + 1)).mul_left C)
  intro k
  let L := 1 + ∑ l : Fin d, |(k l : ℝ)|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hj : |(k j : ℝ)| ≤ ∑ l : Fin d, |(k l : ℝ)| :=
    Finset.single_le_sum (fun l _ => abs_nonneg (k l : ℝ)) (Finset.mem_univ j)
  have hcoord : |(k j : ℝ)| ≤ L := by dsimp [L]; linarith
  have hsymbol : ‖derivativeSymbol j k‖ = C * |(k j : ℝ)| := by
    unfold derivativeSymbol
    rw [norm_mul, Complex.norm_intCast]
  rw [norm_mul (derivativeSymbol j k) (b k), hsymbol]
  change L ^ m * (C * |(k j : ℝ)| * ‖b k‖) ≤ C * (L ^ (m + 1) * ‖b k‖)
  calc
    _ ≤ L ^ m * (C * L * ‖b k‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoord (norm_nonneg _)) (norm_nonneg _)) (pow_nonneg hL _)
    _ = _ := by rw [pow_succ]; ring

private theorem quotientPoint_surjective (d : ℕ) : Function.Surjective (@Periodic.quotientPoint d) := by
  intro x
  have h (j : Fin d) : ∃ r : ℝ, (r : UnitAddCircle) = x j :=
    QuotientAddGroup.mk_surjective (x j)
  choose r hr using h
  exact ⟨WithLp.toLp 2 r, funext hr⟩

theorem coordinateDerivative_scalar (b : Mode d → ℂ)
    (hb : ∀ m : ℕ, Summable (fun k => LatticeMoments.wienerWeight m k * ‖b k‖))
    (j : Fin d) (x : Periodic.Torus d) :
    Periodic.coordinateDerivative (fun y => (scalar b y).re) j x =
      (scalar (fun k => derivativeSymbol j k * b k) x).re := by
  obtain ⟨z, rfl⟩ := quotientPoint_surjective d x
  let v := EuclideanSpace.single j (1 : ℝ)
  let G : Periodic.Space d → ℂ := fun y => scalar b (Periodic.quotientPoint y)
  have hl : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hg : HasFDerivAt G (fderiv ℝ G z) z :=
    ((scalar_contDiff b hb).differentiable (by simp) z).hasFDerivAt
  have hpath := hg.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hr : HasDerivAt (fun r : ℝ => (G (z + r • v)).re) ((fderiv ℝ G z v).re) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hpath
  have hquot (r : ℝ) : Periodic.quotientPoint (z + r • v) =
      Function.update (Periodic.quotientPoint z) j (Periodic.quotientPoint z j + (r : UnitAddCircle)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [v, Periodic.quotientPoint, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, AddCircle.coe_add]
    · simp [v, Periodic.quotientPoint, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply, hi, Ne.symm hi, Function.update_of_ne hi]
  unfold Periodic.coordinateDerivative
  simp_rw [← hquot]
  change deriv (fun r : ℝ => (G (z + r • v)).re) 0 = _
  rw [hr.deriv]
  exact congrArg Complex.re (scalar_lift_fderiv_single b hb z j)

theorem coordinateDerivative_two_scalar (b : Mode d → ℂ)
    (hb : ∀ m : ℕ, Summable (fun k => LatticeMoments.wienerWeight m k * ‖b k‖))
    (j l : Fin d) (x : Periodic.Torus d) :
    Periodic.coordinateDerivative (fun y =>
      Periodic.coordinateDerivative (fun z => (scalar b z).re) j y) l x =
      (scalar (fun k => derivativeSymbol l k * (derivativeSymbol j k * b k)) x).re := by
  simp only [coordinateDerivative_scalar b hb]
  exact coordinateDerivative_scalar _ (derivative_moments b hb j) l x

/-- Spectral solenoidality gives the literal torus divergence constraint. -/
theorem divergence_field (c : Coeff d)
    (hc : ∀ (i : Fin d) (m : ℕ), Summable (fun k => LatticeMoments.wienerWeight m k * ‖c k i‖))
    (hs : ∀ k : Mode d, (∑ i : Fin d, (k i : ℂ) * c k i) = 0)
    (x : Periodic.Torus d) : Periodic.divergence (field c) x = 0 := by
  let term (i : Fin d) (k : Mode d) := UnitAddTorus.mFourier k x * (derivativeSymbol i k * c k i)
  have hterm (i : Fin d) : Summable (term i) := by
    have hnorm : Summable (fun k => ‖derivativeSymbol i k * c k i‖) := by
      simpa only [LatticeMoments.wienerWeight, pow_zero, one_mul] using
        derivative_moments (fun k => c k i) (hc i) i 0
    apply Summable.of_norm_bounded hnorm
    intro k
    have hchar := (UnitAddTorus.mFourier k).norm_coe_le_norm x
    rw [UnitAddTorus.mFourier_norm] at hchar
    simpa only [term, norm_mul, one_mul] using
      mul_le_mul_of_nonneg_right hchar (norm_nonneg (derivativeSymbol i k * c k i))
  have hzero (k : Mode d) : (∑ i : Fin d, term i k) = 0 := by
    calc
      _ = (UnitAddTorus.mFourier k x * (2 * (Real.pi : ℂ) * Complex.I)) *
          ∑ i : Fin d, (k i : ℂ) * c k i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [term, derivativeSymbol]
        ring
      _ = 0 := by rw [hs k, mul_zero]
  have hdiff (i : Fin d) :
      Periodic.coordinateDerivative (fun y => field c y i) i x = (∑' k, term i k).re :=
    coordinateDerivative_scalar (fun k => c k i) (hc i) i x
  unfold Periodic.divergence
  simp only [hdiff, ← Complex.re_sum]
  rw [← Summable.tsum_finsetSum (fun i (_ : i ∈ Finset.univ) => hterm i)]
  simp only [hzero, tsum_zero, Complex.zero_re]

end
end ModifiedNSE.PhysicalFourierSynthesis
