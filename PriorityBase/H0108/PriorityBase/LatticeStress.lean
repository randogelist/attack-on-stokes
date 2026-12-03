import PriorityBase.PeriodizedData
import ModifiedNSE.FourierEvolutionLimit

/-! The stress of a sum of periodic copies differs from the sum of their
stresses by cross terms. Estimates on the entire centered cell control that
nonlinear defect uniformly as the side length grows. -/
namespace PriorityBase.LatticeStress
open ModifiedNSE ModifiedNSE.Euclidean PeriodizedData Finset
noncomputable section
variable {d : ℕ}

def shift (L : ℝ) (x : Space d) (k : Mode d) : Space d := x + L • frequency k

def latticeSum {E : Type*} [NormedAddCommGroup E] (L : ℝ) (f : Space d → E) (x : Space d) : E :=
  ∑' k : Mode d, f (shift L x k)

theorem latticeSum_periodic {E : Type*} [NormedAddCommGroup E]
    (L : ℝ) (f : Space d → E) (x : Space d) (m : Mode d) :
    latticeSum L f (shift L x m) = latticeSum L f x := by
  have compose (k : Mode d) : shift L (shift L x m) k = shift L x (m + k) := by
    ext j
    simp [shift, frequency]
    ring
  unfold latticeSum
  simp_rw [compose]
  exact (Equiv.addLeft m).tsum_eq (fun k => f (shift L x k))

/-- This constant depends only on dimension. -/
def tailConstant (d : ℕ) : ℝ :=
  (4 * (d : ℝ)) ^ (d+1) * ∑' k : Mode d, (LatticeMoments.wienerWeight (d+1) k)⁻¹

private theorem wpos (d : ℕ) (k : Mode d) : 0 < LatticeMoments.wienerWeight (d+1) k := by
  unfold LatticeMoments.wienerWeight
  positivity

theorem tailConstant_nonneg (d : ℕ) : 0 ≤ tailConstant d := by
  unfold tailConstant
  exact mul_nonneg (by positivity) (tsum_nonneg fun k => (inv_pos.mpr (wpos d k)).le)

private theorem separate {L : ℝ} (hL : 0 < L) {x : Space d} (cell : ∀ i, |x i| ≤ L/2)
    {k : Mode d} (hk : k ≠ 0) :
    L * (1 + ∑ j : Fin d, |(k j : ℝ)|) ≤ 4 * (d : ℝ) * (1 + ‖shift L x k‖) := by
  have one {j : Fin d} (h : k j ≠ 0) : (1 : ℝ) ≤ |(k j : ℝ)| := by
    have z : (1 : ℤ) ≤ |k j| := by have := abs_pos.mpr h; omega
    exact_mod_cast z
  have entry (j : Fin d) : L * |(k j : ℝ)| ≤ 2 * ‖shift L x k‖ := by
    by_cases h : k j = 0
    · simp [h]
    have a : |L * (k j : ℝ)| ≤ |(shift L x k) j| + |x j| := by
      have e : (shift L x k) j - x j = L * (k j : ℝ) := by simp [shift, frequency]
      rw [← e]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos hL] at a
    have coord : |(shift L x k) j| ≤ ‖shift L x k‖ := PiLp.norm_apply_le (shift L x k) j
    nlinarith [cell j, mul_le_mul_of_nonneg_left (one h) hL.le]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => entry j)
  rw [← Finset.mul_sum] at sum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  obtain ⟨j,hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have len : 1 ≤ ∑ j : Fin d, |(k j : ℝ)| := (one hj).trans
    (Finset.single_le_sum (f := fun j : Fin d => |(k j : ℝ)|) (fun j _ => abs_nonneg _) (mem_univ j))
  nlinarith [mul_le_mul_of_nonneg_left len hL.le, Nat.cast_nonneg (α := ℝ) d]

/-- On the centered cell the lattice sum is absolutely summable and the
noncentral copies are bounded by a dimension constant times L^(-(d+1)).
The hypothesis is the algebraic tail available for a smooth NSE velocity. -/
theorem sum_error {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : Space d → E} {A L : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    (decay : ∀ y, (1+‖y‖)^(d+1) * ‖f y‖ ≤ A)
    {x : Space d} (cell : ∀ i, |x i| ≤ L/2) :
    Summable (fun k : Mode d => ‖f (shift L x k)‖) ∧
    ‖latticeSum L f x - f x‖ ≤ tailConstant d * A / L^(d+1) := by
  classical
  let c := (4 * (d : ℝ))^(d+1) * A / L^(d+1)
  let w (k : Mode d) := (LatticeMoments.wienerWeight (d+1) k)⁻¹
  let rest (k : Mode d) : E := if k = 0 then 0 else f (shift L x k)
  have sm : Summable (fun k => c * w k) := (FourierEvolutionLimit.inverse_weight_summable d).mul_left c
  have bound (k : Mode d) : ‖rest k‖ ≤ c * w k := by
    by_cases h : k = 0
    · simp only [rest, if_pos h, norm_zero, c, w]
      exact mul_nonneg (by positivity) (inv_pos.mpr (wpos d k)).le
    · simp only [rest, if_neg h, w, c, ← div_eq_mul_inv]
      apply (le_div_iff₀ (wpos d k)).mpr
      apply (le_div_iff₀ (pow_pos hL _)).mpr
      have q := pow_le_pow_left₀ (mul_nonneg hL.le (by positivity)) (separate hL cell h) (d+1)
      rw [mul_pow, mul_pow] at q
      calc
        ‖f (shift L x k)‖ * LatticeMoments.wienerWeight (d+1) k * L^(d+1) =
            (L^(d+1) * (1+∑ j : Fin d, |(k j : ℝ)|)^(d+1)) * ‖f (shift L x k)‖ := by
              unfold LatticeMoments.wienerWeight; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right q (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (decay _) (by positivity)
  have absRest := sm.of_nonneg_of_le (fun k => norm_nonneg (rest k)) bound
  have shift0 : shift L x 0 = x := by ext i; simp [shift, frequency]
  have part (k : Mode d) : f (shift L x k) = rest k + (if k = 0 then f x else 0) := by
    by_cases h : k = 0 <;> simp [h, rest, shift0]
  have atom : Summable (fun k : Mode d => if k = 0 then f x else 0) := (hasSum_ite_eq _ _).summable
  have split : latticeSum L f x = (∑' k, rest k) + f x := by
    unfold latticeSum
    simp_rw [part]
    rw [absRest.of_norm.tsum_add atom, tsum_ite_eq]
  refine ⟨?_, ?_⟩
  · have atomNorm : Summable (fun k : Mode d => if k = 0 then ‖f x‖ else 0) := (hasSum_ite_eq _ _).summable
    apply (absRest.add atomNorm).of_nonneg_of_le (fun _ => norm_nonneg _) _
    intro k
    by_cases h : k = 0 <;> simp [h, rest, shift0]
  · rw [split, add_sub_cancel_right]
    calc
      _ ≤ ∑' k, ‖rest k‖ := norm_tsum_le_tsum_norm absRest
      _ ≤ ∑' k, c * w k := absRest.tsum_le_tsum bound sm
      _ = _ := by rw [tsum_mul_left]; unfold tailConstant c w; ring


/-- Localized quadratic interactions of different lattice copies. Both
quantities are computed with the full periodization, without a mode cutoff. -/
theorem stress_error (u : Space d → Space d) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    (decay : ∀ y, (1+‖y‖)^(d+1) * ‖u y‖ ≤ A)
    {x : Space d} (cell : ∀ i, |x i| ≤ L/2) (i j : Fin d) :
    let q := tailConstant d / L^(d+1)
    |latticeSum L (fun y => u y i) x * latticeSum L (fun y => u y j) x -
      latticeSum L (fun y => u y i * u y j) x| ≤ (3+q)*q*A^2 := by
  intro q
  let f (i : Fin d) (y : Space d) := u y i
  have cmp (i : Fin d) (y : Space d) : (1+‖y‖)^(d+1) * |f i y| ≤ A :=
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u y) i) (by positivity)).trans (decay y)
  have sup (i : Fin d) (y : Space d) : |f i y| ≤ A :=
    (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg y]))).trans (cmp i y)
  have prod (y : Space d) : (1+‖y‖)^(d+1) * ‖f i y * f j y‖ ≤ A^2 := by
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc, sq]
    exact mul_le_mul (cmp i y) (sup j y) (abs_nonneg _) hA
  have err (l : Fin d) : |latticeSum L (f l) x - f l x| ≤ q*A := by
    simpa only [Real.norm_eq_abs, q, div_mul_eq_mul_div] using (sum_error (f := f l) hA hL (cmp l) cell).2
  have errp : |latticeSum L (fun y => f i y*f j y) x - f i x*f j x| ≤ q*A^2 := by
    simpa only [Real.norm_eq_abs, q, div_mul_eq_mul_div] using (sum_error (sq_nonneg A) hL prod cell).2
  let P (l : Fin d) := latticeSum L (f l) x
  let S := latticeSum L (fun y => f i y*f j y) x
  have hq : 0 ≤ q := div_nonneg (tailConstant_nonneg _) (by positivity)
  have cap : |P j| ≤ q*A + A := by
    have triangle := abs_add_le (P j-f j x) (f j x)
    rw [sub_add_cancel] at triangle
    exact triangle.trans (add_le_add (err j) (sup j x))
  change |P i * P j - S| ≤ _
  rw [show P i * P j - S = (P i-f i x)*P j + f i x*(P j-f j x) + (f i x*f j x-S) by ring]
  calc
    _ ≤ |(P i-f i x)*P j| + |f i x*(P j-f j x)| + |f i x*f j x-S| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (q*A)*(q*A+A) + A*(q*A) + q*A^2 := by
      rw [abs_mul, abs_mul, abs_sub_comm (f i x*f j x)]
      exact add_le_add (add_le_add (mul_le_mul (err i) cap (abs_nonneg _) (by positivity))
        (mul_le_mul (sup i x) (err j) (abs_nonneg _) hA)) errp
    _ = _ := by ring

/-- The error in the periodized convection tensor at physical time and position. -/
def stressDefect (L : ℝ) (u : ℝ → Space d → Space d) (i j : Fin d)
    (z : ℝ × Space d) : ℝ :=
  latticeSum L (fun y => u z.1 y i) z.2 * latticeSum L (fun y => u z.1 y j) z.2 -
    latticeSum L (fun y => u z.1 y i * u z.1 y j) z.2

private theorem measurable_stressDefect (L : ℝ) {u : ℝ → Space d → Space d}
    (hu : Measurable (Function.uncurry u)) (i j : Fin d) : Measurable (stressDefect L u i j) := by
  have component (k : Mode d) (i : Fin d) : Measurable (fun z : ℝ × Space d => u z.1 (shift L z.2 k) i) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.comp hu).comp
      (measurable_fst.prodMk (measurable_snd.add measurable_const))
  exact ((Measurable.tsum (fun k => component k i)).mul (Measurable.tsum (fun k => component k j))).sub
    (Measurable.tsum (fun k => (component k i).mul (component k j)))

/-- Testing the nonlinear defect against an integrable spacetime kernel on a
centered cell costs its L¹ norm. The measure can be restricted to the causal
time window and physical cell of a Duhamel convolution. -/
theorem integrated_stress_error {A L : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    {u : ℝ → Space d → Space d} (hu : Measurable (Function.uncurry u))
    {μ : MeasureTheory.Measure (ℝ × Space d)} {K : ℝ × Space d → ℝ}
    (kernel : MeasureTheory.Integrable K μ)
    (region : ∀ᵐ z ∂μ, (∀ l, |z.2 l| ≤ L/2) ∧ ∀ y, (1+‖y‖)^(d+1) * ‖u z.1 y‖ ≤ A)
    (i j : Fin d) :
    let q := tailConstant d / L^(d+1)
    MeasureTheory.Integrable (fun z => stressDefect L u i j z * K z) μ ∧
      |∫ z, stressDefect L u i j z * K z ∂μ| ≤ ((3+q)*q*A^2) * ∫ z, |K z| ∂μ := by
  intro q
  let C := (3+q)*q*A^2
  have bound : ∀ᵐ z ∂μ, ‖stressDefect L u i j z‖ ≤ C := by
    filter_upwards [region] with z h
    exact stress_error (u z.1) hA hL h.2 h.1 i j
  refine ⟨kernel.bdd_mul (measurable_stressDefect L hu i j).aestronglyMeasurable bound, ?_⟩
  have major := MeasureTheory.norm_integral_le_of_norm_le (kernel.norm.const_mul C)
    (f := fun z => stressDefect L u i j z * K z) (by
      filter_upwards [bound] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  simpa only [Real.norm_eq_abs, MeasureTheory.integral_const_mul] using major

/-- Each native Euclidean datum satisfies the required weighted velocity bound. -/
theorem datum_decay (a : Datum d) : ∃ A ≥ (0 : ℝ), ∀ y, (1+‖y‖)^(d+1) * ‖a.value y‖ ≤ A := by
  let A := 2^(d+1) * (Finset.Iic (d+1, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) a.value
  have h (y : Space d) : (1+‖y‖)^(d+1) * ‖a.value y‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d+1,0)) le_rfl le_rfl a.value y)
  exact ⟨A, (show 0 ≤ (1+‖(0 : Space d)‖)^(d+1) * ‖a.value 0‖ by positivity).trans (h 0), h⟩

end
end PriorityBase.LatticeStress
