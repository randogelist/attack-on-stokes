import PriorityBase.PressureLocalization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Classical derivatives of the normalized Newtonian potential away from
the source, in Euclidean dimension at least three. -/
namespace PriorityBase.NewtonianPressure
open PriorityBase.PressureLocalization
open scoped Topology
noncomputable section

private def line {d : ℕ} (z : Space d) (k : Fin d) (t : ℝ) : Space d :=
  z + t • EuclideanSpace.single k 1

private theorem line_zero {d : ℕ} (z : Space d) (k : Fin d) : line z k 0 = z := by
  simp [line]

private theorem line_deriv {d : ℕ} (z : Space d) (k : Fin d) :
    HasDerivAt (line z k) (EuclideanSpace.single k 1) 0 := by
  unfold line
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single k (1:ℝ))).const_add z

private theorem coord_deriv {d : ℕ} (z : Space d) (i k : Fin d) :
    HasDerivAt (fun t => line z k t i) (delta i k) 0 := by
  convert! (show HasDerivAt ((fun x : Space d => x i) ∘ line z k) ((EuclideanSpace.single k 1 : Space d) i) 0 from
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (line_deriv z k)) using 1
  simp [delta, PiLp.single_apply]

private theorem norm_deriv {d : ℕ} {z : Space d} (hz : z ≠ 0) (k : Fin d) :
    HasDerivAt (fun t => ‖line z k t‖) (z k / ‖z‖) 0 := by
  have hn := (line_deriv z k).norm_sq
  have h := hn.sqrt (by simp [line_zero, hz])
  simpa [line_zero, EuclideanSpace.inner_single_right, Real.sqrt_sq (norm_nonneg _),
    hz, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h

private def inversePower {d : ℕ} (m : ℕ) (z : Space d) : ℝ := (‖z‖ ^ m)⁻¹

private theorem inversePower_deriv {d : ℕ} {z : Space d} (hz : z ≠ 0) (m : ℕ) (k : Fin d) :
    HasDerivAt (fun t => inversePower m (line z k t))
      (-(m : ℝ) * z k * inversePower (m+2) z) 0 := by
  cases m with
  | zero => simpa [inversePower] using (hasDerivAt_const (0:ℝ) (1:ℝ))
  | succ n =>
    have h := ((norm_deriv hz k).pow (n+1)).inv (by simp [line_zero,hz])
    apply h.congr_deriv
    dsimp only [inversePower, Pi.pow_apply]
    rw [line_zero]
    push_cast
    simp only [pow_succ]
    field_simp [norm_ne_zero_iff.mpr hz]

/-- Fundamental solution of the negative Laplacian in dimension n+3. -/
def potential {n : ℕ} (z : Space (n+3)) : ℝ :=
  inversePower (n+1) z / (((n+1 : ℕ) : ℝ) * surfaceArea (n+3))

def gradientComponent {d : ℕ} (i : Fin d) (z : Space d) : ℝ :=
  -z i * inversePower d z / surfaceArea d

def hessianComponent {d : ℕ} (i j : Fin d) (z : Space d) : ℝ :=
  ((d : ℝ) * z i * z j * inversePower (d+2) z - delta i j * inversePower d z) /
    surfaceArea d

/-- Coordinate derivative, defined on actual scalar fields. -/
def coordinatePartial {d : ℕ} (i : Fin d) (f : Space d → ℝ) (z : Space d) : ℝ :=
  deriv (fun t => f (line z i t)) 0

theorem partial_potential {n : ℕ} {z : Space (n+3)} (hz : z ≠ 0) (i : Fin (n+3)) :
    coordinatePartial i potential z = gradientComponent i z := by
  unfold coordinatePartial potential
  rw [((inversePower_deriv hz (n+1) i).div_const _).deriv]
  unfold gradientComponent
  have h : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [h]

theorem partial_gradient {d : ℕ} {z : Space d} (hz : z ≠ 0) (i j : Fin d) :
    coordinatePartial j (gradientComponent i) z = hessianComponent i j z := by
  unfold coordinatePartial gradientComponent
  have dg := (((coord_deriv z i j).neg.mul (inversePower_deriv hz d j)).div_const (surfaceArea d)).deriv
  simp only [Pi.mul_apply, Pi.neg_apply] at dg
  rw [dg]
  simp only [line_zero, hessianComponent]
  ring

theorem partial_hessian {n : ℕ} {z : Space (n+1)} (hz : z ≠ 0) (i j k : Fin (n+1)) :
    coordinatePartial k (hessianComponent i j) z = scaledKernel i j k z / surfaceArea (n+1) := by
  unfold coordinatePartial hessianComponent
  have h₁ := ((((coord_deriv z i k).const_mul ((n+1 : ℕ) : ℝ)).mul
    (coord_deriv z j k)).mul (inversePower_deriv hz ((n+1)+2) k))
  have h₂ := (inversePower_deriv hz (n+1) k).const_mul (delta i j)
  have dd := ((h₁.sub h₂).div_const (surfaceArea (n+1))).deriv
  simp only [Pi.sub_apply, Pi.mul_apply] at dd
  rw [dd]
  congr 1
  simp only [line_zero, scaledKernel, direction, inversePower]
  push_cast
  simp only [pow_succ]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring

private theorem partial_congr_away {d : ℕ} {f g : Space d → ℝ}
    (h : ∀ x ≠ 0, f x = g x) {z : Space d} (hz : z ≠ 0) (k : Fin d) :
    coordinatePartial k f z = coordinatePartial k g z := by
  have continuous := (line_deriv z k).continuousAt
  have away : ∀ᶠ t : ℝ in 𝓝 0, line z k t ≠ 0 :=
    continuous.eventually (isOpen_ne.mem_nhds (by simpa [line_zero] using hz))
  have eq : (fun t => f (line z k t)) =ᶠ[𝓝 0] (fun t => g (line z k t)) :=
    away.mono (fun t ht => h _ ht)
  exact eq.deriv_eq

/-- On punctured Euclidean space, the exact kernel is the third coordinate
derivative of the Newtonian potential for the negative Laplacian. -/
theorem third_partial_potential {n : ℕ} {z : Space (n+3)} (hz : z ≠ 0)
    (i j k : Fin (n+3)) :
    coordinatePartial k (coordinatePartial j (coordinatePartial i potential)) z =
      scaledKernel i j k z / surfaceArea (n+3) := by
  calc
    _ = coordinatePartial k (hessianComponent i j) z :=
      partial_congr_away (fun y hy => (partial_congr_away (fun _ hx => partial_potential hx i) hy j).trans
        (partial_gradient hy i j)) hz k
    _ = _ := partial_hessian hz i j k

end
end PriorityBase.NewtonianPressure
