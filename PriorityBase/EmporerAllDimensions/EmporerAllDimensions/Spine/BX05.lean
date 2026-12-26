import EmporerAllDimensions.Spine.BX04
import Spine.Bridges.D2_TORUS
import Mathlib.Tactic.FieldSimp

/-! Leray projection away from the zero frequency, a formula for the mixed
transport and an attachment of the periodic equation to physical paths. -/
set_option autoImplicit false
namespace EmporerAllDimensions.BX05
noncomputable section

open AttackOnStokes.Bridges.D2_TORUS
open Filter
open scoped BigOperators Topology ContDiff

variable {a b d : ℕ}

def dot (ξ : Fin d → ℝ) (v : Fin d → ℂ) : ℂ := ∑ j, (ξ j : ℂ) * v j
def rad (ξ : Fin d → ℝ) : ℝ := ∑ j, ξ j ^ 2

def longitudinal (ξ : Fin d → ℝ) (v : Fin d → ℂ) (j : Fin d) : ℂ :=
  (ξ j : ℂ) * (dot ξ v / (rad ξ : ℂ))

/-- The nonzero-frequency symbol. The periodic mean is removed separately. -/
def project (ξ : Fin d → ℝ) (v : Fin d → ℂ) (j : Fin d) : ℂ :=
  v j - longitudinal ξ v j

theorem dot_longitudinal (ξ : Fin d → ℝ) (v : Fin d → ℂ) (hr : 0 < rad ξ) :
    dot ξ (longitudinal ξ v) = dot ξ v := by
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  calc
    _ = (∑ j, (ξ j : ℂ) ^ 2) * (dot ξ v / (rad ξ : ℂ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [longitudinal, sq, mul_assoc]
    _ = (rad ξ : ℂ) * (dot ξ v / (rad ξ : ℂ)) := by simp [rad]
    _ = _ := by field_simp

theorem project_transverse (ξ : Fin d → ℝ) (v : Fin d → ℂ) (hr : 0 < rad ξ) :
    dot ξ (project ξ v) = 0 := by
  have h : dot ξ (project ξ v) = dot ξ v - dot ξ (longitudinal ξ v) := by
    simp only [dot, project, mul_sub, Finset.sum_sub_distrib]
  rw [h, dot_longitudinal ξ v hr, sub_self]

theorem project_fixed (ξ : Fin d → ℝ) (v : Fin d → ℂ) (hv : dot ξ v = 0) :
    project ξ v = v := by
  funext j
  simp [project, longitudinal, hv]

theorem project_idempotent (ξ : Fin d → ℝ) (v : Fin d → ℂ) (hr : 0 < rad ξ) :
    project ξ (project ξ v) = project ξ v :=
  project_fixed ξ _ (project_transverse ξ v hr)

/-- One factor of the power in (14) in physical frequency coordinates. -/
def step (ξ : Fin d → ℝ) (L : ℝ) (v : Fin d → ℂ) (j : Fin d) : ℂ :=
  v j - (ξ j : ℂ) * dot ξ v / (L : ℂ)

theorem step_split (ξ : Fin d → ℝ) (L : ℝ) (v : Fin d → ℂ) (hr : 0 < rad ξ)
    (hL : 0 < L) (c : ℂ) :
    step ξ L (fun j => project ξ v j + c * longitudinal ξ v j) =
      fun j => project ξ v j + c * ((1 - rad ξ / L : ℝ) : ℂ) * longitudinal ξ v j := by
  have he : dot ξ (fun j => project ξ v j + c * longitudinal ξ v j) = c * dot ξ v := by
    calc
      _ = dot ξ (project ξ v) + c * dot ξ (longitudinal ξ v) := by
        unfold dot
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [project_transverse ξ v hr, dot_longitudinal ξ v hr, zero_add]
  have hn := Complex.ofReal_ne_zero.mpr hr.ne'
  have hl := Complex.ofReal_ne_zero.mpr hL.ne'
  funext j
  unfold step
  rw [he]
  simp only [longitudinal, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
  field_simp
  <;> ring

theorem step_iterate (ξ : Fin d → ℝ) (L : ℝ) (v : Fin d → ℂ)
    (hr : 0 < rad ξ) (hL : 0 < L) (N : ℕ) :
    (step ξ L)^[N] v = fun j =>
      project ξ v j + (((1 - rad ξ / L) ^ N : ℝ) : ℂ) * longitudinal ξ v j := by
  induction N with
  | zero => funext j; simp [project]
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, step_split ξ L v hr hL, pow_succ, Complex.ofReal_mul]

/-- Pointwise convergence. Strong convergence in every weighted norm still
requires the cell transform and domination. -/
theorem step_limit (ξ : Fin d → ℝ) (L : ℝ) (v : Fin d → ℂ)
    (hr : 0 < rad ξ) (hL : rad ξ < L) :
    Tendsto (fun N : ℕ => (step ξ L)^[N] v) atTop (𝓝 (project ξ v)) := by
  have hp := hr.trans hL
  have hq : 0 ≤ 1 - rad ξ / L := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hL.le))
  have hq' : 1 - rad ξ / L < 1 := sub_lt_self _ (div_pos hr hp)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have hc := (Complex.continuous_ofReal.tendsto 0).comp ht
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [step_iterate ξ L v hr hp]
  simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero] using
    (hc.mul_const (longitudinal ξ v j)).const_add (project ξ v j)

def transport (A D : Coeff a b) : Coeff a b :=
  fun i k n => ∑ j, BX04.product (a := a) (b := b) (A j) (X (a := a) (b := b) j (D i)) k n

theorem transport_periodic (A D : Coeff a 0) (i : Fin a) (K : Lattice a) (r : Lattice 0) :
    transport A D i K r =
      ∑ j, ∑' k : Lattice a, A j k r * (((K - k) j : ℂ) * D i (K - k) r) := by
  unfold transport
  apply Finset.sum_congr rfl
  intro j _
  rw [BX04.product_periodic]
  exact tsum_congr fun k => by rw [X_periodic]

def rhs (ν : ℝ) (projA : Coeff a b → Coeff a b) (A : Coeff a b) : Coeff a b :=
  fun i k n => -(4 * (Real.pi : ℂ)^2 * ν) *
    (∑ j, X (a := a) (b := b) j (X (a := a) (b := b) j (A i)) k n) -
    (2 * (Real.pi : ℂ) * Complex.I) * projA (transport A A) i k n

open ModifiedNSE

/-- Equation (16) and the vanishing mean, with the native pressure and right derivative. -/
theorem periodic_evolution (P : Primes d) (ν : ℝ) (u : ℝ → physicalSpace d)
    (du : physicalSpace d) (p : Periodic.Pressure d) (t : ℝ) (ht : 0 ≤ t)
    (hdt : UniformDerivative u du t)
    (hp : ContDiff ℝ ∞ (fun x : Fin d → ℝ => p t (fun j => (x j : UnitAddCircle))))
    (heq : Periodic.EquationAt ν (fun s => (u s).val) p t) (i : Fin d) :
    P.primeConvolution (fourierLinearEquiv P (u t)).val 1 i = 0 ∧
    ∀ g : P.Index, g ≠ 1 →
      derivWithin (fun s => (fourierLinearEquiv P (u s)).val g i) (Set.Ici 0) t =
        -(4 * (Real.pi : ℂ)^2 * ν * (Primes.squaredRadius (P.valuation g) : ℂ)) *
          (fourierLinearEquiv P (u t)).val g i -
        (2 * (Real.pi : ℂ) * Complex.I) *
          lerayMode (P.valuation g) (P.primeConvolution (fourierLinearEquiv P (u t)).val g) i :=
  ⟨P.zero_convolution (physical_constrained (u t).property).2.2.2 i,
    fun g hg => signed_prime_evolution P ν u du p t ht hdt hp heq g hg i⟩

end
end EmporerAllDimensions.BX05
