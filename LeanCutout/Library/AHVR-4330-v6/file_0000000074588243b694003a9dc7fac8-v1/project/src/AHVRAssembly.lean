import AHVRCharacter
import AHVRDiagonal
import AHVRHadamard
import AHVRPrincipal
import AHVRReverse
import AHVRUniqueness

/-! The same zero ordinates control all heights and all positive widths. -/
noncomputable section

namespace AHVR

variable {N : ℕ} [NeZero N]

def characterResponse (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  deriv (Character.completion χ) s / Character.completion χ s

/-- A character-specific arithmetic identity with its convergence assertion. -/
def PoissonIdentity {ι : Type*} (χ : DirichletCharacter ℂ N) (γ : ι → ℝ) : Prop :=
  ∀ (τ a : ℝ), 0 < a →
    HasSum (fun i => a / ((τ - γ i) ^ 2 + a ^ 2)) (characterResponse χ (chart a τ)).re

theorem spectrum_summable_of_poisson {ι : Type*} {χ : DirichletCharacter ℂ N}
    {γ : ι → ℝ} (h : PoissonIdentity χ γ) :
    Summable fun i => (1 : ℝ) / (1 + (γ i) ^ 2) := by
  simpa only [zero_sub, neg_sq, one_pow, add_comm (1 : ℝ)] using
    (h 0 1 zero_lt_one).summable

theorem characterResponse_eq_trace {ι : Type*} {χ : DirichletCharacter ℂ N}
    {γ : ι → ℝ} (h : PoissonIdentity χ γ) (τ a : ℝ) (ha : 0 < a) :
    (characterResponse χ (chart a τ)).re = a * resolventTrace γ τ a := by
  rw [← (h τ a ha).tsum_eq, resolventTrace, ← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [resolventWeight, sub_sq_comm (γ i) τ]
  ring

theorem amplitude_resolvent_ode_of_poisson {ι : Type*} {χ : DirichletCharacter ℂ N}
    {γ : ι → ℝ} (h : PoissonIdentity χ γ) (τ a : ℝ) (ha : 0 < a) :
    HasDerivAt (Character.amplitude χ τ)
      (2 * a * resolventTrace γ τ a * Character.amplitude χ τ a) a := by
  have hd := Character.amplitude_hasDerivAt χ τ ha
  change HasDerivAt (Character.amplitude χ τ)
    (2 * (characterResponse χ (chart a τ)).re * Character.amplitude χ τ a) a at hd
  rw [characterResponse_eq_trace h τ a ha, ← mul_assoc (2 : ℝ) a] at hd
  exact hd

/-- The inverse-square bound follows at the reference point of the same Poisson identity. -/
theorem amplitude_eq_product_of_poisson {ι : Type*} {χ : DirichletCharacter ℂ N}
    {γ : ι → ℝ} (h : PoissonIdentity χ γ) (τ a : ℝ) (ha : 0 < a) :
    Character.amplitude χ τ a = diagonalProduct γ τ a := by
  have hγ := spectrum_summable_of_poisson h
  refine eq_of_normalized_scalar_ode (f := Character.amplitude χ τ) (g := diagonalProduct γ τ)
    (response := fun t => 2 * t * resolventTrace γ τ t) ?_ ?_ ?_ ?_ ?_ a ha
  · intro t ht
    exact amplitude_resolvent_ode_of_poisson h τ t ht
  · intro t ht
    simpa only [mul_comm (diagonalProduct γ τ t)] using diagonalProduct_hasDerivAt hγ τ ht
  · exact fun t ht => (diagonalProduct_pos hγ τ ht).ne'
  · exact Character.amplitude_one χ τ
  · exact diagonalProduct_one γ τ

theorem principal_poisson_identity :
    PoissonIdentity (1 : DirichletCharacter ℂ 1) xiOrdinate := by
  classical
  intro τ a ha
  have eqXi : Character.completion (1 : DirichletCharacter ℂ 1) =
      OverflowResidueRH.entireRiemannXi := by
    funext z
    simp [Character.completion]
  simpa only [characterResponse, eqXi, OverflowResidueRH.logDerivativeResponse] using
    xi_poisson_allOccurrences τ a ha

/-- A normalized determinant for the primitive principal character, with the actual
Riemann xi zero occurrences and no extra arithmetic input. -/
theorem principal_amplitude_eq_resolvent_product (τ a : ℝ) (ha : 0 < a) :
    Character.amplitude (1 : DirichletCharacter ℂ 1) τ a = diagonalProduct xiOrdinate τ a :=
  amplitude_eq_product_of_poisson principal_poisson_identity τ a ha

theorem principal_amplitude_resolvent_ode (τ a : ℝ) (ha : 0 < a) :
    HasDerivAt (Character.amplitude (1 : DirichletCharacter ℂ 1) τ)
      (2 * a * resolventTrace xiOrdinate τ a *
        Character.amplitude (1 : DirichletCharacter ℂ 1) τ a) a :=
  amplitude_resolvent_ode_of_poisson principal_poisson_identity τ a ha

end AHVR

namespace AHVR

/-- Existence of a normalized diagonal product for the primitive principal character. -/
theorem principal_diagonal_law : CharacterDiagonalLaw (1 : DirichletCharacter ℂ 1) :=
  ⟨_, xiOrdinate, spectrum_summable_of_poisson principal_poisson_identity,
    principal_amplitude_eq_resolvent_product⟩

/-- The differential law in the canonical orthonormal basis of the actual
occurrence space. The inner sum converges by the diagonal column theorem. -/
theorem amplitude_hilbertSchmidt_ode_of_poisson {N : ℕ} [NeZero N]
    {ι : Type*} [DecidableEq ι] {χ : DirichletCharacter ℂ N} {γ : ι → ℝ}
    (h : PoissonIdentity χ γ) (τ a : ℝ) (ha : 0 < a) :
    HasDerivAt (Character.amplitude χ τ)
      (2 * a * (∑' i, ‖diagonalResolvent γ τ ha (lp.single 2 i 1)‖ ^ 2) *
        Character.amplitude χ τ a) a := by
  rw [(diagonalResolvent_columns_hasSum (spectrum_summable_of_poisson h) τ ha).tsum_eq]
  exact amplitude_resolvent_ode_of_poisson h τ a ha

open scoped Classical in
theorem principal_hilbertSchmidt_ode (τ a : ℝ) (ha : 0 < a) :
    HasDerivAt (Character.amplitude (1 : DirichletCharacter ℂ 1) τ)
      (2 * a * (∑' i, ‖diagonalResolvent xiOrdinate τ ha (lp.single 2 i 1)‖ ^ 2) *
        Character.amplitude (1 : DirichletCharacter ℂ 1) τ a) a :=
  amplitude_hilbertSchmidt_ode_of_poisson principal_poisson_identity τ a ha

end AHVR
