import TheEndOfRH.GL2ScaledFailures.main
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Routes

/-! Native arithmetic specialization using the project definition of the
squared Hecke modulus. It does not require the degree-15 twists to define T. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.LitSym
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]

def goodThrough (F : CuspEigen K) (N : ℕ) : Finset (PrimePlace K) :=
  (finite_good F N).toFinset

@[simp] theorem mem_goodThrough (F : CuspEigen K) (N : ℕ) (v : PrimePlace K) :
    v ∈ goodThrough F N ↔ v ∉ F.bad ∧ q v ≤ N := by
  simp [goodThrough]

def nativeT (F : CuspEigen K) : ℝ → ℝ :=
  bandMass (goodThrough F) (fun v => q v) (fun v => ‖eigenvalue F v‖^2)

theorem native_empty_of_hecke (F : CuspEigen K)
    (h : ∀ v : PrimePlace K, v ∉ F.bad → ‖eigenvalue F v‖ ≤ 2) :
    ∀ᶠ U : ℝ in atTop, nativeT F U = 0 := by
  unfold nativeT
  apply band_eventually_empty _ _ _ 4
  intro n v hv
  have he := h v ((mem_goodThrough F n v).mp hv).1
  rw [sq]
  exact (mul_self_le_mul_self (norm_nonneg _) he).trans (by norm_num)

/-- A specialization of the trace majorant to the actual good coefficients. -/
theorem native_majorant (F : CuspEigen K) (v : PrimePlace K) :
    |Majorant.T (‖eigenvalue F v‖^2)| ≤ Majorant.P (‖eigenvalue F v‖^2) :=
  Majorant.abs_T_le_P (sq_nonneg _)

/-- The extra omissions affect the twist coefficients only. The target
continues to use F.bad. The first coefficient equality is required
outside the fixed omissions, and both norm functions are identified. -/
structure NativeEuler (F : CuspEigen K) (I X Y : Type*) [Monoid X] [Group Y] where
  core : EulerData I (PrimePlace K) X Y
  continuation : core.Continuation
  omittedPrimes : Finset (PrimePlace K)
  includesBad : ∀ v, v ∈ F.bad → v ∈ omittedPrimes
  primeIndex : PrimePlace K → I
  injective : Function.Injective primeIndex
  normPrime : ∀ v, core.idealNorm (primeIndex v) = q v
  normMod : ∀ v, core.modNorm v = q v
  away : ∀ v, core.allowed v → v ∉ omittedPrimes
  first : ∀ v, v ∉ omittedPrimes →
    core.coeff (primeIndex v) = (Majorant.T (‖eigenvalue F v‖^2) : ℂ)

namespace NativeEuler

variable {F : CuspEigen K} {I X Y : Type*} [Monoid X] [Group Y]

def twists (P : NativeEuler F I X Y) : Twists (PrimePlace K) X :=
  P.core.data P.continuation

theorem modulus (P : NativeEuler F I X Y) (R : ℝ) (v : PrimePlace K) :
    P.twists.atMod R v ↔
      P.core.allowed v ∧ Real.exp R < (q v : ℝ) ∧ (q v : ℝ) ≤ 2 * Real.exp R := by
  simp only [Twists.atMod, twists, EulerData.data, P.normMod]

theorem coeff_bound (P : NativeEuler F I X Y) (v : PrimePlace K)
    (hv : v ∉ P.omittedPrimes) :
    ‖P.core.coeff (P.primeIndex v)‖ ≤ Majorant.P (‖eigenvalue F v‖^2) := by
  rw [P.first v hv, Complex.norm_real, Real.norm_eq_abs]
  exact native_majorant F v

theorem progression (P : NativeEuler F I X Y) {v : PrimePlace K} {x : X}
    {J : ℕ} {R : ℝ} (hR : 2 * (J : ℝ) ≤ R) (hx : x ∈ P.twists.generators v R) :
    (∀ j ∈ powers J, P.core.star v (x^j)) ∧
      ∀ j ∈ powers J, ∀ k ∈ powers J,
        (P.core.residue v (x^j))^2 = (P.core.residue v (x^k))^2 → j = k :=
  P.core.valid_powers P.continuation v x
    (P.core.generator_order P.continuation (l := v) (x := x) (R := R) (J := J) hR hx)

end NativeEuler

end R07GL2.Scaled.R12
end
