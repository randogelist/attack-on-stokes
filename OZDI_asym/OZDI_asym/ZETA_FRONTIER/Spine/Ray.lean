import OZDI_asym.FixedOrderZero.Leading
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.Pi
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Realizing the odd ray inside the complex variable

Equality of germs means agreement throughout some right half-plane.
The odd ray detects a nonzero polynomial in the argument and the jets
by the mixed-order leading-term theorem.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.ZetaFrontier

open Filter

abbrev rightFilter : Filter ℂ := Filter.comap Complex.re atTop
abbrev RightGerm := Germ rightFilter ℂ

def toGerm : (ℂ → ℂ) →+* RightGerm := Germ.coeRingHom rightFilter

def values (s : ℂ) (i : Index) : ℂ :=
  iteratedDeriv i.2 riemannZeta (s + 2 * (i.1 : ℂ))

def jets (i : Index) : RightGerm := toGerm (fun s => values s i)

def ray (r : ℕ) : ℂ := 2 * (r : ℂ) + 3

theorem values_ray (r : ℕ) : values (ray r) = shiftedJet r := by
  funext i
  have he : ray r + 2 * (i.1 : ℂ) = 2 * ((i.1 + r : ℕ) : ℂ) + 3 := by
    rw [ray, Nat.cast_add]
    ring
  change iteratedDeriv i.2 riemannZeta (ray r + 2 * (i.1 : ℂ)) =
    iteratedDeriv i.2 riemannZeta (2 * ((i.1 + r : ℕ) : ℂ) + 3)
  rw [he]

theorem ray_tendsto : Tendsto ray atTop rightFilter := by
  apply tendsto_comap_iff.mpr
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N, fun r hr => ?_⟩
  have hNr : (N : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
  simp only [Function.comp_apply, ray, Complex.add_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero]
  linarith [Nat.cast_nonneg (α := ℝ) r]

def atPoint (s : ℂ) : Polynomial Test →+* ℂ :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval (values s) : Test →ₐ[ℂ] ℂ).toRingHom s

def outerEval : Polynomial Test →+* RightGerm :=
  toGerm.comp (RingHom.pi (f := fun _ : ℂ => ℂ) atPoint)

private def affine : Polynomial Test :=
  Polynomial.C (2 : Test) * Polynomial.X + Polynomial.C 3

private theorem affine_ne {Q : Polynomial Test} (hQ : Q ≠ 0) : Q.comp affine ≠ 0 := by
  intro hz
  rcases Polynomial.comp_eq_zero_iff.mp hz with h | ⟨_, h⟩
  · exact hQ h
  · have hc := congrArg (fun p : Polynomial Test => MvPolynomial.constantCoeff (p.coeff 1)) h
    norm_num [affine, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hc
    rw [map_ofNat] at hc
    norm_num at hc

private theorem on_ray (Q : Polynomial Test) (r : ℕ) :
    atPoint (ray r) Q = FixedOrderZero.specialize (Q.comp affine) r := by
  change Polynomial.eval₂ (MvPolynomial.aeval (values (ray r)) : Test →ₐ[ℂ] ℂ).toRingHom
    (ray r) Q = _
  rw [values_ray]
  simp only [FixedOrderZero.specialize, affine, Polynomial.eval₂_comp, Polynomial.eval₂_add,
    Polynomial.eval₂_mul_X, map_ofNat, Polynomial.eval₂_ofNat, ray]

theorem outerEval_ne {Q : Polynomial Test} (hQ : Q ≠ 0) : outerEval Q ≠ 0 := by
  intro he
  change (↑(fun s => atPoint s Q) : RightGerm) = (↑(0 : ℂ → ℂ) : RightGerm) at he
  have hz : (fun s => atPoint s Q) =ᶠ[rightFilter] (0 : ℂ → ℂ) := Germ.coe_eq.mp he
  obtain ⟨r, hr, hn⟩ := ((ray_tendsto.eventually hz).and
    (FixedOrderZero.specialize_eventually_ne (affine_ne hQ))).exists
  apply hn
  rw [← on_ray]
  exact hr

end Secondgen.Admission.OZDIAsym.ZetaFrontier

end
