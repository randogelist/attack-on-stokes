import PreLean.Spine.Admission.PArithmetic
import PreLean.Spine.Admission.PMoments
import PreLean.Spine.Admission.PGram
import PreLean.Spine.Admission.PBell
import PreLean.Spine.Admission.PDerivative
import PreLean.Spine.Admission.PResolvent
import PreLean.Spine.Admission.PVariation
import PreLean.Foundations.A1EulerHomogeneous
import PreLean.Foundations.A6AtomicStieltjes
import PreLean.Foundations.A8HeatResolvent
import Mathlib.Data.Complex.BigOperators

/-!
# Arithmetic directions for the differential P-functional

The shifted jets detect every nonzero finite gradient. The converse question,
whether a relation at the base point persists along these directions, is a
separate hypothesis and is never inferred from evaluation at one point.
-/
noncomputable section

namespace Secondgen.Admission
open Secondgen.Foundations MeasureTheory

/-- A1 evaluated at the zeta coordinates in a finite chart. -/
theorem radial_homogeneous (I : Finset Index) (q : MvPolynomial (↥I) ℚ)
    (d : ℕ) (hq : q.IsHomogeneous d) :
    PFunctional I (MvPolynomial.rename (fun i : I => (i : Index)) q) zetaJet =
      d • evalP (MvPolynomial.rename (fun i : I => (i : Index)) q) := by
  let e : I → Index := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  change (∑ i ∈ I, gradient (MvPolynomial.rename e q) i * zetaJet i) =
    d • evalP (MvPolynomial.rename e q)
  rw [Finset.sum_subtype I (p := fun i => i ∈ I) (fun _ => Iff.rfl)]
  have hid := congrArg (fun u => evalP (MvPolynomial.rename e u)) (A1.euler_homogeneous q d hq)
  simp only [map_sum, map_nsmul, map_mul, MvPolynomial.rename_X] at hid
  refine Eq.trans (Finset.sum_congr rfl ?_) hid
  intro i _
  change evalP (MvPolynomial.pderiv (e i) (MvPolynomial.rename e q)) * zetaJet (e i) = _
  rw [MvPolynomial.pderiv_rename he, mul_comm]
  simp only [evalP, MvPolynomial.aeval_X]

/-- Recover both parts of the complex gradient from any infinite set of Dirichlet indices. -/
theorem gradient_of_beta_zero_on (I : Finset Index) (p : Poly) (U : Set ℕ) (hU : U.Infinite)
    (h : ∀ n : ℕ, n + 1 ∈ U → beta I p n = 0) :
    ∀ i ∈ I, gradient p i = 0 := by
  have hrow (n : ℕ) (hn : n + 1 ∈ U) :
      (∑ i ∈ I, gradient p i * (GP.feature i.1 i.2 n : ℂ)) = 0 := by
    have he : (GP.weight n : ℂ) *
        (∑ i ∈ I, gradient p i * (GP.feature i.1 i.2 n : ℂ)) = beta I p n := by
      unfold beta
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Complex.ofReal_mul, mul_left_comm]
    exact (mul_eq_zero.mp (he.trans (h n hn))).resolve_left
      (Complex.ofReal_ne_zero.mpr (GP.weight_pos n).ne')
  have hr := gp_separation_on I (fun i => (gradient p i).re) U hU (fun n hn => by
    simpa only [Complex.re_sum, Complex.re_mul_ofReal, Complex.zero_re] using
      congrArg Complex.re (hrow n hn))
  have hi := gp_separation_on I (fun i => (gradient p i).im) U hU (fun n hn => by
    simpa only [Complex.im_sum, Complex.im_mul_ofReal, Complex.zero_im] using
      congrArg Complex.im (hrow n hn))
  exact fun i hmem => Complex.ext (hr i hmem) (hi i hmem)

theorem gradient_of_beta_zero (I : Finset Index) (p : Poly) (h : ∀ n, beta I p n = 0) :
    ∀ i ∈ I, gradient p i = 0 :=
  gradient_of_beta_zero_on I p Set.univ Set.infinite_univ (fun n _ => h n)

/-- A4 turns the shifts into moments, A7 recovers the atoms and A5 separates the features. -/
theorem shifted_vanishing_iff (I : Finset Index) (p : Poly) :
    (∀ r : ℕ, PFunctional I p (shiftedJet r) = 0) ↔ ∀ i ∈ I, gradient p i = 0 := by
  constructor
  · intro h
    apply gradient_of_beta_zero I p
    apply gp_moment_unique _ (beta_summable I p)
    intro r
    rw [← shifted_moment, h]
  · intro h r
    unfold PFunctional
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi, zero_mul]

theorem exists_detecting_shift (I : Finset Index) (p : Poly)
    (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ r : ℕ, PFunctional I p (shiftedJet r) ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := hg
  by_contra h
  apply hne
  refine (shifted_vanishing_iff I p).mp ?_ i hi
  intro r
  by_contra hne'
  exact h ⟨r, hne'⟩

/-- A nonzero supported gradient yields a shifted line with nonzero first derivative. -/
theorem exists_shift_with_nonzero_deriv {I : Finset Index} {p : Poly}
    (hp : SupportedOn I p) (hg : ∃ i ∈ I, gradient p i ≠ 0) :
    ∃ r : ℕ, deriv (fun t : ℂ =>
      MvPolynomial.aeval (fun i => zetaJet i + t * shiftedJet r i) p) 0 ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_detecting_shift I p hg
  exact ⟨r, ((pFunctional_hasDerivAt hp (shiftedJet r)).deriv).trans_ne hr⟩

/-- A6 packages the response sequence as an absolutely summable atomic transform. -/
def pAtoms (I : Finset Index) (p : Poly) : A6.AtomicData where
  weight := beta I p
  location := point
  location_nonneg n := (point_mem n).1
  location_le_one n := (point_mem n).2
  weight_summable := beta_summable I p

theorem pTransform_series (I : Finset Index) (p : Poly) (z : ℂ) (hz : ‖z‖ < 1) :
    A6.atomicTransform (pAtoms I p) z =
      ∑' r : ℕ, PFunctional I p (shiftedJet r) * z ^ r := by
  rw [A6.atomicTransform_eq_tsum _ _ hz]
  apply tsum_congr
  intro r
  exact congrArg (fun a : ℂ => a * z ^ r) (shifted_moment I p r).symm

/-- A8 realizes the same transform by a heat integral, with the negative ray convention. -/
theorem pTransform_heat (I : Finset Index) (p : Poly) (z : ℂ) (hz : ‖z‖ < 1) :
    A6.atomicTransform (pAtoms I p) z =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) *
        ∑' n, beta I p n * Complex.exp (-(-z * (t : ℂ)) * (point n : ℂ)) :=
  (A8.countable_heat_resolvent (beta I p) point (beta_summable I p) point_mem z hz).tsum_eq

end Secondgen.Admission
