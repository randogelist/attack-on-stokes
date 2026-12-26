import EmporerAllDimensions.Spine.ScalarBridge
import EmporerAllDimensions.Spine.SchwartzWindows

/-!
Localized scalar Fourier analysis. The data below specify only a local
chart, ordinary torus coefficients and bounds. No global Fourier inversion
or inverse operator on sequence space occurs among the inputs.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.WindowFourier

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open UnitAddTorus SchwartzSplit SchwartzSeries SchwartzWindows DomainReduction
open scoped BigOperators

attribute [local instance] rapidTopology RapidRows.rapidGroup
variable {d : ℕ}

def outer (d : ℕ) : ContDiffBump (0 : V d) :=
  ⟨(d : ℝ) + 2, (d : ℝ) + 3, by positivity, by linarith⟩

def phase (y : V d) : UnitAddTorus (Fin d) :=
  BX03.torusPoint (fun i => y i / (4 * ((d : ℝ) + 3)))

theorem outer_piece (k : Lattice d) (f : Scalar d) (y : V d) :
    outer d y * piece k f y = piece k f y := by
  by_cases h : (d : ℝ) + 2 ≤ ‖y‖
  · rw [piece_vanishes k f h, mul_zero]
  · have he : outer d y = 1 := (outer d).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_ge h)
    rw [he, one_mul]

/-- One compact Fourier chart for each translated piece, with the estimates
needed to analyze and synthesize the real and imaginary parts separately. -/
structure Data (d : ℕ) where
  address : (Lattice d × Lattice d) ≃ ℕ
  chart : Lattice d → Scalar d → C(UnitAddTorus (Fin d), ℂ)
  local_eq : ∀ k f (y : V d), ‖y‖ < (d : ℝ) + 3 → (chart k f (phase y)).re = piece k f y
  re : ℕ → Scalar d →ₗ[ℝ] ℝ
  im : ℕ → Scalar d →ₗ[ℝ] ℝ
  re_eq : ∀ k l f, re (address (k,l)) f = (mFourierCoeff (chart k f) l).re
  im_eq : ∀ k l f, im (address (k,l)) f = (mFourierCoeff (chart k f) l).im
  cosAtom : ℕ → Scalar d
  sinAtom : ℕ → Scalar d
  cos_eq : ∀ k l x, cosAtom (address (k,l)) x =
    outer d (x - shift k) * (mFourier l (phase (x - shift k))).re
  sin_eq : ∀ k l x, sinAtom (address (k,l)) x =
    outer d (x - shift k) * (mFourier l (phase (x - shift k))).im
  re_rapid : Rapid re
  im_rapid : Rapid im
  cos_growth : Polynomial cosAtom
  sin_growth : Polynomial sinAtom

namespace Data
variable (D : Data d)

private theorem component_sum (a : ℕ → Scalar d →ₗ[ℝ] ℝ) (ha : Rapid a)
    (f : Scalar d) (k : Lattice d) :
    Summable (fun l : Lattice d => ‖a (D.address (k,l)) f‖) := by
  have h : Summable (fun n => ‖a n f‖) := by
    obtain ⟨_,_,hh⟩ := coefficient_bound a ha 0
    simpa [rapidWeight] using (hh f).1
  have hi : Function.Injective (fun l : Lattice d => D.address (k,l)) :=
    fun _ _ he => congrArg Prod.snd (D.address.injective he)
  exact h.comp_injective hi

theorem coefficient_sum (f : Scalar d) (k : Lattice d) :
    Summable (mFourierCoeff (D.chart k f)) := by
  refine Summable.of_norm_bounded
    ((D.component_sum D.re D.re_rapid f k).add (D.component_sum D.im D.im_rapid f k)) ?_
  intro l
  simp only [Pi.add_apply, D.re_eq, D.im_eq, Real.norm_eq_abs]
  exact Complex.norm_le_abs_re_add_abs_im _

private def contribution (f : Scalar d) (x : V d) (n : ℕ) :=
  D.re n f * D.cosAtom n x - D.im n f * D.sinAtom n x

private theorem piece_sum (f : Scalar d) (x : V d) (k : Lattice d) :
    HasSum (fun l : Lattice d => D.contribution f x (D.address (k,l)))
      (piece k f (x - shift k)) := by
  let y := x - shift k
  have hh : outer d y * (D.chart k f (phase y)).re = piece k f y := by
    by_cases h : ‖y‖ < (d : ℝ) + 3
    · rw [D.local_eq k f y h, outer_piece]
    · have he : outer d y = 0 := (outer d).zero_of_le_dist (by
        rw [dist_zero_right]; exact le_of_not_gt h)
      rw [he, zero_mul, piece_vanishes k f (show (d : ℝ) + 2 ≤ ‖y‖ by linarith)]
  have hs := hasSum_mFourier_series_apply_of_summable (D.coefficient_sum f k) (phase y)
  have ht := (Complex.reCLM.hasSum hs).mul_left (outer d y)
  change HasSum (fun l => outer d y *
    (mFourierCoeff (D.chart k f) l * mFourier l (phase y)).re)
    (outer d y * (D.chart k f (phase y)).re) at ht
  rw [hh] at ht
  apply ht.congr_fun
  intro l
  rw [contribution, D.re_eq, D.im_eq, D.cos_eq, D.sin_eq, Complex.mul_re]
  unfold y
  ring

def A : Scalar d →L[ℝ] rapidSpace × rapidSpace :=
  (analyze D.re D.re_rapid).prod (analyze D.im D.im_rapid)

def B : (rapidSpace × rapidSpace) →L[ℝ] Scalar d :=
  (synth D.cosAtom D.cos_growth).coprod (-(synth D.sinAtom D.sin_growth))

theorem recover (f : Scalar d) : D.B (D.A f) = f := by
  apply DFunLike.ext
  intro x
  have h1 := (value_summable D.cosAtom D.cos_growth (analyze D.re D.re_rapid f) x).hasSum
  have h2 := (value_summable D.sinAtom D.sin_growth (analyze D.im D.im_rapid f) x).hasSum
  have ht : HasSum (D.contribution f x) (D.B (D.A f) x) := by
    have hu := h1.sub h2
    rw [sub_eq_add_neg] at hu
    exact hu
  have he := D.address.hasSum_iff.mpr ht
  exact (he.prod_fiberwise (g := fun k => piece k f (x - shift k))
    (D.piece_sum f x)).unique (piece_reconstruct f x)

include D in
theorem scalar [NeZero d] : ScalarRapid d := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ rapidSpace).symm.trans (RapidProduct.equiv 2)
  apply (ScalarBridge.scalar_iff_retract d).mpr
  refine ⟨e.toContinuousLinearMap.comp D.A, D.B.comp e.symm.toContinuousLinearMap, ?_⟩
  intro f
  change D.B (e.symm (e (D.A f))) = f
  rw [e.symm_apply_apply, D.recover]

end Data
end EmporerAllDimensions.WindowFourier
end
