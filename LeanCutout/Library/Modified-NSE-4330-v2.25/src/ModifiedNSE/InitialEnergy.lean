import ModifiedNSE.Periodic
import ModifiedNSE.KineticDerivative
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.Group.Quotient

/-! The kinetic energy on any retained Fourier ball is bounded by the
physical squared L² norm of the original periodic datum. -/

set_option autoImplicit false

namespace ModifiedNSE.InitialEnergy
noncomputable section
open MeasureTheory
open scoped BigOperators

variable {d : ℕ}

/-- Smoothness of the Euclidean lift gives continuity on the quotient torus. -/
theorem continuous_of_admissible {a : Physical.Field d} (ha : Periodic.Admissible a) :
    Continuous a := by
  let q : (Fin d → ℝ) → Periodic.Torus d := fun x i => (x i : AddCircle (1 : ℝ))
  have hcircle : IsOpenQuotientMap (fun s : ℝ => (s : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap (fun _ : Fin d => hcircle)
  apply hq.continuous_comp_iff.mp
  exact ha.1.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))

def component (a : Physical.Field d) (i : Fin d) (x : Periodic.Torus d) : ℂ :=
  (a x i : ℂ)

theorem component_memLp {a : Physical.Field d} (ha : Periodic.Admissible a) (i : Fin d) :
    MemLp (component a i) 2 volume := by
  have h : Continuous (component a i) :=
    Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_of_admissible ha))
  exact h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private abbrev fourierMeasure (n : ℕ) : Measure (Periodic.Torus n) :=
  Measure.pi (fun _ : Fin n => (AddCircle.haarAddCircle : Measure UnitAddCircle))

private theorem volume_eq_fourierMeasure (n : ℕ) :
    (volume : Measure (Periodic.Torus n)) = fourierMeasure n := by
  have hcircle : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa only [ENNReal.ofReal_one, one_smul] using
      (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  change Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle)) =
    Measure.pi (fun _ : Fin n => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  rw [hcircle]

set_option maxHeartbeats 800000 in
/-- Finite Bessel inequality from the scalar torus Parseval theorem. -/
theorem scalar_cutoff_le (f : Periodic.Torus d → ℂ) (hf : MemLp f 2 volume)
    (s : Finset (Mode d)) :
    ∑ k ∈ s, Complex.normSq (UnitAddTorus.mFourierCoeff f k) ≤ ∫ x, ‖f x‖ ^ 2 := by
  rw [volume_eq_fourierMeasure d] at hf ⊢
  let F : Lp ℂ 2 (fourierMeasure d) := hf.toLp f
  have hfun : (fun x => F x) =ᵐ[fourierMeasure d] f := hf.coeFn_toLp
  have hcoef (k : Mode d) :
      UnitAddTorus.mFourierCoeff (fun x => F x) k = UnitAddTorus.mFourierCoeff f k :=
    integral_congr_ae (μ := fourierMeasure d)
      (f := fun x => UnitAddTorus.mFourier (-k) x • F x)
      (g := fun x => UnitAddTorus.mFourier (-k) x • f x)
      (hfun.mono fun x hx => congrArg (fun z : ℂ => UnitAddTorus.mFourier (-k) x • z) hx)
  have hparseval : HasSum
      (fun k : Mode d => ‖UnitAddTorus.mFourierCoeff (fun x => F x) k‖ ^ 2)
      (∫ x, ‖F x‖ ^ 2 ∂fourierMeasure d) :=
    UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin d) F
  calc
    _ = ∑ k ∈ s, ‖UnitAddTorus.mFourierCoeff (fun x => F x) k‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hcoef k, Complex.normSq_eq_norm_sq]
    _ ≤ ∫ x, ‖F x‖ ^ 2 ∂fourierMeasure d :=
      sum_le_hasSum s (fun k _ => sq_nonneg _) hparseval
    _ = _ := integral_congr_ae (μ := fourierMeasure d)
      (hfun.fun_comp (fun z : ℂ => ‖z‖ ^ 2))

theorem kineticEnergy_coeff_le {a : Physical.Field d} (ha : Periodic.Admissible a) (N : ℕ) :
    kineticEnergy N (Physical.coeff a) ≤ ∫ x, ‖a x‖ ^ 2 := by
  have hsum : (∑ i : Fin d, ∫ x, ‖component a i x‖ ^ 2) = ∫ x, ‖a x‖ ^ 2 := by
    have hi (i : Fin d) : Integrable (fun x => ‖component a i x‖ ^ 2) volume :=
      (component_memLp ha i).integrable_norm_pow (p := 2) (by decide)
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      simp only [component, Complex.norm_real, EuclideanSpace.norm_sq_eq])
  calc
    kineticEnergy N (Physical.coeff a) =
        ∑ i : Fin d, ∑ k ∈ unitModes d N, Complex.normSq (Physical.coeff a k i) := by
            unfold kineticEnergy
            rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin d, ∫ x, ‖component a i x‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ =>
        scalar_cutoff_le (component a i) (component_memLp ha i) (unitModes d N))
    _ = _ := hsum

/-- For the projected ODE the initial coefficients are the retained physical coefficients. -/
theorem kineticEnergy_initial_le {ν : ℝ} {a : Physical.Field d} (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (N : ℕ) :
    kineticEnergy N (g.coeff N 0) ≤ ∫ x, ‖a x‖ ^ 2 := by
  rw [g.kineticEnergy_initial_eq N]
  exact kineticEnergy_coeff_le ha N

end
end ModifiedNSE.InitialEnergy
