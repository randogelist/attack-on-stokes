import Spine.PCDQOrderedConvergence
import Spine.PCDPhysical.PrimeLevelObstruction
import Spine.PCDPhysical.AlgebraicityResidual
import Mathlib.Topology.Algebra.Polynomial

/-! PreLean general two-scale residual receiver. Physical ordered convergence
and the threshold comparison law are explicit inputs. The arithmetic
residual remains an open hypothesis. -/
namespace IsingMatching
open Set Filter Topology
open scoped BigOperators

abbrev CurvePolynomial := Polynomial (Polynomial ℚ)

noncomputable def curveEval (P : CurvePolynomial) (q y : ℝ) : ℝ :=
  P.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) q) y

noncomputable def curveSpecialize (P : CurvePolynomial) (q : ℝ) : Polynomial ℝ :=
  P.map (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) q)

def CurveNondegenerate (P : CurvePolynomial) : Prop :=
  ∀ q : ℝ, 1 ≤ q → curveSpecialize P q ≠ 0

def AlgebraicCriticalCurve (theta : PercolationProbability) (d : ℕ) : Prop :=
  ∃ P : CurvePolynomial, P ≠ 0 ∧ CurveNondegenerate P ∧
    ∀ q : ℝ, 1 ≤ q → curveEval P q (p_c theta d q) = 0

theorem PCDQ_CURVE_EVAL_CONTINUOUS (P : CurvePolynomial) (c : ℝ → ℝ)
    (hc : ContinuousOn c (Ici 1)) :
    ContinuousOn (fun q => curveEval P q (c q)) (Ici 1) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa [curveEval, Polynomial.eval₂_add] using hP.add hQ
  | monomial n a =>
    have ha : ContinuousOn (fun q : ℝ => a.eval₂ (algebraMap ℚ ℝ) q) (Ici 1) :=
      (a.continuous_eval₂ (algebraMap ℚ ℝ)).continuousOn
    simpa [curveEval, Polynomial.eval₂_monomial] using ha.mul (hc.pow n)

theorem PCDQ_RATIONAL_CLOSURE (q : ℝ) (hq : 1 ≤ q) :
    q ∈ closure {x : ℝ | ∃ r : ℚ, 1 ≤ (r : ℝ) ∧ x = (r : ℝ)} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show q < q + ε by linarith)
  refine ⟨(r : ℝ), ⟨r, hq.trans hr1.le, rfl⟩, ?_⟩
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem PCDQ_RATIONAL_ZERO_EXTENSION (P : CurvePolynomial) (c : ℝ → ℝ)
    (hc : ContinuousOn c (Ici 1))
    (hr : ∀ q : ℚ, 1 ≤ (q : ℝ) → curveEval P q (c q) = 0) :
    ∀ q : ℝ, 1 ≤ q → curveEval P q (c q) = 0 := by
  let f : ℝ → ℝ := fun q => curveEval P q (c q)
  let A : Set ℝ := {x : ℝ | ∃ r : ℚ, 1 ≤ (r : ℝ) ∧ x = (r : ℝ)}
  have hclosed : IsClosed (Ici (1 : ℝ) ∩ f ⁻¹' ({0} : Set ℝ)) :=
    (PCDQ_CURVE_EVAL_CONTINUOUS P c hc).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_singleton
  have hs : A ⊆ Ici (1 : ℝ) ∩ f ⁻¹' ({0} : Set ℝ) := by
    rintro x ⟨r, hr1, rfl⟩
    exact ⟨hr1, by simpa [f] using hr r hr1⟩
  intro q hq
  have hm := closure_minimal hs hclosed (PCDQ_RATIONAL_CLOSURE q hq)
  simpa [f] using hm.2

variable {theta : PercolationProbability} {W : FiniteObservable}

theorem PCDQ_INNER_RESIDUAL_LIMIT (B : OrderedBackend theta W)
    (hV : VolumeAntitone W) (d : ℕ) (q : ℝ) (hdq : Admissible d q)
    (P : CurvePolynomial) (j : ℕ) :
    Tendsto (fun n => curveEval P q (orderedRoot W d q n j)) atTop
      (𝓝 (curveEval P q (volumeRoot W d q j))) := by
  have hc : Continuous (fun y : ℝ => curveEval P q y) :=
    P.continuous_eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) q)
  exact hc.continuousAt.tendsto.comp (DQ_VOLUME_TENDSTO B hV d q hdq j)

theorem PCDQ_OUTER_RESIDUAL_LIMIT (B : OrderedBackend theta W)
    (hV : VolumeAntitone W) (d : ℕ) (q : ℝ) (hdq : Admissible d q)
    (P : CurvePolynomial) :
    Tendsto (fun j => curveEval P q (volumeRoot W d q j)) atTop
      (𝓝 (curveEval P q (p_c theta d q))) := by
  have hc : Continuous (fun y : ℝ => curveEval P q y) :=
    P.continuous_eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) q)
  exact hc.continuousAt.tendsto.comp (PC_DQ_ORDERED_CONVERGENCE B hV d q hdq).2

/-- Rational ordered residual closure. The polynomial may be the product
of a finite nondegenerate library. Continuity of the physical threshold
is the interface for the literature comparison result. -/
theorem PCDQ_RATIONAL_RESIDUAL_CLOSURE (B : OrderedBackend theta W)
    (hV : VolumeAntitone W) (d : ℕ) (hd : 2 ≤ d)
    (hc : ContinuousOn (fun q => p_c theta d q) (Ici 1))
    (P : CurvePolynomial) (hP : CurveNondegenerate P)
    (hResidual : ∀ q : ℚ, 1 ≤ (q : ℝ) →
      Tendsto (fun j => curveEval P q (volumeRoot W d q j)) atTop (𝓝 (0 : ℝ))) :
    AlgebraicCriticalCurve theta d := by
  have hp0 : P ≠ 0 := by
    intro h
    exact hP 1 le_rfl (by simp [curveSpecialize, h])
  refine ⟨P, hp0, hP, PCDQ_RATIONAL_ZERO_EXTENSION P _ hc ?_⟩
  intro q hq
  have hdq : Admissible d (q : ℝ) := ⟨hd,hq⟩
  exact tendsto_nhds_unique (PCDQ_OUTER_RESIDUAL_LIMIT B hV d q hdq P) (hResidual q hq)

#print axioms PCDQ_CURVE_EVAL_CONTINUOUS
#print axioms PCDQ_RATIONAL_ZERO_EXTENSION
#print axioms PCDQ_INNER_RESIDUAL_LIMIT
#print axioms PCDQ_OUTER_RESIDUAL_LIMIT
#print axioms PCDQ_RATIONAL_RESIDUAL_CLOSURE
end IsingMatching
