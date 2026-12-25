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

/-- Threshold-level form of the standard FK comparison inequalities.
This is a literature interface, not a native construction of the measure. -/
def CX_FKComparison (c : ℝ → ℝ) : Prop :=
  ∀ q r : ℝ, 1 ≤ q → q ≤ r →
    c q ≤ c r ∧ c r ≤ r*c q / (q+(r-q)*c q)

theorem PCDQ_THRESHOLD_RANGE (B : OrderedBackend theta W)
    (d : ℕ) (q : ℝ) (hdq : Admissible d q) :
    p_c theta d q ∈ Icc 0 1 := by
  rw [← ORDERED_ROOT_IDENTIFICATION B d q hdq]
  unfold OrderedSolution
  have hb : BddBelow (range (volumeRoot W d q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact (volumeRoot_mem B d q hdq j).1
  exact ⟨le_ciInf (fun j => (volumeRoot_mem B d q hdq j).1),
    (ciInf_le hb 0).trans (volumeRoot_mem B d q hdq 0).2⟩

theorem PCDQ_COMPARISON_FORWARD (c : ℝ → ℝ)
    (hRange : ∀ q : ℝ, 1 ≤ q → c q ∈ Icc 0 1)
    (hCX : CX_FKComparison c) (q r : ℝ) (hq : 1 ≤ q) (hqr : q ≤ r) :
    0 ≤ c r - c q ∧ c r - c q ≤ (r-q)/4 := by
  have hr := hCX q r hq hqr
  have ha := hRange q hq
  have he : 0 ≤ r-q := sub_nonneg.mpr hqr
  have hbase : 1 ≤ q+(r-q)*c q := by
    linarith [mul_nonneg he ha.1]
  have hpos : 0 < q+(r-q)*c q := lt_of_lt_of_le zero_lt_one hbase
  have hsquare : 0 ≤ 1/4 - c q*(1-c q) := by
    nlinarith [sq_nonneg (c q - 1/2)]
  have hmul := mul_nonneg he hsquare
  have hprod := mul_nonneg (show 0 ≤ (r-q)/4 by linarith)
    (show 0 ≤ q+(r-q)*c q-1 by linarith)
  have he' : r*c q / (q+(r-q)*c q) ≤ c q+(r-q)/4 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith
  exact ⟨sub_nonneg.mpr hr.1, by linarith [hr.2.trans he']⟩

theorem PCDQ_COMPARISON_LIPSCHITZ (c : ℝ → ℝ)
    (hRange : ∀ q : ℝ, 1 ≤ q → c q ∈ Icc 0 1)
    (hCX : CX_FKComparison c) (q r : ℝ) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    |c q-c r| ≤ |q-r|/4 := by
  rcases le_total q r with h|h
  · have hh := PCDQ_COMPARISON_FORWARD c hRange hCX q r hq h
    rw [abs_of_nonpos (by linarith [hh.1] : c q-c r ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hh.2]
  · have hh := PCDQ_COMPARISON_FORWARD c hRange hCX r q hr h
    rw [abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh.2

theorem PCDQ_COMPARISON_CONTINUOUS (c : ℝ → ℝ)
    (hRange : ∀ q : ℝ, 1 ≤ q → c q ∈ Icc 0 1)
    (hCX : CX_FKComparison c) : ContinuousOn c (Ici 1) := by
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  refine ⟨ε,hε,?_⟩
  intro r hr hd
  rw [Real.dist_eq] at hd ⊢
  have h := PCDQ_COMPARISON_LIPSCHITZ c hRange hCX r q hr hq
  linarith

theorem PCDQ_RATIONAL_RESIDUAL_CX_CLOSURE (B : OrderedBackend theta W)
    (hV : VolumeAntitone W) (d : ℕ) (hd : 2 ≤ d)
    (hCX : CX_FKComparison (fun q => p_c theta d q))
    (P : CurvePolynomial) (hP : CurveNondegenerate P)
    (hResidual : ∀ q : ℚ, 1 ≤ (q : ℝ) →
      Tendsto (fun j => curveEval P q (volumeRoot W d q j)) atTop (𝓝 (0 : ℝ))) :
    AlgebraicCriticalCurve theta d := by
  have hc := PCDQ_COMPARISON_CONTINUOUS (fun q => p_c theta d q)
    (fun q hq => PCDQ_THRESHOLD_RANGE B d q ⟨hd,hq⟩) hCX
  exact PCDQ_RATIONAL_RESIDUAL_CLOSURE B hV d hd hc P hP hResidual

#print axioms PCDQ_COMPARISON_LIPSCHITZ
#print axioms PCDQ_RATIONAL_RESIDUAL_CX_CLOSURE

#print axioms PCDQ_CURVE_EVAL_CONTINUOUS
#print axioms PCDQ_RATIONAL_ZERO_EXTENSION
#print axioms PCDQ_INNER_RESIDUAL_LIMIT
#print axioms PCDQ_OUTER_RESIDUAL_LIMIT
#print axioms PCDQ_RATIONAL_RESIDUAL_CLOSURE
end IsingMatching
