import Spine.M02.CriticalFixedPoint

/-! R01--R03: the lifted strict-admission atlas.

The graph and smoothness predicates must be calibrated to actual NSE.
A reference need not solve NSE. Its center is the trace of the reference;
the correction is an arbitrary element of the critical data space.

No assumption asserts universal regularity. Approximate-reference
completeness is conditional on uniformly controlled response witnesses
near each already regular trajectory. -/

namespace AttackOnStokes
noncomputable section

variable {A X : Type*}
variable [AddCommGroup A]
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Algebraic linearization of the exact quadratic Duhamel graph. -/
def gghLinearized (Q : X →L[ℝ] (X →L[ℝ] X)) (v h : X) : X :=
  h - (Q v h + Q h v)

/-- A reference-centered response chart with the actual right inverse law.
A left inverse is an additional condition for approximation completeness,
not a restriction on the original sound admission atlas. -/
structure GGHReferenceChart (Q : X →L[ℝ] (X →L[ℝ] X))
    (trace : X → A) (smoothData : A → Prop) (smoothRef : X → Prop) where
  reference : X
  reference_smooth : smoothRef reference
  center_smooth : smoothData (trace reference)
  response : X →L[ℝ] X
  product : X →L[ℝ] (X →L[ℝ] X)
  beta : ℝ
  beta_nonneg : 0 ≤ beta
  right_inverse : ∀ e, gghLinearized Q reference (response e) = e
  product_calibration : ∀ x z, product x z = response (Q x z)
  product_bound : ∀ x z, ‖product x z‖ ≤ beta * ‖x‖ * ‖z‖

/-- Abstract graph-regular data. Native calibration is required before
identifying this predicate with ordinary NSE regularity. -/
def GGHGraphRegular (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X)
    (a : A) : Prop :=
  ∃ u : X, criticalDuhamelGraph Q u = heat a

/-- A representative retains the smooth center, response chart, and
critical correction rather than identifying all witnesses of one datum. -/
structure GGHRegularRepresentative (Q : X →L[ℝ] (X →L[ℝ] X))
    (heat : A → X) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop) where
  chart : GGHReferenceChart Q trace smoothData smoothRef
  correction : A
  admitted : StrictCriticalAdmission chart.beta
    ‖chart.response (heat (trace chart.reference + correction) -
      criticalDuhamelGraph Q chart.reference)‖

def GGHRegularRepresentative.readout
    {Q : X →L[ℝ] (X →L[ℝ] X)} {heat : A → X} {trace : X → A}
    {smoothData : A → Prop} {smoothRef : X → Prop}
    (w : GGHRegularRepresentative Q heat trace smoothData smoothRef) : A :=
  trace w.chart.reference + w.correction

/-- R01: every admitted representative solves the abstract graph at the
same datum readout. No universal existence or uniqueness is assumed. -/
theorem GGH_REGULAR_REPRESENTATION_SOUND
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop)
    (w : GGHRegularRepresentative Q heat trace smoothData smoothRef) :
    GGHGraphRegular Q heat w.readout := by
  change ∃ u : X, criticalDuhamelGraph Q u = heat w.readout
  apply criticalResponse_targetHit Q (heat w.readout)
  exact ⟨w.chart.reference, w.chart.response, w.chart.product, w.chart.beta,
    w.chart.right_inverse, w.chart.product_calibration, w.chart.product_bound,
    w.admitted⟩

/-- A strict quantitative approximation lemma: use the actual inverse
and exact quadratic remainder, not a scalar assertion of admission.
The condition beta * distance < 1/8 gives gamma < 9/16. -/
theorem GGH_REGULAR_REPRESENTATION_APPROX
    (Q : X →L[ℝ] (X →L[ℝ] X)) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop)
    (c : GGHReferenceChart Q trace smoothData smoothRef) (u : X)
    (hleft : ∀ h, c.response (gghLinearized Q c.reference h) = h)
    (hsmall : c.beta * ‖u - c.reference‖ < 1 / 8) :
    StrictCriticalAdmission c.beta
      ‖c.response (criticalDuhamelGraph Q u -
        criticalDuhamelGraph Q c.reference)‖ := by
  let h : X := u - c.reference
  have hu : u = c.reference + h := by dsimp [h]; abel
  have he : criticalDuhamelGraph Q u -
      criticalDuhamelGraph Q c.reference =
        gghLinearized Q c.reference h - Q h h := by
    calc
      criticalDuhamelGraph Q u - criticalDuhamelGraph Q c.reference =
          criticalDuhamelGraph Q (c.reference + h) -
            criticalDuhamelGraph Q c.reference :=
        congrArg (fun z => criticalDuhamelGraph Q z -
          criticalDuhamelGraph Q c.reference) hu
      _ = gghLinearized Q c.reference h - Q h h := by
        rw [criticalDuhamelGraph_add]
        unfold gghLinearized
        abel
  have hr : c.response (criticalDuhamelGraph Q u -
      criticalDuhamelGraph Q c.reference) = h - c.product h h := by
    rw [he, map_sub, hleft, ← c.product_calibration]
  have hnorm : ‖c.response (criticalDuhamelGraph Q u -
      criticalDuhamelGraph Q c.reference)‖ ≤
        ‖h‖ + c.beta * ‖h‖ * ‖h‖ := by
    rw [hr]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl ‖h‖) (c.product_bound h h))
  refine ⟨c.beta_nonneg, norm_nonneg _, ?_⟩
  unfold criticalResponseGauge
  let t : ℝ := c.beta * ‖h‖
  have ht0 : 0 ≤ t := mul_nonneg c.beta_nonneg (norm_nonneg _)
  have ht : t < 1 / 8 := hsmall
  have ht1 : t ≤ 1 / 8 := ht.le
  have hsq : t * t ≤ (1 / 8 : ℝ) * (1 / 8) :=
    mul_le_mul ht1 ht1 ht0 (by norm_num)
  calc
    4 * c.beta * ‖c.response (criticalDuhamelGraph Q u -
        criticalDuhamelGraph Q c.reference)‖
        ≤ (4 * c.beta) * (‖h‖ + c.beta * ‖h‖ * ‖h‖) :=
      mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by norm_num) c.beta_nonneg)
    _ = 4 * t + 4 * (t * t) := by dsimp [t]; ring
    _ < 1 := by linarith only [ht, hsq]

/-- Uniformly conditioned chart approximation of *already regular* graph
solutions. It is not a hypothesis of universal regularity. Native
inverse stability/density must establish this approximation premise. -/
def GGHRegularReferenceApproximation
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop) : Prop :=
  ∀ (a : A) (u : X), criticalDuhamelGraph Q u = heat a →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε →
      ∃ c : GGHReferenceChart Q trace smoothData smoothRef,
        (∀ h, c.response (gghLinearized Q c.reference h) = h) ∧
        c.beta ≤ B ∧ ‖u - c.reference‖ < ε

/-- R02: approximate references with a uniform bound produce a
representative of each regular datum, with exact trace readout. -/
theorem GGH_REGULAR_REPRESENTATION_SURJ
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop)
    (happrox : GGHRegularReferenceApproximation Q heat trace smoothData smoothRef)
    (a : A) (ha : GGHGraphRegular Q heat a) :
    ∃ w : GGHRegularRepresentative Q heat trace smoothData smoothRef,
      w.readout = a := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨B, hB, hnear⟩ := happrox a u hu
  let ε : ℝ := 1 / (16 * (1 + B))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨c, hleft, hc, hd⟩ := hnear ε hε
  have hsmall : c.beta * ‖u - c.reference‖ < 1 / 8 := by
    have hden : 0 < 16 * (1 + B) := by positivity
    have hbε : B * ε ≤ 1 / 16 := by
      dsimp [ε]
      rw [mul_one_div]
      apply (div_le_iff₀ hden).2
      linarith
    have hmul : c.beta * ‖u - c.reference‖ ≤ B * ε :=
      mul_le_mul hc hd.le (norm_nonneg _) hB
    linarith
  have hadm := GGH_REGULAR_REPRESENTATION_APPROX Q trace smoothData smoothRef c u hleft hsmall
  rw [hu] at hadm
  let ξ : A := a - trace c.reference
  have hread : trace c.reference + ξ = a := by dsimp [ξ]; abel
  refine ⟨⟨c, ξ, ?_⟩, ?_⟩
  · change StrictCriticalAdmission c.beta
      ‖c.response (heat (trace c.reference + ξ) -
        criticalDuhamelGraph Q c.reference)‖
    rw [hread]
    exact hadm
  · exact hread

/-- The readout with its soundness proof targets the regular subtype. -/
def gghRegularReadout
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop) :
    GGHRegularRepresentative Q heat trace smoothData smoothRef →
      {a : A // GGHGraphRegular Q heat a} :=
  fun w => ⟨w.readout,
    GGH_REGULAR_REPRESENTATION_SOUND Q heat trace smoothData smoothRef w⟩

theorem gghRegularReadout_surjective
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop)
    (happrox : GGHRegularReferenceApproximation Q heat trace smoothData smoothRef) :
    Function.Surjective (gghRegularReadout Q heat trace smoothData smoothRef) := by
  intro a
  obtain ⟨w, hw⟩ := GGH_REGULAR_REPRESENTATION_SURJ Q heat trace
    smoothData smoothRef happrox a.val a.property
  exact ⟨w, Subtype.ext hw⟩

/-- Equality of readout, not a linear kernel. -/
def GGHReadoutSetoid {W V : Type*} (π : W → V) : Setoid W where
  r x y := π x = π y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

def gghQuotientReadout {W V : Type*} (π : W → V) :
    Quotient (GGHReadoutSetoid π) → V :=
  Quotient.lift π (fun _ _ h => h)

/-- R03: the redundant representatives have a canonical set-level
quotient bijection whenever their readout is surjective. -/
theorem GGH_REGULAR_REPRESENTATION_QUOTIENT {W V : Type*}
    (π : W → V) (hs : Function.Surjective π) :
    Function.Bijective (gghQuotientReadout π) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    exact Quotient.sound hab
  · intro v
    obtain ⟨w, hw⟩ := hs v
    exact ⟨Quotient.mk (GGHReadoutSetoid π) w, hw⟩

end
end AttackOnStokes
