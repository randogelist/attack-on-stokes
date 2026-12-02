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

-- Keep the broker's short diagnostic tail focused on elaboration errors.
-- Only stylistic linters are affected, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false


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
  · rw [hread]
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

/-! R02c--R02f: construction of controlled reference charts.
This extension derives the previous approximation premise from density
and two-sided bounded invertibility at each already regular graph
trajectory. It does not assert native PDE invertibility or density. -/

/-- A small bounded operator has an actual two-sided inverse for I-K.
We solve for the continuous linear inverse itself by a contraction on
the complete operator space; no extra Neumann-series hypothesis. -/
theorem gghSmallOperatorInverse (K : X →L[ℝ] X)
    (hk : ‖K‖ ≤ 1 / 2) :
    ∃ S : X →L[ℝ] X,
      (∀ e : X, S e - K (S e) = e) ∧
      (∀ h : X, S (h - K h) = h) ∧
      (∀ e : X, ‖S e‖ ≤ 2 * ‖e‖) := by
  let f : (X →L[ℝ] X) → (X →L[ℝ] X) :=
    fun S => ContinuousLinearMap.id ℝ X + K.comp S
  let k : NNReal := ⟨1 / 2, by norm_num⟩
  have hk1 : k < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  have hlip : LipschitzWith k f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro S T
    rw [dist_eq_norm, dist_eq_norm]
    have he : f S - f T = K.comp (S - T) := by
      ext h
      simp [f, map_sub] <;> abel
    rw [he]
    change ‖K.comp (S - T)‖ ≤ (1 / 2 : ℝ) * ‖S - T‖
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖K ((S - T) x)‖ ≤ (1 / 2 : ℝ) * ‖S - T‖ * ‖x‖
    calc
      ‖K ((S - T) x)‖ ≤ ‖K‖ * ‖(S - T) x‖ := K.le_opNorm _
      _ ≤ (1 / 2 : ℝ) * ‖(S - T) x‖ :=
        mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      _ ≤ (1 / 2 : ℝ) * (‖S - T‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((S - T).le_opNorm x) (by norm_num)
      _ = (1 / 2 : ℝ) * ‖S - T‖ * ‖x‖ := by ring
  have hc : ContractingWith k f := ⟨hk1, hlip⟩
  obtain ⟨S, hfixed, _, _⟩ :=
    hc.exists_fixedPoint (0 : X →L[ℝ] X) (edist_ne_top _ _)
  have heq : ∀ e : X, e + K (S e) = S e := by
    intro e
    have hh := congrArg (fun T : X →L[ℝ] X => T e) hfixed.eq
    exact hh
  have hright : ∀ e : X, S e - K (S e) = e := by
    intro e
    calc
      S e - K (S e) = (e + K (S e)) - K (S e) :=
        congrArg (fun x : X => x - K (S e)) (heq e).symm
      _ = e := by abel
  have hinj : Function.Injective (fun x : X => x - K x) := by
    intro x y he
    change x - K x = y - K y at he
    have hd : x - y = K (x - y) := by
      rw [map_sub]
      calc
        x - y = (x - K x) - (y - K y) + (K x - K y) := by abel
        _ = K x - K y := by rw [he, sub_self, zero_add]
    have hle : ‖x - y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      calc
        ‖x - y‖ = ‖K (x - y)‖ := congrArg norm hd
        _ ≤ ‖K‖ * ‖x - y‖ := K.le_opNorm _
        _ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    have hz : ‖x - y‖ = 0 := by linarith [norm_nonneg (x-y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  refine ⟨S, hright, fun h => hinj (hright (h - K h)), ?_⟩
  intro e
  have hle : ‖S e‖ ≤ ‖e‖ + (1 / 2 : ℝ) * ‖S e‖ := by
    calc
      ‖S e‖ = ‖e + K (S e)‖ := congrArg norm (heq e).symm
      _ ≤ ‖e‖ + ‖K (S e)‖ := norm_add_le _ _
      _ ≤ ‖e‖ + (1 / 2 : ℝ) * ‖S e‖ :=
        add_le_add (le_refl _) ((K.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))
  linarith

/-- R02c: genuine two-sided inverse stability for the quadratic graph.
The explicit response norm estimate has no dependence on v except the
smallness of its distance from the already invertible base u. -/
theorem GGH_REFERENCE_INVERSE_STABILITY
    (Q : X →L[ℝ] (X →L[ℝ] X)) (u v : X) (R : X →L[ℝ] X)
    (hright : ∀ e, gghLinearized Q u (R e) = e)
    (hleft : ∀ h, R (gghLinearized Q u h) = h)
    (hnear : 2 * ‖R‖ * ‖Q‖ * ‖v - u‖ ≤ 1 / 2) :
    ∃ Rv : X →L[ℝ] X,
      (∀ e, gghLinearized Q v (Rv e) = e) ∧
      (∀ h, Rv (gghLinearized Q v h) = h) ∧
      ‖Rv‖ ≤ 2 * ‖R‖ := by
  let D : X →L[ℝ] X := Q (v - u) + Q.flip (v - u)
  let K : X →L[ℝ] X := R.comp D
  have hrel (h : X) : gghLinearized Q v h =
      gghLinearized Q u h - D h := by
    simp [gghLinearized, D, map_sub] <;> abel
  have hD (h : X) : ‖D h‖ ≤ 2 * ‖Q‖ * ‖v-u‖ * ‖h‖ := by
    change ‖Q (v-u) h + Q h (v-u)‖ ≤ _
    calc
      _ ≤ ‖Q (v-u) h‖ + ‖Q h (v-u)‖ := norm_add_le _ _
      _ ≤ ‖Q‖ * ‖v-u‖ * ‖h‖ + ‖Q‖ * ‖h‖ * ‖v-u‖ :=
        add_le_add (Q.le_opNorm₂ _ _) (Q.le_opNorm₂ _ _)
      _ = 2 * ‖Q‖ * ‖v-u‖ * ‖h‖ := by ring
  have hK : ‖K‖ ≤ 1 / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro h
    change ‖R (D h)‖ ≤ (1 / 2 : ℝ) * ‖h‖
    calc
      _ ≤ ‖R‖ * ‖D h‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (2 * ‖Q‖ * ‖v-u‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (hD h) (norm_nonneg _)
      _ = (2 * ‖R‖ * ‖Q‖ * ‖v-u‖) * ‖h‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖h‖ :=
        mul_le_mul_of_nonneg_right hnear (norm_nonneg _)
  obtain ⟨S, hsright, hsleft, hsbound⟩ := gghSmallOperatorInverse K hK
  let Rv : X →L[ℝ] X := S.comp R
  have hinj : Function.Injective R := by
    intro a b hab
    calc
      a = gghLinearized Q u (R a) := (hright a).symm
      _ = gghLinearized Q u (R b) := congrArg (gghLinearized Q u) hab
      _ = b := hright b
  refine ⟨Rv, ?_, ?_, ?_⟩
  · intro e
    apply hinj
    rw [hrel, map_sub, hleft]
    change S (R e) - K (S (R e)) = R e
    exact hsright (R e)
  · intro h
    change S (R (gghLinearized Q v h)) = h
    rw [hrel, map_sub, hleft]
    exact hsleft h
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro e
    change ‖S (R e)‖ ≤ (2 * ‖R‖) * ‖e‖
    calc
      _ ≤ 2 * ‖R e‖ := hsbound _
      _ ≤ 2 * (‖R‖ * ‖e‖) :=
        mul_le_mul_of_nonneg_left (R.le_opNorm e) (by norm_num)
      _ = _ := by ring

/-- R02d: smooth reference density with trace calibration. -/
def GGHSmoothReferenceDense (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop) : Prop :=
  ∀ (u : X) (ε : ℝ), 0 < ε →
    ∃ v : X, smoothRef v ∧ smoothData (trace v) ∧ ‖v-u‖ < ε

/-- R02e: bounded two-sided response at each already regular trajectory,
plus smooth density, yields the actual controlled-chart premise used by
the audited R02 theorem. No chart-existence premise is retained. -/
theorem GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop)
    (hdense : GGHSmoothReferenceDense trace smoothData smoothRef)
    (hinv : ∀ (a : A) (u : X), criticalDuhamelGraph Q u = heat a →
      ∃ R : X →L[ℝ] X,
        (∀ e, gghLinearized Q u (R e) = e) ∧
        (∀ h, R (gghLinearized Q u h) = h)) :
    GGHRegularReferenceApproximation Q heat trace smoothData smoothRef := by
  intro a u hu
  obtain ⟨R, hr, hl⟩ := hinv a u hu
  let B : ℝ := 2 * ‖R‖ * ‖Q‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro ε hε
  let δ : ℝ := min ε (1 / (4 * (1+B)))
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min hε (by positivity)
  obtain ⟨v, hvs, hvt, hv⟩ := hdense u δ hδ
  have hvb : ‖v-u‖ ≤ 1 / (4 * (1+B)) :=
    hv.le.trans (min_le_right _ _)
  have hb : B * (1 / (4 * (1+B))) ≤ 1 / 4 := by
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 4 * (1+B))).2
    linarith
  have hnear : 2 * ‖R‖ * ‖Q‖ * ‖v-u‖ ≤ 1 / 2 := by
    change B * ‖v-u‖ ≤ 1 / 2
    exact (mul_le_mul_of_nonneg_left hvb hB).trans (hb.trans (by norm_num))
  obtain ⟨Rv, hvr, hvl, hvnorm⟩ :=
    GGH_REFERENCE_INVERSE_STABILITY Q u v R hr hl hnear
  let P : X →L[ℝ] (X →L[ℝ] X) :=
    (ContinuousLinearMap.compL ℝ X X X Rv).comp Q
  have hp (x z : X) : P x z = Rv (Q x z) := rfl
  have hpb (x z : X) : ‖P x z‖ ≤ B * ‖x‖ * ‖z‖ := by
    rw [hp]
    calc
      _ ≤ ‖Rv‖ * ‖Q x z‖ := Rv.le_opNorm _
      _ ≤ (2 * ‖R‖) * (‖Q‖ * ‖x‖ * ‖z‖) :=
        mul_le_mul hvnorm (Q.le_opNorm₂ _ _) (norm_nonneg _) (by positivity)
      _ = B * ‖x‖ * ‖z‖ := by dsimp [B]; ring
  let c : GGHReferenceChart Q trace smoothData smoothRef :=
    ⟨v, hvs, hvt, Rv, P, B, hB, hvr, hp, hpb⟩
  refine ⟨c, hvl, le_rfl, ?_⟩
  change ‖u-v‖ < ε
  rw [norm_sub_rev]
  exact hv.trans_le (min_le_left _ _)

/-- R02f: direct conditional surjectivity from density and invertibility. -/
theorem GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop)
    (hdense : GGHSmoothReferenceDense trace smoothData smoothRef)
    (hinv : ∀ (a : A) (u : X), criticalDuhamelGraph Q u = heat a →
      ∃ R : X →L[ℝ] X,
        (∀ e, gghLinearized Q u (R e) = e) ∧
        (∀ h, R (gghLinearized Q u h) = h)) :
    Function.Surjective (gghRegularReadout Q heat trace smoothData smoothRef) := by
  exact gghRegularReadout_surjective Q heat trace smoothData smoothRef
    (GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY Q heat trace
      smoothData smoothRef hdense hinv)

/-! WR04 / N-R03--N-R04: finite causal cell elimination.

A global linearized perturbation need not be small. In actual Stokes
graph coordinates the finite orthogonal cell splitting is expected to
produce a small diagonal and a strictly past-to-future remainder.
The following theorem constructs the entire bounded inverse from
those calibrated operator laws. It does NOT prove that the native PDE
supplies them; that is the next analytic obligation. -/

def gghCellPower (H : X →L[ℝ] X) : ℕ → (X →L[ℝ] X)
  | 0 => ContinuousLinearMap.id ℝ X
  | n+1 => H.comp (gghCellPower H n)

def gghCellSeries (H : X →L[ℝ] X) : ℕ → (X →L[ℝ] X)
  | 0 => 0
  | n+1 => ContinuousLinearMap.id ℝ X + H.comp (gghCellSeries H n)

theorem gghCellSeries_commute (H : X →L[ℝ] X) (n : ℕ) (x : X) :
    gghCellSeries H n (H x) = H (gghCellSeries H n x) := by
  induction n with
  | zero => simp [gghCellSeries]
  | succ n ih =>
    change H x + H (gghCellSeries H n (H x)) =
      H (x + H (gghCellSeries H n x))
    rw [ih, map_add]

/-- Both finite geometric identities are exact on the full operator space. -/
theorem gghCellSeries_left (H : X →L[ℝ] X) (n : ℕ) (x : X) :
    gghCellSeries H n (x - H x) = x - gghCellPower H n x := by
  induction n with
  | zero => simp [gghCellSeries, gghCellPower]
  | succ n ih =>
    change (x - H x) + H (gghCellSeries H n (x - H x)) =
      x - H (gghCellPower H n x)
    rw [ih, map_sub]
    abel

theorem gghCellSeries_right (H : X →L[ℝ] X) (n : ℕ) (x : X) :
    gghCellSeries H n x - H (gghCellSeries H n x) =
      x - gghCellPower H n x := by
  rw [← gghCellSeries_commute H n x, ← map_sub]
  exact gghCellSeries_left H n x

/-- N-R03a: a strictly advancing causal operator vanishes after the
number of cells, without any norm smallness for that operator. -/
theorem gghFiniteCausalNilpotent (H : X →L[ℝ] X)
    (initialCut : ℕ → X →L[ℝ] X) (N : ℕ)
    (hzero : ∀ x : X, initialCut 0 x = 0)
    (hfull : ∀ x : X, initialCut N x = x)
    (hstep : ∀ i : ℕ, i < N → ∀ x : X,
      initialCut i x = 0 → initialCut (i+1) (H x) = 0)
    (x : X) : gghCellPower H N x = 0 := by
  have hp : ∀ i : ℕ, i ≤ N → initialCut i (gghCellPower H i x) = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      exact hzero _
    | succ i ih =>
      intro hi
      change initialCut (i+1) (H (gghCellPower H i x)) = 0
      exact hstep i (Nat.lt_of_succ_le hi) _
        (ih (Nat.le_of_succ_le hi))
  have h := hp N le_rfl
  rw [hfull] at h
  exact h

/-- Finite polynomial bound 1+m+...+m^(n-1), including m=0. -/
def gghCellGain (m : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 + m * gghCellGain m n

theorem gghCellGain_nonneg (m : ℝ) (hm : 0 ≤ m) (n : ℕ) :
    0 ≤ gghCellGain m n := by
  induction n with
  | zero => simp [gghCellGain]
  | succ n ih =>
    change 0 ≤ 1 + m * gghCellGain m n
    exact add_nonneg zero_le_one (mul_nonneg hm ih)

theorem gghCellSeries_bound (H : X →L[ℝ] X) (m : ℝ) (hm : 0 ≤ m)
    (hH : ∀ x : X, ‖H x‖ ≤ m * ‖x‖) (n : ℕ) (x : X) :
    ‖gghCellSeries H n x‖ ≤ gghCellGain m n * ‖x‖ := by
  induction n with
  | zero => simp [gghCellSeries, gghCellGain]
  | succ n ih =>
    change ‖x + H (gghCellSeries H n x)‖ ≤
      (1 + m * gghCellGain m n) * ‖x‖
    calc
      _ ≤ ‖x‖ + ‖H (gghCellSeries H n x)‖ := norm_add_le _ _
      _ ≤ ‖x‖ + m * ‖gghCellSeries H n x‖ :=
        add_le_add (le_refl _) (hH _)
      _ ≤ ‖x‖ + m * (gghCellGain m n * ‖x‖) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ih hm)
      _ = _ := by ring

/-- Calibrated finite time-cell data. Prefixes include the trace block
as needed in Stokes graph coordinates. No inverse of I-K is a field.
Only the within-cell diagonal has a norm smallness requirement. -/
structure GGHFiniteCellDecomposition (K : X →L[ℝ] X) where
  cells : ℕ
  diagonal : X →L[ℝ] X
  past : X →L[ℝ] X
  initialCut : ℕ → X →L[ℝ] X
  decompose : ∀ x : X, K x = diagonal x + past x
  diagonal_small : ‖diagonal‖ ≤ 1 / 2
  prefix_zero : ∀ x : X, initialCut 0 x = 0
  prefix_full : ∀ x : X, initialCut cells x = x
  diagonal_commutes : ∀ i : ℕ, i ≤ cells → ∀ x : X,
    initialCut i (diagonal x) = diagonal (initialCut i x)
  past_advances : ∀ i : ℕ, i < cells → ∀ x : X,
    initialCut i x = 0 → initialCut (i+1) (past x) = 0

/-- N-R03b/N-R04: finite causal cell inverse, with explicit bound.
This constructs both inverse laws and not just solvability of a single
right-hand side. No global contraction bound for K or V is assumed. -/
theorem GGH_FINITE_CELL_INVERSE (K : X →L[ℝ] X)
    (c : GGHFiniteCellDecomposition K) :
    ∃ R : X →L[ℝ] X,
      (∀ e : X, R e - K (R e) = e) ∧
      (∀ h : X, R (h - K h) = h) ∧
      ‖R‖ ≤ 2 * gghCellGain (2 * ‖c.past‖) c.cells := by
  obtain ⟨S, hsright, hsleft, hsbound⟩ :=
    gghSmallOperatorInverse c.diagonal c.diagonal_small
  have hcomm (i : ℕ) (hi : i ≤ c.cells) (e : X) :
      c.initialCut i (S e) = S (c.initialCut i e) := by
    have hp : c.initialCut i (S e) -
        c.diagonal (c.initialCut i (S e)) = c.initialCut i e := by
      calc
        _ = c.initialCut i (S e - c.diagonal (S e)) := by
          rw [map_sub, c.diagonal_commutes i hi]
        _ = _ := by rw [hsright]
    calc
      c.initialCut i (S e) = S (c.initialCut i (S e) -
          c.diagonal (c.initialCut i (S e))) := (hsleft _).symm
      _ = _ := congrArg (fun z : X => S z) hp
  let H : X →L[ℝ] X := S.comp c.past
  have hstep (i : ℕ) (hi : i < c.cells) (x : X)
      (hx : c.initialCut i x = 0) : c.initialCut (i+1) (H x) = 0 := by
    change c.initialCut (i+1) (S (c.past x)) = 0
    rw [hcomm (i+1) (Nat.succ_le_of_lt hi),
      c.past_advances i hi x hx, map_zero]
  have hnil (x : X) : gghCellPower H c.cells x = 0 :=
    gghFiniteCausalNilpotent H c.initialCut c.cells
      c.prefix_zero c.prefix_full hstep x
  let G := gghCellSeries H c.cells
  have hGr (e : X) : G e - H (G e) = e := by
    change gghCellSeries H c.cells e - H (gghCellSeries H c.cells e) = e
    rw [gghCellSeries_right, hnil, sub_zero]
  have hGl (h : X) : G (h - H h) = h := by
    change gghCellSeries H c.cells (h - H h) = h
    rw [gghCellSeries_left, hnil, sub_zero]
  have hfactor (x : X) : x - K x =
      (x - H x) - c.diagonal (x - H x) := by
    have hh : H x - c.diagonal (H x) = c.past x :=
      hsright (c.past x)
    calc
      x - K x = x - (c.diagonal x + c.past x) :=
        congrArg (fun z : X => x - z) (c.decompose x)
      _ = x - (c.diagonal x + (H x - c.diagonal (H x))) := by rw [hh]
      _ = (x - H x) - c.diagonal (x - H x) := by rw [map_sub]; abel
  let R : X →L[ℝ] X := G.comp S
  refine ⟨R, ?_, ?_, ?_⟩
  · intro e
    change G (S e) - K (G (S e)) = e
    rw [hfactor, hGr, hsright]
  · intro h
    change G (S (h - K h)) = h
    rw [hfactor, hsleft, hGl]
  · let m : ℝ := 2 * ‖c.past‖
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hH (x : X) : ‖H x‖ ≤ m * ‖x‖ := by
      change ‖S (c.past x)‖ ≤ m * ‖x‖
      calc
        _ ≤ 2 * ‖c.past x‖ := hsbound _
        _ ≤ 2 * (‖c.past‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (c.past.le_opNorm x) (by norm_num)
        _ = _ := by dsimp [m]; ring
    change ‖R‖ ≤ 2 * gghCellGain m c.cells
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by norm_num) (gghCellGain_nonneg m hm c.cells))
    intro e
    change ‖G (S e)‖ ≤ (2 * gghCellGain m c.cells) * ‖e‖
    calc
      _ ≤ gghCellGain m c.cells * ‖S e‖ :=
        gghCellSeries_bound H m hm hH c.cells (S e)
      _ ≤ gghCellGain m c.cells * (2 * ‖e‖) :=
        mul_le_mul_of_nonneg_left (hsbound e)
          (gghCellGain_nonneg m hm c.cells)
      _ = _ := by ring

/-- N-R04: the actual quadratic linearization is I-(Q u + Q.flip u).
A calibrated finite-cell decomposition now supplies its inverse. -/
theorem GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS
    (Q : X →L[ℝ] (X →L[ℝ] X)) (u : X)
    (c : GGHFiniteCellDecomposition (Q u + Q.flip u)) :
    ∃ R : X →L[ℝ] X,
      (∀ e : X, gghLinearized Q u (R e) = e) ∧
      (∀ h : X, R (gghLinearized Q u h) = h) ∧
      ‖R‖ ≤ 2 * gghCellGain (2 * ‖c.past‖) c.cells := by
  obtain ⟨R, hr, hl, hb⟩ := GGH_FINITE_CELL_INVERSE (Q u + Q.flip u) c
  refine ⟨R, ?_, ?_, hb⟩
  · intro e
    simpa [gghLinearized] using hr e
  · intro h
    simpa [gghLinearized] using hl h

/-- R02g: native-facing surjectivity assuming only smooth density and
actual finite causal cell calibrations at the already regular paths.
There is no assumed global inverse or chart-admission predicate. -/
theorem GGH_REGULAR_REPRESENTATION_SURJ_OF_FINITE_CELLS
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smoothData : A → Prop) (smoothRef : X → Prop)
    (hdense : GGHSmoothReferenceDense trace smoothData smoothRef)
    (hcell : ∀ (a : A) (u : X), criticalDuhamelGraph Q u = heat a →
      Nonempty (GGHFiniteCellDecomposition (Q u + Q.flip u))) :
    Function.Surjective (gghRegularReadout Q heat trace smoothData smoothRef) := by
  apply GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY Q heat trace
    smoothData smoothRef hdense
  intro a u hu
  obtain ⟨c⟩ := hcell a u hu
  obtain ⟨R, hr, hl, _⟩ := GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS Q u c
  exact ⟨R, hr, hl⟩

/-! WR05a: assemble the finite-cell decomposition from nested
orthogonal cuts and ordinary causality, rather than assuming the
diagonal/past decomposition itself. The energy split expresses
orthogonality of the actual graph-coordinate cuts. -/

def gghCutBlock (P : ℕ → X →L[ℝ] X) (i : ℕ) : X →L[ℝ] X :=
  P (i+1) - P i

def gghCutDiagonal (P : ℕ → X →L[ℝ] X) (K : X →L[ℝ] X) :
    ℕ → (X →L[ℝ] X)
  | 0 => 0
  | i+1 => gghCutDiagonal P K i +
      ((gghCutBlock P i).comp K).comp (gghCutBlock P i)

/-- Calibrate the cuts to actual Stokes trace/forcing restrictions.
The diagonal and the advancing remainder are not fields. -/
structure GGHOrthogonalCausalCuts (K : X →L[ℝ] X) where
  count : ℕ
  cut : ℕ → X →L[ℝ] X
  zero_cut : ∀ x : X, cut 0 x = 0
  full_cut : ∀ x : X, cut count x = x
  nested : ∀ i j : ℕ, i ≤ count → j ≤ count → ∀ x : X,
    cut i (cut j x) = cut (min i j) x
  energy_split : ∀ i : ℕ, i < count → ∀ x : X,
    ‖cut (i+1) x‖ ^ 2 = ‖cut i x‖ ^ 2 + ‖gghCutBlock cut i x‖ ^ 2
  causal : ∀ i : ℕ, i ≤ count → ∀ x : X,
    cut i (K x) = cut i (K (cut i x))
  local_small : ∀ i : ℕ, i < count → ∀ x : X,
    ‖gghCutBlock cut i (K (gghCutBlock cut i x))‖ ≤
      (1 / 2 : ℝ) * ‖gghCutBlock cut i x‖

theorem gghCutBlock_of_later (K : X →L[ℝ] X)
    (c : GGHOrthogonalCausalCuts K) (i j : ℕ)
    (hij : i < j) (hj : j ≤ c.count) (x : X) :
    c.cut j (gghCutBlock c.cut i x) = gghCutBlock c.cut i x ∧
    gghCutBlock c.cut i (c.cut j x) = gghCutBlock c.cut i x := by
  have hi1 : i+1 ≤ c.count := (Nat.succ_le_of_lt hij).trans hj
  have hi : i ≤ c.count := (Nat.le_succ i).trans hi1
  constructor
  · change c.cut j (c.cut (i+1) x - c.cut i x) =
      c.cut (i+1) x - c.cut i x
    rw [map_sub, c.nested j (i+1) hj hi1, c.nested j i hj hi,
      min_eq_right (Nat.succ_le_of_lt hij), min_eq_right hij.le]
  · change c.cut (i+1) (c.cut j x) - c.cut i (c.cut j x) =
      c.cut (i+1) x - c.cut i x
    rw [c.nested (i+1) j hi1 hj, c.nested i j hi hj,
      min_eq_left (Nat.succ_le_of_lt hij), min_eq_left hij.le]

theorem gghCutBlock_of_earlier (K : X →L[ℝ] X)
    (c : GGHOrthogonalCausalCuts K) (i j : ℕ)
    (hi : i < c.count) (hji : j ≤ i) (x : X) :
    c.cut j (gghCutBlock c.cut i x) = 0 ∧
    gghCutBlock c.cut i (c.cut j x) = 0 := by
  have hi1 : i+1 ≤ c.count := Nat.succ_le_of_lt hi
  have hj : j ≤ c.count := hji.trans hi.le
  have hj1 : j ≤ i+1 := hji.trans (Nat.le_succ i)
  constructor
  · change c.cut j (c.cut (i+1) x - c.cut i x) = 0
    rw [map_sub, c.nested j (i+1) hj hi1, c.nested j i hj hi.le,
      min_eq_left hj1, min_eq_left hji, sub_self]
  · change c.cut (i+1) (c.cut j x) - c.cut i (c.cut j x) = 0
    rw [c.nested (i+1) j hi1 hj, c.nested i j hi.le hj,
      min_eq_right hj1, min_eq_right hji, sub_self]

/-- Every partial diagonal has the exact prefix restriction on both
input and output. This is obtained from the nested cut identities. -/
theorem gghCutDiagonal_restrict (K : X →L[ℝ] X)
    (c : GGHOrthogonalCausalCuts K) (j : ℕ)
    (hj : j ≤ c.count) (x : X) :
    ∀ m : ℕ, m ≤ c.count →
      c.cut j (gghCutDiagonal c.cut K m x) =
          gghCutDiagonal c.cut K (min m j) x ∧
      gghCutDiagonal c.cut K m (c.cut j x) =
          gghCutDiagonal c.cut K (min m j) x := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [gghCutDiagonal]
  | succ m ih =>
    intro hm
    have hm' : m < c.count := Nat.lt_of_succ_le hm
    obtain ⟨hl, hr⟩ := ih hm'.le
    by_cases h : j ≤ m
    · have h' : j ≤ m+1 := h.trans (Nat.le_succ m)
      rw [min_eq_right h] at hl hr
      rw [min_eq_right h']
      constructor
      · change c.cut j (gghCutDiagonal c.cut K m x +
            gghCutBlock c.cut m (K (gghCutBlock c.cut m x))) =
          gghCutDiagonal c.cut K j x
        rw [map_add, hl,
          (gghCutBlock_of_earlier K c m j hm' h _).1, add_zero]
      · change gghCutDiagonal c.cut K m (c.cut j x) +
            gghCutBlock c.cut m (K (gghCutBlock c.cut m (c.cut j x))) =
          gghCutDiagonal c.cut K j x
        rw [hr, (gghCutBlock_of_earlier K c m j hm' h x).2,
          map_zero, map_zero, add_zero]
    · have h' : m < j := lt_of_not_ge h
      rw [min_eq_left h'.le] at hl hr
      rw [min_eq_left (Nat.succ_le_of_lt h')]
      constructor
      · change c.cut j (gghCutDiagonal c.cut K m x +
            gghCutBlock c.cut m (K (gghCutBlock c.cut m x))) =
          gghCutDiagonal c.cut K m x +
            gghCutBlock c.cut m (K (gghCutBlock c.cut m x))
        rw [map_add, hl, (gghCutBlock_of_later K c m j h' hj _).1]
      · change gghCutDiagonal c.cut K m (c.cut j x) +
            gghCutBlock c.cut m (K (gghCutBlock c.cut m (c.cut j x))) =
          gghCutDiagonal c.cut K m x +
            gghCutBlock c.cut m (K (gghCutBlock c.cut m x))
        rw [hr, (gghCutBlock_of_later K c m j h' hj x).2]

/-- Orthogonal energy telescopes; the bound is independent of the
number of time blocks. No triangle-inequality factor N is paid. -/
theorem gghCutDiagonal_energy_bound (K : X →L[ℝ] X)
    (c : GGHOrthogonalCausalCuts K) (x : X) :
    ∀ m : ℕ, m ≤ c.count →
      ‖gghCutDiagonal c.cut K m x‖ ^ 2 ≤
        (1 / 4 : ℝ) * ‖c.cut m x‖ ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [gghCutDiagonal, c.zero_cut]
  | succ m ih =>
    intro hm
    have hm' : m < c.count := Nat.lt_of_succ_le hm
    have hprev := (gghCutDiagonal_restrict K c m hm'.le x (m+1) hm).1
    rw [min_eq_right (Nat.le_succ m)] at hprev
    have hfull := (gghCutDiagonal_restrict K c (m+1) hm x (m+1) hm).1
    rw [min_self] at hfull
    have hb : gghCutBlock c.cut m (gghCutDiagonal c.cut K (m+1) x) =
        gghCutBlock c.cut m (K (gghCutBlock c.cut m x)) := by
      change c.cut (m+1) (gghCutDiagonal c.cut K (m+1) x) -
          c.cut m (gghCutDiagonal c.cut K (m+1) x) = _
      rw [hfull, hprev]
      change (gghCutDiagonal c.cut K m x +
          gghCutBlock c.cut m (K (gghCutBlock c.cut m x))) -
          gghCutDiagonal c.cut K m x = _
      abel
    have he := c.energy_split m hm' (gghCutDiagonal c.cut K (m+1) x)
    rw [hfull, hprev, hb] at he
    have hx := c.energy_split m hm' x
    have hs := c.local_small m hm' x
    have hsq :
        ‖gghCutBlock c.cut m (K (gghCutBlock c.cut m x))‖ ^ 2 ≤
          (1 / 4 : ℝ) * ‖gghCutBlock c.cut m x‖ ^ 2 := by
      have hh := mul_le_mul hs hs (norm_nonneg _) (by positivity)
      nlinarith only [hh]
    have hi := ih hm'.le
    linarith only [he, hx, hsq, hi]

/-- WR05a: produce the exact compiled finite-cell inverse input from
a nested causal cut calibration. -/
def gghFiniteCellsOfOrthogonalCuts
    (K : X →L[ℝ] X) (c : GGHOrthogonalCausalCuts K) :
    GGHFiniteCellDecomposition K := by
  let D := gghCutDiagonal c.cut K c.count
  let V := K - D
  have hD : ‖D‖ ≤ 1 / 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    have hsq := gghCutDiagonal_energy_bound K c x c.count le_rfl
    rw [c.full_cut] at hsq
    change ‖D x‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖x‖ ^ 2 at hsq
    by_contra! h
    have hp : 0 < (‖D x‖ - (1 / 2 : ℝ) * ‖x‖) *
        (‖D x‖ + (1 / 2 : ℝ) * ‖x‖) :=
      mul_pos (sub_pos.mpr h) (by linarith [norm_nonneg x])
    nlinarith only [hp, hsq]
  have hrest (i : ℕ) (hi : i ≤ c.count) (x : X) :
      c.cut i (D x) = gghCutDiagonal c.cut K i x ∧
        D (c.cut i x) = gghCutDiagonal c.cut K i x := by
    have hh := gghCutDiagonal_restrict K c i hi x c.count le_rfl
    rw [min_eq_right hi] at hh
    exact hh
  refine ⟨c.count, D, V, c.cut, ?_, hD, c.zero_cut, c.full_cut, ?_, ?_⟩
  · intro x
    change K x = D x + (K x - D x)
    abel
  · intro i hi x
    exact (hrest i hi x).1.trans (hrest i hi x).2.symm
  · intro i hi x hx
    have hi1 : i+1 ≤ c.count := Nat.succ_le_of_lt hi
    have hb : gghCutBlock c.cut i x = c.cut (i+1) x := by
      change c.cut (i+1) x - c.cut i x = _
      rw [hx, sub_zero]
    have hz : c.cut i (K (gghCutBlock c.cut i x)) = 0 := by
      rw [c.causal i hi.le,
        (gghCutBlock_of_earlier K c i i hi le_rfl x).1, map_zero, map_zero]
    have hd0 : gghCutDiagonal c.cut K i x = 0 := by
      rw [← (hrest i hi.le x).2, hx, map_zero]
    have hk : c.cut (i+1) (K x) =
        gghCutBlock c.cut i (K (gghCutBlock c.cut i x)) := by
      calc
        _ = c.cut (i+1) (K (c.cut (i+1) x)) := c.causal (i+1) hi1 x
        _ = c.cut (i+1) (K (gghCutBlock c.cut i x)) :=
          congrArg (fun y : X => c.cut (i+1) (K y)) hb.symm
        _ = gghCutBlock c.cut i (K (gghCutBlock c.cut i x)) := by
          change _ = c.cut (i+1) (K (gghCutBlock c.cut i x)) -
            c.cut i (K (gghCutBlock c.cut i x))
          rw [hz, sub_zero]
    change c.cut (i+1) (K x - D x) = 0
    rw [map_sub, hk, (hrest (i+1) hi1 x).1]
    change gghCutBlock c.cut i (K (gghCutBlock c.cut i x)) -
        (gghCutDiagonal c.cut K i x +
          gghCutBlock c.cut i (K (gghCutBlock c.cut i x))) = 0
    rw [hd0, zero_add, sub_self]

theorem GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS
    (K : X →L[ℝ] X) (c : GGHOrthogonalCausalCuts K) :
    Nonempty (GGHFiniteCellDecomposition K) :=
  ⟨gghFiniteCellsOfOrthogonalCuts K c⟩

theorem GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS
    (Q : X →L[ℝ] (X →L[ℝ] X)) (u : X)
    (c : GGHOrthogonalCausalCuts (Q u + Q.flip u)) :
    ∃ R : X →L[ℝ] X,
      (∀ e, gghLinearized Q u (R e) = e) ∧
      (∀ h, R (gghLinearized Q u h) = h) := by
  obtain ⟨cells⟩ := GGH_FINITE_CELL_DECOMPOSITION_OF_ORTHOGONAL_CUTS
    (Q u + Q.flip u) c
  obtain ⟨R, hr, hl, _⟩ := GGH_LINEARIZED_INVERSE_OF_FINITE_CELLS Q u cells
  exact ⟨R, hr, hl⟩

end
end AttackOnStokes
