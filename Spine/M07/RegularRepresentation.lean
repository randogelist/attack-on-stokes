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

end
end AttackOnStokes
