import Spine.Bridges.NativeRetraction

/-! The smooth fixed-horizon quotient uses the final readout of a strict GGH
reference chart. The graph-to-physical equivalence, inverse, and density refer
to the same critical graph and horizon throughout. -/

namespace AttackOnStokes.Bridges.NativeRepresentation

open NativeRetraction

section Graph

variable {A X : Type*} [AddCommGroup A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smooth : A → Prop) (smoothRef : X → Prop) (regular : Set A)

/-- A witness is smooth when its final datum is smooth. Its strict-admission
test uses the reference, inverse, and residual stored in that witness. -/
def representativeContext :
    M1_1.Context A (GGHRegularRepresentative Q heat trace smooth smoothRef) where
  critical := regular
  smoothData := {a | smooth a}
  smoothWitness := fun w => smooth w.readout
  strict := fun w => StrictCriticalAdmission w.chart.beta
    ‖w.chart.response (heat w.readout - criticalDuhamelGraph Q w.chart.reference)‖
  readout := GGHRegularRepresentative.readout

/-- At fixed viscosity and horizon the image of the smooth raw witnesses
is exactly the smooth part of the calibrated physical regular domain. -/
theorem smoothRepresentativeImage
    (calibrated : ∀ a, GGHGraphRegular Q heat a ↔ a ∈ regular)
    (dense : GGHSmoothReferenceDense trace smooth smoothRef)
    (inverse : ∀ (a : A) (u : X), criticalDuhamelGraph Q u = heat a →
      ∃ R : X →L[ℝ] X,
        (∀ e, gghLinearized Q u (R e) = e) ∧ (∀ h, R (gghLinearized Q u h) = h)) :
    let ctx := representativeContext Q heat trace smooth smoothRef regular
    M1_1.step1 ctx ∧ M1_1.step2 ctx ∧ M1_1.conclusion ctx := by
  let ctx := representativeContext Q heat trace smooth smoothRef regular
  have sound : M1_1.step1 ctx := by
    intro w hw
    exact ⟨(calibrated w.readout).mp
      (GGH_REGULAR_REPRESENTATION_SOUND Q heat trace smooth smoothRef w), hw⟩
  have cover : M1_1.step2 ctx := by
    intro a ha
    obtain ⟨w, hw⟩ := GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY
      Q heat trace smooth smoothRef dense inverse ⟨a, (calibrated a).mpr ha.1⟩
    have readout : w.readout = a := congrArg Subtype.val hw
    have hs : smooth w.readout := readout.symm ▸ (show smooth a from ha.2)
    exact ⟨w, hs, w.admitted, readout⟩
  exact ⟨sound, cover, M1_1.ofStrictWitnesses ctx sound cover⟩

end Graph

section Quotient

variable {A W : Type*} (ctx : M1_1.Context A W)
    (h : M1_1.conclusion ctx) (seed : smoothDomain ctx)

/-- The quotient relation is equality of final smooth data; the seed
selects a class only on inputs outside the admitted subset. -/
noncomputable def quotientContext :
    M1_2.Context ctx.smoothData {w // ctx.smoothWitness w}
      (Quotient (GGHReadoutSetoid (smoothWitnessReadout ctx h))) where
  admitted := smoothDomain ctx
  trace := fun w => (smoothWitnessReadout ctx h w).val
  quotient := Quotient.mk _
  equiv := smoothQuotientEquiv ctx h
  seed := seed
  project := (seedRetraction ctx seed).project
  select := fun a => (smoothQuotientEquiv ctx h).symm ((seedRetraction ctx seed).project a)

/-- The selected quotient map is onto. Its seed fibre consists precisely
of the seed and all outside smooth inputs. -/
theorem smoothQuotientSurjection : M1_2.conclusion (quotientContext ctx h seed) := by
  classical
  let e := smoothQuotientEquiv ctx h
  let P := seedRetraction ctx seed
  refine ⟨⟨?_, fun _ => rfl, Quotient.mk_surjective⟩, ⟨rfl, ?_⟩, ?_⟩
  · intro u v
    change Quotient.mk _ u = Quotient.mk _ v ↔
      (smoothWitnessReadout ctx h u).val = (smoothWitnessReadout ctx h v).val
    exact ⟨fun huv => congrArg Subtype.val (Quotient.exact huv),
      fun huv => Quotient.sound (Subtype.ext huv)⟩
  · exact e.symm.surjective.comp (GGH_REGULAR_RETRACTION_SURJ P)
  · intro a
    change e.symm (P.project a) = e.symm seed ↔ a = seed.val ∨ a ∉ smoothDomain ctx
    rw [e.symm.injective.eq_iff]
    by_cases ha : a ∈ smoothDomain ctx
    · simp [P, seedRetraction, ha, Subtype.ext_iff]
    · simp [P, seedRetraction, ha]

end Quotient

section FixedHorizon

variable {A X : Type*} [AddCommGroup A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- M1.2 and M2.1–M2.3 share one quotient of strict representatives,
one smooth physical regular domain, and one chosen fallback at this horizon. -/
theorem fixedHorizonQuotient
    (Q : X →L[ℝ] (X →L[ℝ] X)) (heat : A → X) (trace : X → A)
    (smooth : A → Prop) (smoothRef : X → Prop) (regular : Set A)
    (calibrated : ∀ a, GGHGraphRegular Q heat a ↔ a ∈ regular)
    (dense : GGHSmoothReferenceDense trace smooth smoothRef)
    (inverse : ∀ (a : A) (u : X), criticalDuhamelGraph Q u = heat a →
      ∃ R : X →L[ℝ] X,
        (∀ e, gghLinearized Q u (R e) = e) ∧ (∀ h, R (gghLinearized Q u h) = h))
    (seed : smoothDomain (representativeContext Q heat trace smooth smoothRef regular)) :
    let ctx := representativeContext Q heat trace smooth smoothRef regular
    let h := (smoothRepresentativeImage Q heat trace smooth smoothRef regular calibrated
      dense inverse).2.2
    let e := smoothQuotientEquiv ctx h
    let P := seedRetraction ctx seed
    M1_2.conclusion (quotientContext ctx h seed) ∧
      M2_1.conclusion (readoutContext e) ∧ Function.Injective (readoutContext e).decode ∧
      M2_2.conclusion (projectionContext e P) ∧ M2_2.step2 (projectionContext e P) ∧
      M2_3.conclusion (injectionContext e P) ∧ M2_3.step1 (injectionContext e P) := by
  let ctx := representativeContext Q heat trace smooth smoothRef regular
  have h : M1_1.conclusion ctx :=
    (smoothRepresentativeImage Q heat trace smooth smoothRef regular calibrated dense inverse).2.2
  obtain ⟨readout, injective, _⟩ := smoothQuotientReadout ctx h
  obtain ⟨projection, fixed, _⟩ := smoothQuotientProjection ctx h seed
  obtain ⟨injection, restriction, _⟩ := smoothQuotientInjection ctx h seed
  exact ⟨smoothQuotientSurjection ctx h seed, readout, injective, projection, fixed,
    injection, restriction⟩

end FixedHorizon

end AttackOnStokes.Bridges.NativeRepresentation
