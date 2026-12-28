import RoyalCourtContinuum.Projection.main

/-! Native review target. The tests below use only the assumptions shown. -/
set_option autoImplicit false
open RoyalCourtContinuum RoyalCourtContinuum.Projection
open scoped Cardinal
universe u

section
variable {α β : Type u} [Infinite α] [Infinite β]

example (e : α ↪ β) :
    FinitePointwise α β ↔ BddAbove (Set.range (coordinateEmbedding e)) :=
  (pointwise_iff_universal e).trans (universal_iff_bounded e)

example (hs : #β = Order.succ (#α)) (V : Ultrafilter β) (hV : UniversalOn α V)
    (S : Set β) (hS : S ∈ V) : #S = #β :=
  uniform_at_successor hs hV hS

example (e : α ↪ β) (h : UniversalProjection α β)
    (B : Set (Court β)) (hB : #B ≤ (2 : Cardinal.{u}) ^ #β) :
    ∃ V : Ultrafilter β, UniversalOn α V ∧ ∀ x ∈ B, x < cls V :=
  universal_above e h B hB

example (V : Ultrafilter β) (h : FiniteApproximation α V) :
    UniversalOn α V :=
  (ROYAL_COURT_REGULAR_SAMPLING α V).2.2 ((approx_iff_regular V).mp h)

example : FiniteCover α β ↔ ∀ x : Court α, #(Set.Iic x) ≤ #β :=
  (ROYAL_COURT_SAMPLING_THRESHOLD α β).2.2.trans (ROYAL_COURT_SAMPLING_THRESHOLD α β).1

example (h : #β < (2 : Cardinal.{u}) ^ #α) : ¬ WindowProjection α β :=
  fun hw => (not_le_of_gt h) (window_iff_size.mp hw)

example (hs : #β = Order.succ (#α)) (hw : WindowProjection α β) :
    FinitePointwise α β :=
  (ROYAL_COURT_FINITE_POINTWISE_AT hs).mpr
    ((step_iff_eq _).mp (step_of_gch ((ROYAL_COURT_LOCAL_GCH_IFF_WINDOW hs).mpr hw)))

example (hs : #β = Order.succ (#α)) :
    FiniteCover α β ↔ ¬ Nonempty (((Order.succ (Order.succ (#α))).ord + 1).ToType ↪o Court α) :=
  (ROYAL_COURT_LOCAL_GCH_IFF_FINITE_COVER hs).symm.trans (ROYAL_COURT_GCH_AT α)

example (t : β → Finset (Set α)) (ht : Separates t) :
    FiniteCover α β :=
  cover_iff_size.mpr (size_of_separation t ht)
end

example : UniversalProjection (Cardinal.aleph (Ordinal.omega0.{0})).out
    (Order.succ (Cardinal.aleph (Ordinal.omega0.{0}))).out ↔
    Step (Cardinal.aleph (Ordinal.omega0.{0})) :=
  universal_at_iff_step _ (Cardinal.aleph0_le_aleph _)

example : (∀ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ →
      ∃ V : Ultrafilter (Order.succ κ).out, ∀ U : Ultrafilter κ.out,
        ∃ f : (Order.succ κ).out → κ.out, V.map f = U) ↔
    ∀ (α : Type u) [Infinite α],
      ¬ Nonempty (((Order.succ (Order.succ (#α))).ord + 1).ToType ↪o Court α) :=
  ROYAL_COURT_UNIVERSAL_PROJECTION_IFF_GCH.trans ROYAL_COURT_GCH

example (h : Nonempty ((Ordinal.omega.{0} 2 + 1).ToType ↪o Court ℕ)) :
    ¬ FiniteCover ℕ (Cardinal.aleph.{0} 1).out :=
  fun hf => ROYAL_COURT_FINITE_COVER_IFF_NO_OMEGA_TWO_PLUS_ONE.mp hf h

#print RoyalCourtContinuum.Projection.Step
#print RoyalCourtContinuum.Projection.FinitePointwise
#print RoyalCourtContinuum.Projection.TestRegular
#print RoyalCourtContinuum.Projection.FiniteApproximation
#print RoyalCourtContinuum.Projection.SamplesAt
#print RoyalCourtContinuum.Projection.FiniteCover
#print RoyalCourtContinuum.Projection.CoherentSampler
#print RoyalCourtContinuum.Projection.WindowProjection
#print RoyalCourtContinuum.Projection.Separates
#print RoyalCourtContinuum.Projection.UniversalOn
#print RoyalCourtContinuum.Projection.UniversalProjection

#check RoyalCourtContinuum.ROYAL_COURT_PROJECTION_AT
#check RoyalCourtContinuum.ROYAL_COURT_FINITE_POINTWISE_AT
#check RoyalCourtContinuum.ROYAL_COURT_ADJACENT_PROJECTIONS
#check RoyalCourtContinuum.ROYAL_COURT_UNIVERSAL_PROJECTION_IFF_GCH
#check RoyalCourtContinuum.ROYAL_COURT_REGULAR_SAMPLING
#check RoyalCourtContinuum.ROYAL_COURT_SAMPLING_THRESHOLD
#check RoyalCourtContinuum.ROYAL_COURT_WINDOW_IFF_NO_EXTRA_POINT
#check RoyalCourtContinuum.ROYAL_COURT_LOCAL_GCH_IFF_SAMPLING
#check RoyalCourtContinuum.ROYAL_COURT_LOCAL_GCH_IFF_WINDOW
#check RoyalCourtContinuum.ROYAL_COURT_LOCAL_GCH_IFF_FINITE_COVER
#check RoyalCourtContinuum.ROYAL_COURT_PROJECTION_OBSTRUCTION
#check RoyalCourtContinuum.ROYAL_COURT_CH_IFF_FINITE_COVER
#check RoyalCourtContinuum.ROYAL_COURT_FINITE_COVER_IFF_NO_OMEGA_TWO_PLUS_ONE

#print axioms RoyalCourtContinuum.Projection.step_iff_eq
#print axioms RoyalCourtContinuum.Projection.step_of_gch
#print axioms RoyalCourtContinuum.Projection.strict_of_step
#print axioms RoyalCourtContinuum.Projection.gch_of_step_and_strict
#print axioms RoyalCourtContinuum.Projection.gch_of_adjacent
#print axioms RoyalCourtContinuum.Projection.pointwise_iff_universal
#print axioms RoyalCourtContinuum.Projection.finite_fixed
#print axioms RoyalCourtContinuum.Projection.approx_of_samples
#print axioms RoyalCourtContinuum.Projection.regular_of_approx
#print axioms RoyalCourtContinuum.Projection.samples_of_regular
#print axioms RoyalCourtContinuum.Projection.samples_iff_regular
#print axioms RoyalCourtContinuum.Projection.approx_iff_regular
#print axioms RoyalCourtContinuum.Projection.universal_of_tables
#print axioms RoyalCourtContinuum.Projection.universal_of_samples
#print axioms RoyalCourtContinuum.Projection.size_of_finite_cover
#print axioms RoyalCourtContinuum.Projection.size_of_regular
#print axioms RoyalCourtContinuum.Projection.sampler_iff_size
#print axioms RoyalCourtContinuum.Projection.cover_iff_size
#print axioms RoyalCourtContinuum.Projection.finite_sampler_with_dependence
#print axioms RoyalCourtContinuum.Projection.finite_sampler
#print axioms RoyalCourtContinuum.Projection.sampler_with_windows_of_le
#print axioms RoyalCourtContinuum.Projection.sampler_of_le
#print axioms RoyalCourtContinuum.Projection.cover_of_separation
#print axioms RoyalCourtContinuum.Projection.size_of_separation
#print axioms RoyalCourtContinuum.Projection.window_iff_size
#print axioms RoyalCourtContinuum.Projection.universalOn_iff
#print axioms RoyalCourtContinuum.Projection.universal_iff_bounded
#print axioms RoyalCourtContinuum.Projection.universal_iff_size
#print axioms RoyalCourtContinuum.Projection.universal_iff_step
#print axioms RoyalCourtContinuum.Projection.universal_at_iff_step
#print axioms RoyalCourtContinuum.Projection.support_gt
#print axioms RoyalCourtContinuum.Projection.uniform_at_successor
#print axioms RoyalCourtContinuum.Projection.universal_above
#print axioms RoyalCourtContinuum.ROYAL_COURT_PROJECTION_AT
#print axioms RoyalCourtContinuum.ROYAL_COURT_FINITE_POINTWISE_AT
#print axioms RoyalCourtContinuum.ROYAL_COURT_ADJACENT_PROJECTIONS
#print axioms RoyalCourtContinuum.ROYAL_COURT_UNIVERSAL_PROJECTION_IFF_GCH
#print axioms RoyalCourtContinuum.ROYAL_COURT_REGULAR_SAMPLING
#print axioms RoyalCourtContinuum.ROYAL_COURT_SAMPLING_THRESHOLD
#print axioms RoyalCourtContinuum.ROYAL_COURT_WINDOW_IFF_NO_EXTRA_POINT
#print axioms RoyalCourtContinuum.ROYAL_COURT_LOCAL_GCH_IFF_SAMPLING
#print axioms RoyalCourtContinuum.ROYAL_COURT_LOCAL_GCH_IFF_WINDOW
#print axioms RoyalCourtContinuum.ROYAL_COURT_LOCAL_GCH_IFF_FINITE_COVER
#print axioms RoyalCourtContinuum.ROYAL_COURT_PROJECTION_OBSTRUCTION
#print axioms RoyalCourtContinuum.ROYAL_COURT_CH_IFF_FINITE_COVER
#print axioms RoyalCourtContinuum.ROYAL_COURT_FINITE_COVER_IFF_NO_OMEGA_TWO_PLUS_ONE
