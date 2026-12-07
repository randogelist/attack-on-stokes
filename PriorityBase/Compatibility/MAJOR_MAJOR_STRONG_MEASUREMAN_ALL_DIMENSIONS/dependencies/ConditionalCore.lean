/-! # Logical assembly of the seven conditional Strong Measureman endpoints

Cases pair a dimension at least two with one of the two domains. The
viscosity type and the analytic predicates are supplied by the application.
-/

set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

inductive Domain where
  | torus
  | wholeSpace

abbrev Case := {d : Nat // 2 ≤ d} × Domain

namespace ConditionalCore

universe u v

/-- A raw witness realizes the datum within a finite budget. -/
def traceWithin {W : Type u} {D : Type v} (read : W → D) (cost : W → Nat)
    (budget : Nat) (datum : D) : Prop :=
  ∃ w, read w = datum ∧ cost w ≤ budget

theorem traceWithin_mono {W : Type u} {D : Type v} {read : W → D} {cost : W → Nat}
    {i j : Nat} {datum : D} (hij : i ≤ j) :
    traceWithin read cost i datum → traceWithin read cost j datum :=
  fun ⟨w, hw, hi⟩ => ⟨w, hw, Nat.le_trans hi hij⟩

/-- Every realized trace is admitted at the budget given by its own witness. -/
theorem exists_traceWithin_iff {W : Type u} {D : Type v} (read : W → D)
    (cost : W → Nat) (datum : D) :
    (∃ k, traceWithin read cost k datum) ↔ ∃ w, read w = datum :=
  ⟨fun ⟨_, w, hw, _⟩ => ⟨w, hw⟩,
   fun ⟨w, hw⟩ => ⟨cost w, w, hw, Nat.le_refl _⟩⟩

variable {V : Type u}
variable {windowRoute actionRoute frontier : Case → V → Prop}

/-- At each case and viscosity the supplied route determines which proof of
the frontier to use. The route may differ between cases and viscosities. -/
theorem frontierOfRoutes
    (byWindow : ∀ i ν, windowRoute i ν → frontier i ν)
    (byAction : ∀ i ν, actionRoute i ν → frontier i ν)
    (routes : ∀ i ν, windowRoute i ν ∨ actionRoute i ν) :
    ∀ i ν, frontier i ν :=
  fun i ν => (routes i ν).elim (byWindow i ν) (byAction i ν)

/-- Assemble the endpoint proofs with their declared dependencies. Finite
section exhaustion gives window mass; the two routes share mass transfer,
measurability and soundness. The frontier supplies both null exceptions. -/
theorem closureOfNodes
    {massTransfer exhaustion windowMass : Case → Prop}
    {measurable sound irregularNull gapNull : Case → V → Prop}
    (e0 : ∀ i, massTransfer i)
    (e1 : ∀ i, exhaustion i)
    (e2 : ∀ i, exhaustion i → windowMass i)
    (e3 : ∀ i ν, massTransfer i → windowMass i → measurable i ν → sound i ν →
      windowRoute i ν → frontier i ν)
    (e4 : ∀ i ν, massTransfer i → measurable i ν → sound i ν → actionRoute i ν → frontier i ν)
    (e5 : (∀ i ν, windowRoute i ν → frontier i ν) →
      (∀ i ν, actionRoute i ν → frontier i ν) →
      (∀ i ν, windowRoute i ν ∨ actionRoute i ν) → ∀ i ν, frontier i ν)
    (e6 : ∀ i ν, frontier i ν → irregularNull i ν ∧ gapNull i ν)
    (hm : ∀ i ν, measurable i ν) (hs : ∀ i ν, sound i ν)
    (routes : ∀ i ν, windowRoute i ν ∨ actionRoute i ν) :
    (∀ i ν, frontier i ν) ∧ ∀ i ν, irregularNull i ν ∧ gapNull i ν :=
  let all := e5
    (fun i ν => e3 i ν (e0 i) (e2 i (e1 i)) (hm i ν) (hs i ν))
    (fun i ν => e4 i ν (e0 i) (hm i ν) (hs i ν))
    routes
  ⟨all, fun i ν => e6 i ν (all i ν)⟩

end ConditionalCore
end StrongMeasureman.AllDimensions
