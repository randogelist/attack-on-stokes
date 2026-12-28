import RoyalCourtHistory.BX40
import RoyalCourtHistory.Supply.Exact

/-! BX70. A family of exact realizations at cofinality ℵ₁.
Only the cofinality of the input linear order is used in the construction. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

open Supply
variable {I : Type} [LinearOrder I]

/-- The full antichain statement, before taking its infinite subset. -/
theorem BX70_antichain (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → Orbit) (hs : Coherent s) (B : Set Orbit)
    (hB : Cardinal.mk ↥B ≤ Cardinal.mk (Set ℕ)) :
    ∃ F : Labels → Orbit, (∀ x, Realizes (Set.range s) (F x)) ∧
      (∀ ⦃x y⦄, x ≠ y → ¬ F x ≤ F y) ∧ (∀ x, ∀ u ∈ B, u < F x) := by
  let T := tower (thin hc) s hs
  obtain ⟨K,hlift,hull⟩ := lift_rule T
  obtain ⟨W,hw,_,sep,avoid,high⟩ := construct fst K hlift B hB
  refine ⟨fun x => cls (W x),?_,?_,high⟩
  · intro x
    exact exact_history hs T (hull _ (hw x)) (sep x)
  · intro x y hxy hle
    exact avoid hxy (cls_le.mp hle)

/-- This discharges the original r1 input. -/
theorem BX70 (I : Type) [LinearOrder I] : HistorySupply I := by
  intro hc s hs
  obtain ⟨F,hF,ha,_⟩ := BX70_antichain hc s hs ∅ empty_bounds
  have hi : Function.Injective F := by
    intro x y he
    by_contra hn
    exact ha hn he.le
  let g (n : ℕ) : Labels := {({n} : Set ℕ)}
  have hg : Function.Injective g := by
    intro n k he
    have e : ({n} : Set ℕ) = {k} := Set.singleton_injective he
    exact Set.singleton_injective e
  exact Set.infinite_of_injective_forall_mem (hi.comp hg) (fun n => hF (g n))

theorem ROYAL_COURT_OMEGA_ONE_CARDINAL (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → Orbit) (hs : Coherent s) :
    Cardinal.mk ↥(InHistory (Set.range s)) =
      (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
  obtain ⟨m⟩ := BX40_markers
  exact ROYAL_COURT_HISTORY_CARDINAL (BX70 I hc s hs) m

theorem ROYAL_COURT_OMEGA_ONE_ORDER_ISOMORPHISM (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → Orbit) (hs : Coherent s) :
    ∃ S : Set Orbit, S ⊆ InHistory (Set.range s) ∧ (∀ x, ∃ y ∈ S, x ≤ y) ∧
      Nonempty (Orbit ≃o ↥S) ∧ Nonempty (CourtClasses ≃o ↥S) := by
  obtain ⟨m⟩ := BX40_markers
  exact ROYAL_COURT_HISTORY_ORDER_ISOMORPHISM (BX70 I hc s hs) (m.weak ∅)

/-- The simultaneous lower-bound version. Each section is strictly above
each prescribed bound at every input. The inverse is common on the union. -/
theorem ROYAL_COURT_OMEGA_ONE_COPIES_ABOVE (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → Orbit) (hs : Coherent s) (B : Set Orbit)
    (hB : Cardinal.mk ↥B ≤ Cardinal.mk (Set ℕ)) :
    ∃ G : Labels → Orbit ↪o Orbit, Copies (Set.range s) G ∧
      (∀ i x, ∀ u ∈ B, u < G i x) ∧
      ∃ R : UnionOf G → Orbit, StrictMono R ∧ ∀ i x, R (enter G i x) = x :=
  ROYAL_COURT_COPIES_ABOVE (BX70 I hc s hs) BX40 B hB

/-- Both inputs are available under linearity and the cofinality hypothesis.
Only the chosen cofinal sequence needs a well-ordered index. -/
theorem ROYAL_COURT_OMEGA_ONE_COPIES_ZFC
    (hc : Order.cof I = Cardinal.aleph 1) (s : I → Orbit) (hs : Coherent s) :
    ∃ G : Labels → Orbit ↪o Orbit, Copies (Set.range s) G ∧
      ∃ R : UnionOf G → Orbit, StrictMono R ∧ ∀ i x, R (enter G i x) = x := by
  obtain ⟨m⟩ := BX40_markers
  obtain ⟨G,hG,_,hR⟩ :=
    ROYAL_COURT_DISJOINT_COFINAL_COPIES (BX70 I hc s hs) m
  exact ⟨G,hG,hR⟩

end
end RoyalCourtHistory
