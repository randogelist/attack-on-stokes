import RoyalCourtHistory.Spine.Symmetry
import RoyalCourtHistory.Spine.Spectrum
import RoyalCourtHistory.Spine.Descent
import RoyalCourtHistory.Spine.Avoid

/-! Revision 9. The source inputs are exposed as theorem arguments.
The proof of the embedding itself requires no length enumeration. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

/-- BX94. One free weak P point and infinitely many exact realizations suffice. -/
theorem ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING
    {p : Set Orbit} (hp : (InHistory p).Infinite) {L : Point} (hl : WeakP L) :
    ∃ G : Orbit ↪o Orbit, (∀ x, Realizes p (G x) ∧ x < G x) ∧
      (∀ x y, G x ≤ G y ↔ x ≤ y) ∧ (∀ x, ∃ z, x ≤ G z) := by
  let b := makeLadder hl (seedOfInfinite hp)
  refine ⟨embedding b hl,?_,?_,?_⟩
  · intro x
    exact ⟨lift_history b hl (fun _ => x),lift_strict b hl x⟩
  · exact lift_iff b hl
  · exact fun x => ⟨x,(lift_strict b hl x).le⟩

/-- The isomorphism has a cofinal subset of the prescribed history as codomain. -/
theorem ROYAL_COURT_HISTORY_ORDER_ISOMORPHISM
    {p : Set Orbit} (hp : (InHistory p).Infinite) {L : Point} (hl : WeakP L) :
    ∃ S : Set Orbit, S ⊆ InHistory p ∧ (∀ x, ∃ y ∈ S, x ≤ y) ∧
      Nonempty (Orbit ≃o ↥S) ∧ Nonempty (CourtClasses ≃o ↥S) := by
  obtain ⟨G,hG,_⟩ := ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING hp hl
  refine ⟨Set.range (fun x => G x),?_,?_,⟨ontoRange G⟩,⟨courtOrderIso.trans (ontoRange G)⟩⟩
  · rintro _ ⟨x,rfl⟩
    exact (hG x).1
  · exact fun x => ⟨G x,⟨x,rfl⟩,(hG x).2.le⟩

/-- The converse uses the strict growth of the embedded copy. -/
theorem ROYAL_COURT_HISTORY_IFF_INFINITE (p : Set Orbit) {L : Point} (hl : WeakP L) :
    (InHistory p).Infinite ↔
      ∃ G : Orbit ↪o Orbit, ∀ x, Realizes p (G x) ∧ x < G x := by
  constructor
  · intro hp
    obtain ⟨G,hG,_⟩ := ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING hp hl
    exact ⟨G,hG⟩
  · rintro ⟨G,hG⟩
    let a : ℕ → Orbit := Nat.rec (motive := fun _ => Orbit) (G (cls L)) (fun _ z => G z)
    have hmono : StrictMono a :=
      strictMono_nat_of_lt_succ (fun n => (hG (a n)).2)
    apply Set.infinite_of_injective_forall_mem hmono.injective
    intro n
    cases n with
    | zero => exact (hG (cls L)).1
    | succ k => exact (hG (a k)).1

/-- BX95. The order retraction is defined exactly on the union of the images. -/
theorem ROYAL_COURT_DISJOINT_COFINAL_COPIES
    {p : Set Orbit} (hp : (InHistory p).Infinite) (m : Markers) :
    ∃ G : Labels → Orbit ↪o Orbit, Copies p G ∧
      (∀ i x, cls (m.pt i) ≤ G i x) ∧
      ∃ R : UnionOf G → Orbit, StrictMono R ∧ ∀ i x, R (enter G i x) = x := by
  let b := makeLadder (m.weak ∅) (seedOfInfinite hp)
  have hc := family_copies b m
  refine ⟨family b m,hc,?_,recover (family b m),recover_strict hc,recover_enter hc⟩
  intro i x
  exact sum_outer (m.pt i) (fun n => prod x (b.d n))

/-- Cardinality of the entire symmetry quotient under the BX40 marker input. -/
theorem ROYAL_COURT_SYMMETRY_CARDINAL (m : Markers) :
    Cardinal.mk CourtClasses = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
  have ho : Cardinal.mk Orbit = Cardinal.mk Labels :=
    le_antisymm (Cardinal.mk_le_of_injective orbitCode_injective)
      (Cardinal.mk_le_of_injective (marker_injective m))
  exact (Cardinal.mk_congr asOrbit).trans (ho.trans labels_cardinal)

/-- Every infinite exact history has the same cardinality as the entire quotient. -/
theorem ROYAL_COURT_HISTORY_CARDINAL {p : Set Orbit}
    (hp : (InHistory p).Infinite) (m : Markers) :
    Cardinal.mk ↥(InHistory p) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
  obtain ⟨G,hG,_⟩ := ROYAL_COURT_DISJOINT_COFINAL_COPIES hp m
  exact (copies_cardinal hG (cls (m.pt ∅))).trans labels_cardinal

/-- Apply the simultaneous form of BX40 to the given family of bounds. -/
theorem ROYAL_COURT_COPIES_ABOVE {p : Set Orbit} (hp : (InHistory p).Infinite)
    (h40 : MarkerSupply) (B : Set Orbit) (hB : Cardinal.mk ↥B ≤ Cardinal.mk (Set ℕ)) :
    ∃ G : Labels → Orbit ↪o Orbit, Copies p G ∧
      (∀ i x, ∀ u ∈ B, u < G i x) ∧
      ∃ R : UnionOf G → Orbit, StrictMono R ∧ ∀ i x, R (enter G i x) = x := by
  obtain ⟨m,hm⟩ := h40 B hB
  obtain ⟨G,hG,hbound,hR⟩ := ROYAL_COURT_DISJOINT_COFINAL_COPIES hp m
  exact ⟨G,hG,fun i x u hu => lt_of_lt_of_le (hm i u hu) (hbound i x),hR⟩

/-- BX97. The domain uses comparison modulo L on nondecreasing sequences. -/
theorem ROYAL_COURT_SEQUENCE_COMPARISON
    {p : Set Orbit} (hp : (InHistory p).Infinite) {L : Point} (hl : WeakP L) :
    ∃ E : (ℕ → Orbit) → Orbit, (∀ x, Realizes p (E x)) ∧
      ∀ x y, Monotone x → (E x ≤ E y ↔ L.large (fun n => x n ≤ y n)) := by
  let b := makeLadder hl (seedOfInfinite hp)
  exact ⟨seqLift b L, lift_history b hl, fun _ y hx => seq_iff b hl hx y⟩

/-- A history lists exactly the proper suffixes at every earlier cut. -/
def Coherent {I : Type} [LinearOrder I] (s : I → Orbit) : Prop :=
  ∀ i t, Proper t (s i) ↔ ∃ j, j < i ∧ s j = t

/-- Only the infinite-realization consequence of BX70 is used here. -/
def HistorySupply (I : Type) [LinearOrder I] : Prop :=
  Order.cof I = Cardinal.aleph 1 →
    ∀ s : I → Orbit, Coherent s → (InHistory (Set.range s)).Infinite

/-- BX104, explicitly parameterized by the marker and history supplies.
The index type is any small well-order of the required cofinality. -/
theorem ROYAL_COURT_OMEGA_ONE_COPIES
    {I : Type} [LinearOrder I] [WellFoundedLT I] (hcof : Order.cof I = Cardinal.aleph 1)
    (s : I → Orbit) (hs : Coherent s) (h70 : HistorySupply I) (m : Markers) :
    ∃ G : Labels → Orbit ↪o Orbit, Copies (Set.range s) G ∧
      (∀ i x, cls (m.pt i) ≤ G i x) ∧
      ∃ R : UnionOf G → Orbit, StrictMono R ∧ ∀ i x, R (enter G i x) = x :=
  ROYAL_COURT_DISJOINT_COFINAL_COPIES (h70 hcof s hs) m

end
end RoyalCourtHistory
