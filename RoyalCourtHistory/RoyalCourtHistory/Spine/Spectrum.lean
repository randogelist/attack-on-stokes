import RoyalCourtHistory.Spine.Copies

/-! The two conclusions have different codomains. A cardinal calculation
concerns the whole set of realizations. An order isomorphism furnished by
an embedding has its image as codomain. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

/-- Classes of normalized binary colorings under mutual coordinate pullbacks. -/
def CourtClasses := ColorQuotient.Colors

def asOrbit : CourtClasses ≃ Orbit := ColorQuotient.equiv

theorem asOrbit_iff (x y : CourtClasses) :
    asOrbit x ≤ asOrbit y ↔ ColorQuotient.below NormalizedColor.point x y :=
  ColorQuotient.equiv_below_iff x y

instance : PartialOrder CourtClasses where
  le := ColorQuotient.below NormalizedColor.point
  le_refl x := (asOrbit_iff x x).mp le_rfl
  le_trans x y z h k :=
    (asOrbit_iff x z).mp (((asOrbit_iff x y).mpr h).trans ((asOrbit_iff y z).mpr k))
  le_antisymm x y h k := asOrbit.injective
    (le_antisymm ((asOrbit_iff x y).mpr h) ((asOrbit_iff y x).mpr k))

def courtOrderIso : CourtClasses ≃o Orbit where
  toEquiv := asOrbit
  map_rel_iff' := by
    intro x y
    exact asOrbit_iff x y

def orbitCode (x : Orbit) : Labels :=
  {S : Set ℕ | (rep x).large (fun n => n ∈ S)}

theorem orbitCode_injective : Function.Injective orbitCode := by
  intro x y he
  have hr : rep x = rep y := by
    apply Point.ext
    intro p
    change {n | p n} ∈ orbitCode x ↔ {n | p n} ∈ orbitCode y
    rw [he]
  exact (cls_rep x).symm.trans ((congrArg cls hr).trans (cls_rep y))

theorem labels_cardinal :
    Cardinal.mk Labels = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
  unfold Labels
  rw [Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat]

theorem marker_injective (m : Markers) : Function.Injective (fun i => cls (m.pt i)) := by
  intro i j h
  by_contra hn
  exact m.avoid hn (cls_eq.mp h).1

theorem copies_cardinal {p : Set Orbit} {G : Labels → Orbit ↪o Orbit}
    (h : Copies p G) (x : Orbit) : Cardinal.mk ↥(InHistory p) = Cardinal.mk Labels := by
  let e : Labels → ↥(InHistory p) := fun i => ⟨G i x,(h.1 i x).1⟩
  have he : Function.Injective e := by
    intro i j hij
    exact (h.2.1 i j x x (congrArg Subtype.val hij)).1
  exact le_antisymm ((Cardinal.mk_set_le (InHistory p)).trans
    (Cardinal.mk_le_of_injective orbitCode_injective)) (Cardinal.mk_le_of_injective he)

def ontoRange (G : Orbit ↪o Orbit) : Orbit ≃o Set.range (fun x => G x) where
  toFun x := ⟨G x,x,rfl⟩
  invFun y := Classical.choose y.property
  left_inv := by
    intro x
    apply G.injective
    exact Classical.choose_spec (show ∃ y, G y = G x from ⟨x,rfl⟩)
  right_inv := by
    intro y
    exact Subtype.ext (Classical.choose_spec y.property)
  map_rel_iff' := by
    intro x y
    change G x ≤ G y ↔ x ≤ y
    exact G.le_iff_le

/-- The version of BX40 with simultaneous lower bounds. -/
def MarkerSupply : Prop :=
  ∀ B : Set Orbit, Cardinal.mk ↥B ≤ Cardinal.mk (Set ℕ) →
    ∃ m : Markers, ∀ i, ∀ u ∈ B, u < cls (m.pt i)

end
end RoyalCourtHistory
