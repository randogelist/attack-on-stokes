import RoyalCourtHistory.Supply.Bounds

/-! The full statement on the symmetry quotient itself.
Only the definition of the right-factor relation uses the RK presentation. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section
open scoped Cardinal

variable {I : Type} [LinearOrder I]

def CourtProper (x y : CourtClasses) : Prop :=
  Proper (courtOrderIso x) (courtOrderIso y)

def CourtCoherent (s : I → CourtClasses) : Prop :=
  ∀ i t, CourtProper t (s i) ↔ ∃ j, j < i ∧ s j = t

def CourtRealizes (p : Set CourtClasses) (x : CourtClasses) : Prop :=
  ∀ t, t ∈ p ↔ CourtProper t x

abbrev CourtUnion (E : Labels → CourtClasses ↪o CourtClasses) :=
  {z : CourtClasses // ∃ i x, E i x = z}

def courtEnter (E : Labels → CourtClasses ↪o CourtClasses) (i : Labels)
    (x : CourtClasses) : CourtUnion E := ⟨E i x,i,x,rfl⟩

/-- Each section preserves and reflects order, strictly increases its input,
and realizes precisely p. Distinct sections are disjoint. The same strictly
increasing left inverse works on the union of all their ranges. -/
def CourtCopiesAbove (p B : Set CourtClasses) : Prop :=
  ∃ E : Labels → CourtClasses ↪o CourtClasses,
    (∀ i x, CourtRealizes p (E i x) ∧ x < E i x) ∧
    (∀ i x, ∀ b ∈ B, b < E i x) ∧
    (∀ i j x y, E i x = E j y → i = j ∧ x = y) ∧
    (∀ i j x y, i ≠ j → E i x ≤ E j y → x < y) ∧
    (∀ i x, ∃ y, x ≤ E i y) ∧
    ∃ R : CourtUnion E → CourtClasses, StrictMono R ∧
      ∀ i x, R (courtEnter E i x) = x

namespace CourtTransport

theorem coherent {s : I → CourtClasses} (hs : CourtCoherent s) :
    Coherent (fun i => courtOrderIso (s i)) := by
  intro i t
  obtain ⟨x,rfl⟩ := courtOrderIso.surjective t
  change CourtProper x (s i) ↔ ∃ j, j < i ∧ courtOrderIso (s j) = courtOrderIso x
  rw [hs i x]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j,hj,congrArg courtOrderIso h⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨j,hj,courtOrderIso.injective h⟩

def conjugate (g : Orbit ↪o Orbit) : CourtClasses ↪o CourtClasses where
  toFun x := courtOrderIso.symm (g (courtOrderIso x))
  inj' := by
    intro x y he
    exact courtOrderIso.injective (g.injective (courtOrderIso.symm.injective he))
  map_rel_iff' := by
    intro x y
    exact courtOrderIso.symm.le_iff_le.trans (g.le_iff_le.trans courtOrderIso.le_iff_le)

theorem conjugate_apply (g : Orbit ↪o Orbit) (x : CourtClasses) :
    courtOrderIso (conjugate g x) = g (courtOrderIso x) :=
  courtOrderIso.apply_symm_apply _

/-- The transported element carries a proof of membership in the original
union. The inverse never requires an extension to unrelated classes. -/
def toUnion (G : Labels → Orbit ↪o Orbit) (z : CourtUnion (fun i => conjugate (G i))) :
    UnionOf G := by
  refine ⟨courtOrderIso z.val,?_⟩
  obtain ⟨i,x,h⟩ := z.property
  exact ⟨i,courtOrderIso x,(conjugate_apply (G i) x).symm.trans (congrArg courtOrderIso h)⟩

theorem transport {p B : Set CourtClasses} {G : Labels → Orbit ↪o Orbit}
    (hg : Copies (courtOrderIso '' p) G)
    (high : ∀ i x, ∀ u ∈ courtOrderIso '' B, u < G i x)
    (R : UnionOf G → Orbit) (hr : StrictMono R)
    (hinv : ∀ i x, R (enter G i x) = x) : CourtCopiesAbove p B := by
  let E (i : Labels) := conjugate (G i)
  have he (i : Labels) (x : CourtClasses) : courtOrderIso (E i x) = G i (courtOrderIso x) :=
    conjugate_apply (G i) x
  have grow (i : Labels) (x : CourtClasses) : x < E i x := by
    apply courtOrderIso.lt_iff_lt.mp
    rw [he]
    exact (hg.1 i (courtOrderIso x)).2
  refine ⟨E,?_,?_,?_,?_,fun i x => ⟨x,(grow i x).le⟩,
    fun z => courtOrderIso.symm (R (toUnion G z)),?_,?_⟩
  · intro i x
    refine ⟨?_,grow i x⟩
    intro t
    change t ∈ p ↔ Proper (courtOrderIso t) (courtOrderIso (E i x))
    rw [he, ← (hg.1 i (courtOrderIso x)).1 (courtOrderIso t)]
    constructor
    · exact fun ht => ⟨t,ht,rfl⟩
    · rintro ⟨y,hy,hy'⟩
      exact courtOrderIso.injective hy' ▸ hy
  · intro i x b hb
    apply courtOrderIso.lt_iff_lt.mp
    rw [he]
    exact high i (courtOrderIso x) (courtOrderIso b) ⟨b,hb,rfl⟩
  · intro i j x y h
    have e := congrArg courtOrderIso h
    rw [he,he] at e
    obtain ⟨hij,hxy⟩ := hg.2.1 i j _ _ e
    exact ⟨hij,courtOrderIso.injective hxy⟩
  · intro i j x y hij h
    have e := courtOrderIso.le_iff_le.mpr h
    rw [he,he] at e
    exact courtOrderIso.lt_iff_lt.mp (hg.2.2.1 i j _ _ hij e)
  · intro u v huv
    have hu : u.val < v.val := huv
    have ht : toUnion G u < toUnion G v := courtOrderIso.strictMono hu
    exact courtOrderIso.symm.strictMono (hr ht)
  · intro i x
    have hx : toUnion G (courtEnter E i x) = enter G i (courtOrderIso x) :=
      Subtype.ext (he i x)
    change courtOrderIso.symm (R (toUnion G (courtEnter E i x))) = x
    rw [hx,hinv,courtOrderIso.symm_apply_apply]

end CourtTransport

/-- BX104 on symmetry classes. The size restriction is necessary even for
one common upper bound. Sufficiency uses the two supply constructions. -/
theorem ROYAL_COURT_FULL_HISTORY_ORDER_EMBEDDING_ZFC
    (hc : Order.cof I = Cardinal.aleph 1) (s : I → CourtClasses)
    (hs : CourtCoherent s) (B : Set CourtClasses) :
    CourtCopiesAbove (Set.range s) B ↔ #B ≤ 𝔠 := by
  constructor
  · rintro ⟨E,_,high,_⟩
    let x := courtOrderIso.symm (cls (Supply.principalAt 0))
    have h : #(courtOrderIso '' B) ≤ 𝔠 := by
      apply Supply.cone_bound _ (courtOrderIso (E ∅ x))
      rintro _ ⟨b,hb,rfl⟩
      exact (courtOrderIso.strictMono (high ∅ x b hb)).le
    exact (Cardinal.mk_image_eq (s := B) courtOrderIso.injective).symm.trans_le h
  · intro hb
    have hB : #(courtOrderIso '' B) ≤ #(Set ℕ) :=
      Cardinal.mk_image_le.trans (hb.trans_eq Cardinal.mk_set_nat.symm)
    obtain ⟨G,hg,high,R,hr,hinv⟩ :=
      ROYAL_COURT_OMEGA_ONE_COPIES_ABOVE hc (fun i => courtOrderIso (s i))
        (CourtTransport.coherent hs) (courtOrderIso '' B) hB
    have eq : Set.range (fun i => courtOrderIso (s i)) = courtOrderIso '' Set.range s := by
      apply Set.ext
      intro y
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨s i,⟨i,rfl⟩,rfl⟩
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
    rw [eq] at hg
    exact CourtTransport.transport hg high R hr hinv

end
end RoyalCourtHistory
