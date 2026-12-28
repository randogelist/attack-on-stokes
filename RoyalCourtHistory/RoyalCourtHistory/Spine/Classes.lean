import RoyalCourtHistory.Spine.Color
import RoyalCourtHistory.Spine.Diagonal

/-! The quotient by mutual maps. Its order compares actual maps on representatives. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

def Orbit := ColorQuotient.Points

def cls (U : Point) : Orbit :=
  Quotient.mk (ColorQuotient.mutualSetoid (id : Point → Point)) U

theorem has_rep (x : Orbit) : ∃ U, cls U = x := by
  exact Quotient.exists_rep (s := ColorQuotient.mutualSetoid (id : Point → Point)) x

def rep (x : Orbit) : Point := Classical.choose (has_rep x)

@[simp] theorem cls_rep (x : Orbit) : cls (rep x) = x := Classical.choose_spec (has_rep x)

def orbitLE (x y : Orbit) : Prop := ColorQuotient.below id x y

instance : PartialOrder Orbit where
  le := orbitLE
  le_refl := by
    intro x
    obtain ⟨U,rfl⟩ := has_rep x
    exact RK.refl U
  le_trans := by
    intro x y z
    obtain ⟨U,rfl⟩ := has_rep x
    obtain ⟨V,rfl⟩ := has_rep y
    obtain ⟨W,rfl⟩ := has_rep z
    exact fun h k => RK.trans (U := U) (V := V) (W := W) h k
  le_antisymm := by
    intro x y
    obtain ⟨U,rfl⟩ := has_rep x
    obtain ⟨V,rfl⟩ := has_rep y
    intro h k
    exact Quotient.sound (s := ColorQuotient.mutualSetoid (id : Point → Point))
      (a := U) (b := V) ⟨h,k⟩

theorem cls_le {U V : Point} : cls U ≤ cls V ↔ RK U V := Iff.rfl

theorem cls_eq {U V : Point} : cls U = cls V ↔ RK U V ∧ RK V U :=
  ⟨fun h => ⟨cls_le.mp h.le, cls_le.mp h.ge⟩,
    fun h => le_antisymm (cls_le.mpr h.1) (cls_le.mpr h.2)⟩

theorem rep_le {x y : Orbit} : x ≤ y ↔ RK (rep x) (rep y) := by
  rw [← cls_le, cls_rep, cls_rep]

theorem color_order (c d : NormalizedColor) :
    cls c.point ≤ cls d.point ↔ ColorRK c d := Iff.rfl

theorem rows_mono {L : Point} {A B : ℕ → Point}
    (h : L.large (fun n => RK (A n) (B n))) : RK (rows L A) (rows L B) := by
  obtain ⟨f,hf⟩ := L.choose_ae (r := fun i g => Push (B i) g (A i)) h
  refine ⟨fun m => pack (fst m) (f (fst m) (snd m)), ?_⟩
  intro p
  change L.large (fun i => (A i).large (fun k => p (pack i k))) ↔
    L.large (fun i => (B i).large (fun k =>
      p (pack (fst (pack i k)) (f (fst (pack i k)) (snd (pack i k))))))
  simp only [fst_pack, snd_pack]
  exact L.congr (L.mono hf (fun i hi => hi (fun k => p (pack i k))))

theorem rows_lower {L U : Point} {B : ℕ → Point}
    (h : L.large (fun n => RK U (B n))) : RK U (rows L B) := by
  have ka : RK U (rows L (fun _ => U)) := ⟨snd,tensor_snd L U⟩
  exact ka.trans (rows_mono (A := fun _ => U) h)

theorem tensor_mono {U V A B : Point} (h : RK U V) (k : RK A B) :
    RK (tensor U A) (tensor V B) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨fun m => pack (f (fst m)) (g (snd m)), ?_⟩
  intro p
  change U.large (fun i => A.large (fun j => p (pack i j))) ↔
    V.large (fun i => B.large (fun j =>
      p (pack (f (fst (pack i j))) (g (snd (pack i j))))))
  simp only [fst_pack, snd_pack]
  exact (hf _).trans (V.congr (V.of_forall (fun i => hg (fun j => p (pack (f i) j)))))

def prod (x y : Orbit) : Orbit := cls (tensor (rep x) (rep y))

theorem prod_mono {x y a b : Orbit} (h : x ≤ y) (k : a ≤ b) : prod x a ≤ prod y b :=
  tensor_mono (rep_le.mp h) (rep_le.mp k)

theorem prod_cls (U V : Point) : prod (cls U) (cls V) = cls (tensor U V) := by
  have u := cls_eq.mp (cls_rep (cls U))
  have v := cls_eq.mp (cls_rep (cls V))
  exact cls_eq.mpr ⟨tensor_mono u.1 v.1, tensor_mono u.2 v.2⟩

theorem le_prod (x y : Orbit) : x ≤ prod x y := by
  obtain ⟨U,rfl⟩ := has_rep x
  obtain ⟨V,rfl⟩ := has_rep y
  rw [prod_cls]
  exact cls_le.mpr ⟨fst, rows_fst U (fun _ => V)⟩

theorem prod_lt_of_free (x : Orbit) {U : Point} (hu : Free U) :
    x < prod x (cls U) := by
  obtain ⟨V,rfl⟩ := has_rep x
  refine lt_of_le_not_ge (le_prod _ _) ?_
  rw [prod_cls]
  exact tensor_not_left V hu

theorem cancel_right {x y b : Orbit} (h : prod x b ≤ prod y b) : x ≤ y :=
  rep_le.mpr (rk_right_cancel (U := rep x) (V := rep y) (B := rep b) h)

def sumType (L : Point) (a : ℕ → Orbit) : Orbit := cls (rows L (fun i => rep (a i)))

theorem sum_mono {L : Point} {a b : ℕ → Orbit} (h : L.large (fun i => a i ≤ b i)) :
    sumType L a ≤ sumType L b :=
  rows_mono (A := fun i => rep (a i)) (B := fun i => rep (b i))
    (L.mono h (fun _ hi => rep_le.mp hi))

theorem sum_lower {L : Point} {x : Orbit} {a : ℕ → Orbit}
    (h : L.large (fun i => x ≤ a i)) : x ≤ sumType L a := by
  have hh : cls (rep x) ≤ sumType L a :=
    rows_lower (U := rep x) (B := fun i => rep (a i))
      (L.mono h (fun _ hi => rep_le.mp hi))
  rwa [cls_rep] at hh

theorem sum_cls (L : Point) (A : ℕ → Point) :
    sumType L (fun i => cls (A i)) = cls (rows L A) := by
  apply cls_eq.mpr
  constructor
  · exact rows_mono (L.of_forall (fun i => (cls_eq.mp (cls_rep (cls (A i)))).1))
  · exact rows_mono (L.of_forall (fun i => (cls_eq.mp (cls_rep (cls (A i)))).2))

theorem sum_outer (L : Point) (a : ℕ → Orbit) : cls L ≤ sumType L a :=
  cls_le.mpr ⟨fst,rows_fst L (fun i => rep (a i))⟩

end
end RoyalCourtHistory
