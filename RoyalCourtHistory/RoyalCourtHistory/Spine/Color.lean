import RoyalCourtHistory.Spine.Point

set_option autoImplicit false

namespace RoyalCourtHistory
noncomputable section

/-! The binary cube is the space of predicates on ℕ. A true proposition
means bit one. Each coordinate of a mixed triple sees both bits. -/

def MixedBits (a b c : Prop) : Prop :=
  ¬ (a ∧ b ∧ c) ∧ ¬ (¬ a ∧ ¬ b ∧ ¬ c)

def MixedTriple (A B C : ℕ → Prop) : Prop :=
  ∀ n, MixedBits (A n) (B n) (C n)

def Admissible (c : (ℕ → Prop) → Prop) : Prop :=
  ∀ A B C, MixedTriple A B C → MixedBits (c A) (c B) (c C)

structure NormalizedColor where
  bit : (ℕ → Prop) → Prop
  zero : ¬ bit (fun _ => False)
  admissible : Admissible bit

/-- Repeated entries are allowed in the relation. -/
theorem mixedBits_repeat_iff (a b : Prop) :
    MixedBits a a b ↔ (b ↔ ¬ a) := by
  constructor
  · intro h
    exact ⟨fun hb ha => h.1 ⟨ha, ha, hb⟩,
      fun hna => Classical.byContradiction fun hnb => h.2 ⟨hna, hna, hnb⟩⟩
  · intro h
    exact ⟨fun t => h.mp t.2.2 t.1, fun t => t.2.2 (h.mpr t.1)⟩

theorem Admissible.neg {c : (ℕ → Prop) → Prop} (hc : Admissible c) (A : ℕ → Prop) :
    c (fun n => ¬ A n) ↔ ¬ c A := by
  apply (mixedBits_repeat_iff _ _).mp
  apply hc A A (fun n => ¬ A n)
  intro n
  exact (mixedBits_repeat_iff _ _).mpr Iff.rfl

theorem Admissible.both {c : (ℕ → Prop) → Prop} (hc : Admissible c)
    {A B : ℕ → Prop} (ha : c A) (hb : c B) : c (fun n => A n ∧ B n) := by
  have hm : MixedTriple A B (fun n => ¬ (A n ∧ B n)) :=
    fun _ => ⟨fun t => t.2.2 ⟨t.1, t.2.1⟩, fun t => t.2.2 (fun p => t.1 p.1)⟩
  by_contra hn
  exact (hc A B _ hm).1 ⟨ha, hb, (hc.neg (fun n => A n ∧ B n)).mpr hn⟩

theorem NormalizedColor.mono (c : NormalizedColor) {A B : ℕ → Prop}
    (ha : c.bit A) (hsub : ∀ n, A n → B n) : c.bit B := by
  by_contra hb
  have hi := c.admissible.both ha ((c.admissible.neg B).mpr hb)
  have he : (fun n => A n ∧ ¬ B n) = (fun _ => False) :=
    funext fun n => propext ⟨fun t => t.2 (hsub n t.1), False.elim⟩
  rw [he] at hi
  exact c.zero hi

def NormalizedColor.point (c : NormalizedColor) : Point where
  large := c.bit
  all := c.mono ((c.admissible.neg (fun _ => False)).mpr c.zero) (fun _ _ => True.intro)
  mono := fun {_p _q} ha hs => c.mono ha hs
  both := fun {_p _q} ha hb => c.admissible.both ha hb
  neg := c.admissible.neg

theorem Point.admissible (U : Point) : Admissible U.large := by
  intro A B C hm
  constructor
  · intro t
    obtain ⟨n, hn⟩ := U.witness (U.both t.1 (U.both t.2.1 t.2.2))
    exact (hm n).1 hn
  · intro t
    obtain ⟨n, hn⟩ := U.witness (U.both ((U.neg A).mpr t.1)
      (U.both ((U.neg B).mpr t.2.1) ((U.neg C).mpr t.2.2)))
    exact (hm n).2 hn

def Point.color (U : Point) : NormalizedColor where
  bit := U.large
  zero := by
    intro h
    obtain ⟨_, hn⟩ := U.witness h
    exact hn
  admissible := U.admissible

/-- The bijection preserves every bit by definition. -/
def normalizedColorEquiv : NormalizedColor ≃ Point where
  toFun := NormalizedColor.point
  invFun := Point.color
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem ROYAL_COURT_ULTRAFILTER_CLASSIFICATION (c : (ℕ → Prop) → Prop) :
    (¬ c (fun _ => False) ∧ Admissible c) ↔
      ∃! U : Point, ∀ A, c A ↔ U.large A := by
  constructor
  · rintro ⟨h0, hc⟩
    let d : NormalizedColor := ⟨c, h0, hc⟩
    exact ⟨d.point, fun _ => Iff.rfl, fun _ h => Point.ext (fun A => (h A).symm)⟩
  · rintro ⟨U, hU, _⟩
    have he : c = U.large := funext fun A => propext (hU A)
    rw [he]
    exact ⟨U.color.zero, U.admissible⟩

/-- The same classification for literal Boolean outputs. -/
theorem bool_color_classification (c : (ℕ → Prop) → Bool) :
    (c (fun _ => False) = false ∧ Admissible (fun A => c A = true)) ↔
      ∃! U : Point, ∀ A, c A = true ↔ U.large A := by
  have hz : c (fun _ => False) = false ↔ ¬ (c (fun _ => False) = true) := by
    cases c (fun _ => False) <;> simp
  rw [hz]
  exact ROYAL_COURT_ULTRAFILTER_CLASSIFICATION (fun A => c A = true)

/-- A pullback on subsets reads coordinate f i at output i. -/
def ColorPull (source : NormalizedColor) (f : ℕ → ℕ) (target : NormalizedColor) : Prop :=
  ∀ A : ℕ → Prop, target.bit A ↔ source.bit (fun i => A (f i))

def ColorRK (target source : NormalizedColor) : Prop :=
  ∃ f, ColorPull source f target

theorem colorPull_iff_push (source : NormalizedColor) (f : ℕ → ℕ)
    (target : NormalizedColor) :
    ColorPull source f target ↔ Push source.point f target.point :=
  Iff.rfl

theorem colorRK_iff_rk (target source : NormalizedColor) :
    ColorRK target source ↔ RK target.point source.point :=
  Iff.rfl

theorem colorPull_image (source : NormalizedColor) (f : ℕ → ℕ) :
    ColorPull source f (image source.point f).color :=
  fun _ => Iff.rfl

/-! Descend the bijection to mutual reductions. On colors, both
directions of this relation are explicitly witnessed by pullbacks. -/

namespace ColorQuotient

def mutualSetoid {α : Type} (p : α → Point) : Setoid α where
  r x y := RK (p x) (p y) ∧ RK (p y) (p x)
  iseqv := by
    constructor
    · intro x
      exact ⟨RK.refl (p x), RK.refl (p x)⟩
    · intro x y h
      exact ⟨h.2, h.1⟩
    · intro x y z h k
      exact ⟨h.1.trans k.1, k.2.trans h.2⟩

abbrev Colors := Quotient (mutualSetoid NormalizedColor.point)
abbrev Points := Quotient (mutualSetoid (id : Point → Point))

theorem mutual_colors_iff (c d : NormalizedColor) :
    (mutualSetoid NormalizedColor.point).r c d ↔ ColorRK c d ∧ ColorRK d c :=
  Iff.rfl

def below {α : Type} (p : α → Point) (x y : Quotient (mutualSetoid p)) : Prop :=
  Quotient.liftOn₂ x y (fun a b => RK (p a) (p b)) (by
    intro a b a' b' h k
    exact propext ⟨fun t => RK.trans h.2 (RK.trans t k.1),
      fun t => RK.trans h.1 (RK.trans t k.2)⟩)

def equiv : Colors ≃ Points where
  toFun := Quotient.lift (fun c : NormalizedColor => Quotient.mk (mutualSetoid id) c.point)
    (by
      intro a b h
      apply Quotient.sound
      exact h)
  invFun := Quotient.lift (fun U : Point => Quotient.mk (mutualSetoid NormalizedColor.point) U.color)
    (by
      intro a b h
      apply Quotient.sound
      exact h)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro c
    rfl
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro U
    rfl

theorem equiv_below_iff (x y : Colors) :
    below id (equiv x) (equiv y) ↔ below NormalizedColor.point x y := by
  refine Quotient.inductionOn x ?_
  intro c
  refine Quotient.inductionOn y ?_
  intro d
  exact Iff.rfl

end ColorQuotient
end
end RoyalCourtHistory
