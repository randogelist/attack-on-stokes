import SCBConservation.Spine.Deduction

/-!
Finite local assumptions are coded as antecedents of a Hilbert theorem.
The head is the next assumption to discharge. Generalization over the
context uses the freshness condition on every local assumption.
-/

set_option autoImplicit false

namespace SCBConservation.Unconditional

def chain : List F → F → F
  | [], p => p
  | a :: Γ, p => chain Γ (a.imp p)

def Der (Γ : List F) (p : F) : Prop := Proves ZFC (chain Γ p)

namespace Der

variable {Γ Δ : List F} {p q : F}

theorem ded (h : Der (p :: Γ) q) : Der Γ (p.imp q) := h

theorem ofImp (h : Der Γ (p.imp q)) : Der (p :: Γ) q := h

private theorem liftAux (Γ : List F) :
    ∀ p : F, Proves ZFC p → Der Γ p := by
  induction Γ with
  | nil => exact fun _ h => h
  | cons a Γ ih =>
    intro p h
    have ha : Proves ZFC (a.imp p) := Proves.mp (Proves.k p a) h
    exact ofImp (Γ := Γ) (p := a) (q := p) (ih (a.imp p) ha)

theorem lift (h : Proves ZFC p) : Der Γ p := liftAux Γ p h

private theorem mpAux (Γ : List F) :
    ∀ p q : F, Der Γ (p.imp q) → Der Γ p → Der Γ q := by
  induction Γ with
  | nil =>
    intro p q h hp
    exact Proves.mp (T := ZFC) (p := p) (q := q) h hp
  | cons a Γ ih =>
    intro p q h hp
    have hs : Der Γ ((a.imp (p.imp q)).imp ((a.imp p).imp (a.imp q))) :=
      lift (Proves.s a p q)
    have h₁ : Der Γ (a.imp (p.imp q)) := ded h
    have h₂ : Der Γ (a.imp p) := ded hp
    have h₃ : Der Γ ((a.imp p).imp (a.imp q)) :=
      ih (a.imp (p.imp q)) ((a.imp p).imp (a.imp q)) hs h₁
    exact ofImp (Γ := Γ) (p := a) (q := q) (ih (a.imp p) (a.imp q) h₃ h₂)

theorem mp (h : Der Γ (p.imp q)) (hp : Der Γ p) : Der Γ q :=
  mpAux Γ p q h hp

theorem cons (h : Der Γ p) (a : F) : Der (a :: Γ) p :=
  ofImp (Γ := Γ) (p := a) (q := p)
    (mp (p := p) (q := a.imp p) (lift (Proves.k p a)) h)

theorem mem (hp : p ∈ Γ) : Der Γ p := by
  induction Γ with
  | nil => cases hp
  | cons a Γ ih =>
    rcases List.mem_cons.mp hp with he | ht
    · subst a
      exact ofImp (Γ := Γ) (p := p) (q := p) (lift (Proves.identity ZFC p))
    · exact cons (ih ht) a

/-- Inclusion suffices, so permutations and repeated hypotheses are allowed. -/
theorem weaken (h : Der Γ p) (e : ∀ a ∈ Γ, a ∈ Δ) : Der Δ p := by
  induction Γ generalizing p with
  | nil => exact lift (Γ := Δ) (p := p) h
  | cons a Γ ih =>
    have et : ∀ b ∈ Γ, b ∈ Δ := fun b hb => e b (List.mem_cons.mpr (Or.inr hb))
    have ha : Der Δ a := mem (e a (List.mem_cons.mpr (Or.inl rfl)))
    have hd : Der Δ (a.imp p) := ih (p := a.imp p) (ded h) et
    exact mp hd ha

/-- Pull a quantifier across the discharged antecedents using distribution
and the fresh-antecedent scheme. -/
theorem gen (i : ℕ) (h : Der Γ p) (hf : ∀ a ∈ Γ, ¬ F.free i a) :
    Der Γ (.all i p) := by
  induction Γ generalizing p with
  | nil => exact Proves.gen (T := ZFC) i (p := p) h
  | cons a Γ ih =>
    have ha : ¬ F.free i a := hf a (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ b ∈ Γ, ¬ F.free i b :=
      fun b hb => hf b (List.mem_cons.mpr (Or.inr hb))
    have h₁ : Der Γ (F.all i (a.imp p)) := ih (p := a.imp p) (ded h) ht
    have h₂ : Der Γ ((F.all i a).imp (F.all i p)) :=
      mp (p := F.all i (a.imp p)) (q := (F.all i a).imp (F.all i p))
        (lift (Proves.dist i a p)) h₁
    have h₃ : Der (a :: Γ) (F.all i a) :=
      ofImp (Γ := Γ) (p := a) (q := F.all i a) (lift (Proves.constAll i a ha))
    exact mp (cons h₂ a) h₃

theorem dne (h : Der Γ p.neg.neg) : Der Γ p :=
  mp (p := p.neg.neg) (q := p) (lift (Proves.classicalDN p)) h

theorem «exfalso» (h : Der Γ .bot) (p : F) : Der Γ p :=
  dne (Γ := Γ) (p := p) (ded (Γ := Γ) (p := p.neg) (q := .bot) (cons h p.neg))

end Der
end SCBConservation.Unconditional
