import SCBConservation.Unconditional.Spine.Rules
import SCBConservation.Unconditional.Spine.Names

/-!
One finite extension decides a formula, gives a counterexample name
when its universal closure fails, and adds a capture-free name equal
to a prescribed variable. All three steps preserve syntactic consistency.
-/

set_option autoImplicit false

namespace SCBConservation.Unconditional

def Cons (Γ : List F) : Prop := ¬ Der Γ .bot

private theorem decide_formula {Γ : List F} (h : Cons Γ) (p : F) :
    ∃ Δ : List F, Cons Δ ∧ (∀ a ∈ Γ, a ∈ Δ) ∧ (Der Δ p ∨ Der Δ p.neg) := by
  classical
  by_cases hc : Cons (p :: Γ)
  · refine ⟨p :: Γ, hc, fun a ha => List.mem_cons.mpr (Or.inr ha), Or.inl ?_⟩
    exact Der.mem (List.mem_cons.mpr (Or.inl rfl))
  · have hb : Der (p :: Γ) .bot := Classical.byContradiction hc
    exact ⟨Γ, h, fun _ ha => ha, Or.inr (Der.ded (Γ := Γ) (p := p) (q := .bot) hb)⟩

private theorem subVar_avoids (x y j : ℕ) (h : x ≠ y) : x ≠ F.subVar x y j := by
  unfold F.subVar
  by_cases he : j = x
  · rw [if_pos he]
    exact h
  · rw [if_neg he]
    exact Ne.symm he

private theorem sub_avoids (x y : ℕ) (p : F) (h : x ≠ y) :
    ¬ F.free x (F.sub x y p) := by
  induction p with
  | bot => exact fun hf => hf
  | eqv a b =>
    rw [F.sub, F.free]
    exact fun hf => hf.elim (subVar_avoids x y a h) (subVar_avoids x y b h)
  | mem a b =>
    rw [F.sub, F.free]
    exact fun hf => hf.elim (subVar_avoids x y a h) (subVar_avoids x y b h)
  | imp p q ihp ihq =>
    rw [F.sub, F.free]
    exact fun hf => hf.elim ihp ihq
  | all j p ih =>
    rw [F.sub]
    by_cases he : x = j
    · rw [if_pos he, F.free]
      exact fun hf => hf.1 he
    · rw [if_neg he, F.free]
      exact fun hf => ih hf.2

/-- Only the fresh variable k is generalized in Γ. The generalization at i
is applied to a theorem with no local assumptions, since i may occur in Γ. -/
private theorem all_from_fresh_instance {Γ : List F} {p : F} {i k : ℕ}
    (hik : i ≠ k) (hc : ∀ a ∈ Γ, ¬ F.free k a) (hf : ¬ F.free k p)
    (ok : F.safe i k p) (hp : Der Γ (F.sub i k p)) : Der Γ (.all i p) := by
  let b := F.all k (F.sub i k p)
  have hb : Der Γ b := Der.gen k hp hc
  have hbi : ¬ F.free i b := by
    change ¬ (i ≠ k ∧ F.free i (F.sub i k p))
    exact fun h => sub_avoids i k p hik h.2
  obtain ⟨hsafe, heq⟩ := reverse_sub (x := i) (y := k) (p := p) hik hf ok
  have hbp : Proves ZFC (b.imp p) := by
    have hs := Proves.spec (T := ZFC) k i (F.sub i k p) hsafe
    rw [heq] at hs
    exact hs
  have hall : Proves ZFC ((F.all i b).imp (F.all i p)) :=
    Proves.mp (Proves.dist i b p) (Proves.gen i hbp)
  have hi : Der Γ (.all i b) :=
    Der.mp (p := b) (q := .all i b) (Der.lift (Proves.constAll i b hbi)) hb
  exact Der.mp (p := .all i b) (q := .all i p) (Der.lift hall) hi

private theorem witness_formula {Γ : List F} (h : Cons Γ) (p : F) (i : ℕ) :
    ∃ Δ : List F, Cons Δ ∧ (∀ a ∈ Γ, a ∈ Δ) ∧
      (Der Δ (.all i p) ∨ ∃ k, F.safe i k p ∧ Der Δ (F.sub i k p).neg) := by
  classical
  by_cases hu : Der Γ (.all i p)
  · exact ⟨Γ, h, fun _ ha => ha, Or.inl hu⟩
  obtain ⟨k, hki, hc, hf, ok⟩ := fresh_for Γ p i
  let q := F.sub i k p
  have hd : Cons (q.neg :: Γ) := by
    intro hb
    have hn : Der Γ q.neg.neg := Der.ded (Γ := Γ) (p := q.neg) (q := .bot) hb
    have hq : Der Γ q := Der.dne (p := q) hn
    exact hu (all_from_fresh_instance (p := p) (Ne.symm hki) hc hf ok hq)
  refine ⟨q.neg :: Γ, hd, fun _ ha => List.mem_cons.mpr (Or.inr ha), Or.inr ?_⟩
  exact ⟨k, ok, Der.mem (Γ := q.neg :: Γ) (p := q.neg) (List.mem_cons.mpr (Or.inl rfl))⟩

private theorem name_formula {Γ : List F} (h : Cons Γ) (p : F) (i j : ℕ) :
    ∃ Δ : List F, Cons Δ ∧ (∀ a ∈ Γ, a ∈ Δ) ∧
      ∃ k, F.safe i k p ∧ Der Δ (.eqv j k) := by
  obtain ⟨k, _, hc, _, ok⟩ := fresh_for (F.eqv j j :: Γ) p i
  have hkj : k ≠ j := by
    intro he
    exact hc (F.eqv j j) (List.mem_cons.mpr (Or.inl rfl)) (Or.inl he)
  have ht : ∀ a ∈ Γ, ¬ F.free k a :=
    fun a ha => hc a (List.mem_cons.mpr (Or.inr ha))
  have hd : Cons (F.eqv j k :: Γ) := by
    intro hb
    have hn : Der Γ (F.eqv j k).neg :=
      Der.ded (Γ := Γ) (p := .eqv j k) (q := .bot) hb
    have hu := Der.gen k hn ht
    have hs : F.safe k j (F.eqv j k).neg := ⟨True.intro, True.intro⟩
    have hs' : Der Γ (F.sub k j (F.eqv j k).neg) :=
      Der.mp (Der.lift (Proves.spec k j (F.eqv j k).neg hs)) hu
    have heq : F.sub k j (F.eqv j k).neg = (F.eqv j j).neg := by
      simp [F.neg, F.sub, F.subVar, Ne.symm hkj]
    rw [heq] at hs'
    exact h (Der.mp (p := .eqv j j) (q := .bot) hs' (Der.lift (Proves.eqRefl j)))
  refine ⟨F.eqv j k :: Γ, hd, fun _ ha => List.mem_cons.mpr (Or.inr ha), k, ok, ?_⟩
  exact Der.mem (List.mem_cons.mpr (Or.inl rfl))

theorem extend_step {Γ : List F} (h : Cons Γ) (p : F) (i j : ℕ) :
    ∃ Δ : List F, Cons Δ ∧ (∀ a ∈ Γ, a ∈ Δ) ∧ (Der Δ p ∨ Der Δ p.neg) ∧
      (Der Δ (.all i p) ∨ ∃ k, F.safe i k p ∧ Der Δ (F.sub i k p).neg) ∧
      (∃ k, F.safe i k p ∧ Der Δ (.eqv j k)) := by
  obtain ⟨Γ₁, h₁, e₁, hd⟩ := decide_formula h p
  obtain ⟨Γ₂, h₂, e₂, hw⟩ := witness_formula h₁ p i
  obtain ⟨Δ, hΔ, e₃, hn⟩ := name_formula h₂ p i j
  have e : ∀ a ∈ Γ₁, a ∈ Δ := fun a ha => e₃ a (e₂ a ha)
  refine ⟨Δ, hΔ, fun a ha => e a (e₁ a ha), ?_, ?_, hn⟩
  · rcases hd with hp | hp
    · exact Or.inl (Der.weaken hp e)
    · exact Or.inr (Der.weaken hp e)
  · rcases hw with hu | ⟨k, ok, hk⟩
    · exact Or.inl (Der.weaken hu e₃)
    · exact Or.inr ⟨k, ok, Der.weaken hk e₃⟩

end SCBConservation.Unconditional
