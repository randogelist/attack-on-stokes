import Mathlib.Data.Countable.Basic
import SCBConservation.Unconditional.Spine.Extension
import SCBConservation.Unconditional.Spine.TermModel

/-!
Enumerate triples (p,i,j). At each stage decide p, supply a counterexample
to ∀i p if needed, and give j a name safe for substitution in p at i.
Every use of modus ponens takes place in one finite context.
-/

set_option autoImplicit false
namespace SCBConservation.Unconditional

private abbrev Stage := { Γ : List F // Cons Γ }

private def Progress (u v : Stage) (a : F × ℕ × ℕ) : Prop :=
  (∀ b ∈ u.val, b ∈ v.val) ∧
  (Der v.val a.1 ∨ Der v.val a.1.neg) ∧
  (Der v.val (.all a.2.1 a.1) ∨ ∃ k, F.safe a.2.1 k a.1 ∧
      Der v.val (F.sub a.2.1 k a.1).neg) ∧
  (∃ k, F.safe a.2.1 k a.1 ∧ Der v.val (.eqv a.2.2 k))

private theorem exists_progress (u : Stage) (a : F × ℕ × ℕ) :
    ∃ v : Stage, Progress u v a := by
  obtain ⟨Δ, hΔ, hs⟩ := extend_step u.property a.1 a.2.1 a.2.2
  exact ⟨⟨Δ, hΔ⟩, hs⟩

private theorem fair (u : Stage) :
    ∃ B : ℕ → Stage, B 0 = u ∧
      (∀ n, ∀ b ∈ (B n).val, b ∈ (B (n+1)).val) ∧
      (∀ a : F × ℕ × ℕ, ∃ n, Progress (B n) (B (n+1)) a) := by
  classical
  letI : Countable F := formula_countable
  letI : Nonempty F := ⟨.bot⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (F × ℕ × ℕ)
  let B : ℕ → Stage := Nat.rec (motive := fun _ => Stage) u
    (fun n v => Classical.choose (exists_progress v (e n)))
  have hb (n : ℕ) : Progress (B n) (B (n+1)) (e n) :=
    Classical.choose_spec (exists_progress (B n) (e n))
  refine ⟨B, rfl, fun n => (hb n).1, ?_⟩
  intro a
  obtain ⟨n, hn⟩ := he a
  subst a
  exact ⟨n, hb n⟩

/-- Every consistent finite list is contained in a complete Henkin
diagram. The ZFC schemes remain global, outside the local list. -/
theorem henkin {Γ : List F} (hc : Cons Γ) :
    ∃ D : F → Prop, Diagram D ∧ (∀ p, Proves ZFC p → D p) ∧
      (∀ p ∈ Γ, D p) := by
  classical
  obtain ⟨B, h₀, hstep, hall⟩ := fair ⟨Γ, hc⟩
  let D : F → Prop := fun p => ∃ n : ℕ, Der (B n).val p
  have move {n m : ℕ} (h : n ≤ m) : ∀ a ∈ (B n).val, a ∈ (B m).val := by
    induction h with
    | refl => exact fun _ ha => ha
    | step _ ih => exact fun a ha => hstep _ a (ih a ha)
  have incl (p : F) (hp : Proves ZFC p) : D p := ⟨0, Der.lift hp⟩
  have useMP {p q : F} (h : D (p.imp q)) (hp : D p) : D q := by
    obtain ⟨m, hm⟩ := h
    obtain ⟨n, hn⟩ := hp
    exact ⟨max m n, Der.mp (hm.weaken (move (Nat.le_max_left m n)))
      (hn.weaken (move (Nat.le_max_right m n)))⟩
  have noBot : ¬ D .bot := by
    rintro ⟨n, hn⟩
    exact (B n).property hn
  have decideF (p : F) : D p ∨ D p.neg := by
    obtain ⟨n, h⟩ := hall (p, 0, 0)
    rcases h.2.1 with hyes | hno
    · exact Or.inl ⟨n+1, hyes⟩
    · exact Or.inr ⟨n+1, hno⟩
  have impD (p q : F) : D (p.imp q) ↔ (D p → D q) := by
    refine ⟨fun h hp => useMP h hp, ?_⟩
    intro hpq
    rcases decideF p with hp | hn
    · exact useMP (incl _ (.k q p)) (hpq hp)
    · obtain ⟨n, hneg⟩ := hn
      have hb : Der (p :: (B n).val) .bot :=
        Der.ofImp (p := p) (q := .bot) hneg
      exact ⟨n, Der.ded (Der.«exfalso» hb q)⟩
  have allD (i : ℕ) (p : F) :
      D (.all i p) ↔ ∀ j, F.safe i j p → D (F.sub i j p) := by
    refine ⟨fun h j hs => useMP (incl _ (.spec i j p hs)) h, ?_⟩
    intro h
    obtain ⟨n, hs⟩ := hall (p, i, 0)
    rcases hs.2.2.1 with ha | ⟨k, hk, hneg⟩
    · exact ⟨n+1, ha⟩
    · have hnot : D ((F.sub i k p).imp .bot) := ⟨n+1, hneg⟩
      exact (noBot (useMP hnot (h k hk))).elim
  have aliases (i : ℕ) (p : F) (j : ℕ) :
      ∃ k, F.safe i k p ∧ D (.eqv j k) := by
    obtain ⟨n, hs⟩ := hall (p, i, j)
    obtain ⟨k, hk, hd⟩ := hs.2.2.2
    exact ⟨k, hk, n+1, hd⟩
  refine ⟨D, ?_, incl, ?_⟩
  · exact { bot := noBot
            imp := impD
            all := allD
            refl := fun i => incl _ (.eqRefl i)
            subst := fun i j p hs he hp =>
              useMP (useMP (incl _ (.replaceEq i j p hs)) he) hp
            cover := fun i j p => aliases i p j }
  · intro p hp
    refine ⟨0, ?_⟩
    rw [h₀]
    exact Der.mem hp

end SCBConservation.Unconditional
