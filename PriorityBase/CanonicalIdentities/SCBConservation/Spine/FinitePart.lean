import SCBConservation.Spine.Syntax

/-!
Quantification over the internal hereditarily finite sets. Variable 0
denotes their domain. The object-language variables are shifted by 1
at every occurrence, including binders. Even a nonstandard finite
certificate is transferred using the model's own membership relation.
-/
set_option autoImplicit false
namespace SCBConservation

namespace HF
/-- The least set containing ∅ and closed under (x,y) ↦ x ∪ {y}.
This helper is used only at i = 0 and i = 1. -/
def closedUnderAdjunction (i : ℕ) : F :=
  F.conj (F.ex 2 (F.conj (F.mem 2 i) (F.all 5 (F.mem 5 2).neg)))
    (F.all 2 (F.all 3 (F.imp (F.conj (F.mem 2 i) (F.mem 3 i))
      (F.ex 4 (F.conj (F.mem 4 i)
        (F.all 5 (F.bi (F.mem 5 4) (F.disj (F.mem 5 2) (F.eqv 5 3)))))))))

def atZero : F :=
  F.conj (closedUnderAdjunction 0)
    (F.all 1 (F.imp (closedUnderAdjunction 1)
      (F.all 2 (F.imp (F.mem 2 0) (F.mem 2 1)))))

/-- Relativization including renaming, with 0 reserved. -/
def inside : F → F
  | .bot => .bot
  | .eqv i j => .eqv (i+1) (j+1)
  | .mem i j => .mem (i+1) (j+1)
  | .imp p q => .imp (inside p) (inside q)
  | .all i p => .all (i+1) (.imp (.mem (i+1) 0) (inside p))

def sentence (p : F) : F := .all 0 (.imp atZero (inside p))

/-- The graph of an isomorphism between the two internal HF domains.
Using a relation avoids choosing any images outside the two domains. -/
structure Match (M N : World) (u : M.carrier) (v : N.carrier) where
  graph : M.carrier → N.carrier → Prop
  forth : ∀ a, M.rel a u → ∃ b, N.rel b v ∧ graph a b
  back : ∀ b, N.rel b v → ∃ a, M.rel a u ∧ graph a b
  sameEq : ∀ {a b c d}, graph a b → graph c d → (a = c ↔ b = d)
  sameMem : ∀ {a b c d}, graph a b → graph c d → (M.rel a c ↔ N.rel b d)

namespace Match
variable {M N : World} {u : M.carrier} {v : N.carrier}

def aligned (e : Match M N u v) (p : F) (ρ : Env M) (σ : Env N) : Prop :=
  ∀ i, F.free i p → e.graph (ρ (i+1)) (σ (i+1))

theorem bind (e : Match M N u v) {p : F} {i : ℕ} {ρ : Env M} {σ : Env N}
    (h : e.aligned (.all i p) ρ σ) {a : M.carrier} {b : N.carrier} (hab : e.graph a b) :
    e.aligned p (Function.update ρ (i+1) a) (Function.update σ (i+1) b) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simpa only [Function.update_self] using hab
  · have hn : j+1 ≠ i+1 := fun hji => he (Nat.succ.inj hji)
    rw [Function.update_of_ne hn, Function.update_of_ne hn]
    exact h j ⟨he, hj⟩

/-- Absoluteness for all formulas on the internal HF domain.
In the universal case both directions of the graph are essential. -/
theorem transfer (e : Match M N u v) (p : F) (ρ : Env M) (σ : Env N)
    (hρ : ρ 0 = u) (hσ : σ 0 = v) (ha : e.aligned p ρ σ) :
    eval M (inside p) ρ ↔ eval N (inside p) σ := by
  induction p generalizing ρ σ with
  | bot => exact Iff.rfl
  | eqv i j => exact e.sameEq (ha i (Or.inl rfl)) (ha j (Or.inr rfl))
  | mem i j => exact e.sameMem (ha i (Or.inl rfl)) (ha j (Or.inr rfl))
  | imp p q ip iq =>
    exact imp_congr (ip ρ σ hρ hσ (fun i hi => ha i (Or.inl hi)))
      (iq ρ σ hρ hσ (fun i hi => ha i (Or.inr hi)))
  | all i p ih =>
    have hzero : (0 : ℕ) ≠ i+1 := Ne.symm (Nat.succ_ne_zero i)
    have step (a : M.carrier) (b : N.carrier) (hab : e.graph a b) :=
      ih (Function.update ρ (i+1) a) (Function.update σ (i+1) b)
        (by rw [Function.update_of_ne hzero, hρ])
        (by rw [Function.update_of_ne hzero, hσ]) (e.bind ha hab)
    simp only [inside, eval, Function.update_self, Function.update_of_ne hzero, hρ, hσ]
    constructor
    · intro hm b hb
      obtain ⟨a, ha', hab⟩ := e.back b hb
      exact (step a b hab).mp (hm a ha')
    · intro hn a ha'
      obtain ⟨b, hb, hab⟩ := e.forth a ha'
      exact (step a b hab).mpr (hn b hb)

end Match

/-- Every realization of HF in M has a matching one in N. This is
structural data, with no reference to the sentence being transferred. -/
def Covered (M N : World) : Prop :=
  ∀ ρ : Env M, eval M atZero ρ →
    ∃ σ : Env N, eval N atZero σ ∧ Nonempty (Match M N (ρ 0) (σ 0))

theorem reflect_sentence {M N : World} {p : F} (h : Covered M N)
    (hc : p.Closed) (hn : Holds N (sentence p)) : Holds M (sentence p) := by
  intro ρ a hfinite
  let τ := Function.update ρ 0 a
  obtain ⟨σ, hs, ⟨e⟩⟩ := h τ hfinite
  have hn' : eval N atZero σ → eval N (inside p) σ := by
    have hσ := hn σ (σ 0)
    rw [Function.update_eq_self] at hσ
    exact hσ
  exact (e.transfer p τ σ rfl rfl (fun i hi => (hc i hi).elim)).mpr (hn' hs)

end HF
end SCBConservation
