import SCBConservation.core

/-!
For a downward closed copy of N in M, closure under adjoining elements is
absolute. If the internal HF object of M belongs to the copy, it remains
least in N. No external well-foundedness or standard natural numbers enter.
-/
set_option autoImplicit false
namespace SCBConservation.Unconditional

/-- An inclusion up to isomorphism, with all members of each image set
in the image. No elementary embedding is assumed. -/
structure Initial (N M : World) where
  map : N.carrier → M.carrier
  inj : Function.Injective map
  mem : ∀ x y, M.rel (map x) (map y) ↔ N.rel x y
  down : ∀ {a : M.carrier} {b : N.carrier},
    M.rel a (map b) → ∃ x, map x = a

def Adj (M : World) (u : M.carrier) : Prop :=
  (∃ x, M.rel x u ∧ ∀ z, ¬ M.rel z x) ∧
  ∀ x y, M.rel x u ∧ M.rel y u →
    ∃ b, M.rel b u ∧ ∀ z, M.rel z b ↔ (M.rel z x ∨ z = y)

def LeastAdj (M : World) (u : M.carrier) : Prop :=
  Adj M u ∧ ∀ v, Adj M v → ∀ z, M.rel z u → M.rel z v

private theorem eval_disj' (M : World) (ρ : Env M) (p q : F) :
    eval M (p.disj q) ρ ↔ (eval M p ρ ∨ eval M q ρ) := by
  classical
  rw [F.disj, eval, eval_neg]
  constructor
  · intro h
    by_cases hp : eval M p ρ
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · rintro (hp | hq) hn
    · exact (hn hp).elim
    · exact hq

private theorem adj_zero (M : World) (ρ : Env M) :
    eval M (HF.closedUnderAdjunction 0) ρ ↔ Adj M (ρ 0) := by
  simp [HF.closedUnderAdjunction, eval_conj, eval_ex, eval_bi,
    eval_disj', eval_neg, eval, Adj, Function.update]

private theorem adj_one (M : World) (ρ : Env M) :
    eval M (HF.closedUnderAdjunction 1) ρ ↔ Adj M (ρ 1) := by
  simp [HF.closedUnderAdjunction, eval_conj, eval_ex, eval_bi,
    eval_disj', eval_neg, eval, Adj, Function.update]

theorem least_iff (M : World) (ρ : Env M) :
    eval M HF.atZero ρ ↔ LeastAdj M (ρ 0) := by
  simp [HF.atZero, eval_conj, adj_zero, adj_one, eval, LeastAdj, Function.update]

namespace Initial
variable {M N : World} (e : Initial N M)

theorem adj_iff (u : N.carrier) : Adj M (e.map u) ↔ Adj N u := by
  constructor
  · rintro ⟨⟨a, ha, he⟩, h⟩
    obtain ⟨b, rfl⟩ := e.down ha
    refine ⟨⟨b, (e.mem b u).mp ha, fun z hz => he _ ((e.mem z b).mpr hz)⟩, ?_⟩
    intro x y hxy
    obtain ⟨w, hw, hspec⟩ := h (e.map x) (e.map y)
      ⟨(e.mem x u).mpr hxy.1, (e.mem y u).mpr hxy.2⟩
    obtain ⟨c, rfl⟩ := e.down hw
    refine ⟨c, (e.mem c u).mp hw, ?_⟩
    intro z
    exact (e.mem z c).symm.trans ((hspec (e.map z)).trans
      (or_congr (e.mem z x) e.inj.eq_iff))
  · rintro ⟨⟨b, hb, he⟩, h⟩
    refine ⟨⟨e.map b, (e.mem b u).mpr hb, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨z, rfl⟩ := e.down ha
      exact he z ((e.mem z b).mp ha)
    · rintro a b' ⟨ha, hb'⟩
      obtain ⟨x, rfl⟩ := e.down ha
      obtain ⟨y, rfl⟩ := e.down hb'
      obtain ⟨c, hc, hspec⟩ := h x y ⟨(e.mem x u).mp ha, (e.mem y u).mp hb'⟩
      refine ⟨e.map c, (e.mem c u).mpr hc, ?_⟩
      intro z
      constructor
      · intro hz
        obtain ⟨w, rfl⟩ := e.down hz
        exact (or_congr (e.mem w x) e.inj.eq_iff).mpr
          ((hspec w).mp ((e.mem w c).mp hz))
      · rintro (hz | rfl)
        · obtain ⟨w, rfl⟩ := e.down hz
          exact (e.mem w c).mpr ((hspec w).mpr (Or.inl ((e.mem w x).mp hz)))
        · exact (e.mem y c).mpr ((hspec y).mpr (Or.inr rfl))

theorem least {u : N.carrier} (h : LeastAdj M (e.map u)) : LeastAdj N u :=
  ⟨(e.adj_iff u).mp h.1, fun v hv z hz => (e.mem z v).mp
    (h.2 (e.map v) ((e.adj_iff v).mpr hv) (e.map z) ((e.mem z u).mpr hz))⟩

def matching (v : N.carrier) : HF.Match M N (e.map v) v where
  graph a b := e.map b = a
  forth a h := by
    obtain ⟨b, rfl⟩ := e.down h
    exact ⟨b, (e.mem b v).mp h, rfl⟩
  back b h := ⟨e.map b, (e.mem b v).mpr h, rfl⟩
  sameEq := by
    rintro a b c d rfl rfl
    exact e.inj.eq_iff
  sameMem := by
    rintro a b c d rfl rfl
    exact e.mem b d

/-- Reflect one instance of the reserved-domain formula. -/
theorem reflect_at {φ : F} (hc : φ.Closed) (v : N.carrier)
    (ρ : Env M) (hu : e.map v = ρ 0) (hf : eval M HF.atZero ρ)
    (hs : Holds N (HF.sentence φ)) : eval M (HF.inside φ) ρ := by
  have hm := (least_iff M ρ).mp hf
  rw [← hu] at hm
  let σ : Env N := fun _ => v
  have hn : eval N HF.atZero σ := (least_iff N σ).mpr (e.least hm)
  have ht := hs σ (σ 0)
  rw [Function.update_eq_self] at ht
  exact ((e.matching v).transfer φ ρ σ hu.symm rfl
    (fun i hi => (hc i hi).elim)).mpr (ht hn)

end Initial
end SCBConservation.Unconditional
