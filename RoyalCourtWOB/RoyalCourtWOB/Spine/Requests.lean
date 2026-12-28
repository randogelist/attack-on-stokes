import RoyalCourtWOB.Spine.Diagonal

/-! A tower with one request per name and condition. The ground calculation
only refers to the forcing relation on individual digits. -/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u v w

structure DigitOrder (Q : Type v) (N : Type w) where
  stronger : Q → Q → Prop
  bit : Q → N → ℕ → Bool → Prop

namespace DigitOrder

variable {Q : Type v} {N : Type w} (P : DigitOrder Q N)

def fixedOn (q : Q) (a : N) (s : Set ℕ) (b : Bool) : Prop :=
  ∀ n ∈ s, P.bit q a n b

def solves (a : N) (p : Q) (s : Set ℕ) : Prop :=
  ∃ q b, P.stronger q p ∧ P.fixedOn q a s b

/-- An old infinite input need not belong to any filter. -/
def Thinning (old : Family) : Prop :=
  ∀ (a : N) (p : Q) (d : Set ℕ), old d → d.Infinite →
    ∃ s, old s ∧ s.Infinite ∧ s ⊆ d ∧ P.solves a p s

def DenseDigits (D : Set Q) : Prop := ∀ p, ∃ q, P.stronger q p ∧ q ∈ D

end DigitOrder

/-- Take the union of all least candidates. The definition is total
even when no such set exists. -/
def firstSet (r : BaseRel) (C : Family) : Set ℕ :=
  {n | ∃ s, C s ∧ (∀ t, C t → r s t) ∧ n ∈ s}

theorem firstSet_spec {old : Family} {r : BaseRel} (h : OrdersBase old r)
    {C : Family} (sub : ∀ s, C s → old s) (hn : ∃ s, C s) :
    C (firstSet r C) ∧ ∀ t, C t → r (firstSet r C) t := by
  obtain ⟨s, hs, hmin⟩ := h.least C sub hn
  have he : firstSet r C = s := by
    ext n
    constructor
    · rintro ⟨t, ht, hlow, hnt⟩
      have eq := h.antisymm t s (sub t ht) (sub s hs) (hlow s hs) (hmin t ht)
      exact eq ▸ hnt
    · exact fun hns => ⟨s, hs, hmin, hns⟩
  rw [he]
  exact ⟨hs, hmin⟩

structure Agenda (κ : Type u) [LinearOrder κ] (Q : Type v) (N : Type w) where
  wf : WellFounded (fun i j : κ => i < j)
  task : κ → N × Q
  covers : ∀ a p, ∃ i, task i = (a,p)

namespace Agenda

variable {κ : Type u} [LinearOrder κ] {Q : Type v} {N : Type w}
    (A : Agenda κ Q N) (P : DigitOrder Q N) (old : Family) (r : BaseRel)

def eligible (i : κ) (p : (j : κ) → j < i → Set ℕ) : Family :=
  fun s => old s ∧ s.Infinite ∧ (∀ j hj, AlmostSubset s (p j hj)) ∧
    P.solves (A.task i).1 (A.task i).2 s

def pick : TowerStep κ := fun i p => firstSet r (A.eligible P old i p)

noncomputable def levels : κ → Set ℕ :=
  towerRecursion A.wf (A.pick P old r)

theorem levels_eq (i : κ) : A.levels P old r i =
    A.pick P old r i (fun j _ => A.levels P old r j) :=
  towerRecursion_eq A.wf _ i

/-- Closure is needed only for histories following this deterministic
rule. Arbitrary new sequences of old sets play no role. -/
def Follows (i : κ) (p : (j : κ) → j < i → Set ℕ) : Prop :=
  ∀ (j : κ) (hj : j < i), p j hj =
    A.pick P old r j (fun k hk => p k (lt_trans hk hj))

def PrefixClosure : Prop :=
  ∀ (i : κ) (p : (j : κ) → j < i → Set ℕ), A.Follows P old r i p →
    (∀ j hj, old (p j hj)) →
    (∀ j hj, (p j hj).Infinite) →
    (∀ j k hj hk, j < k → AlmostSubset (p k hk) (p j hj)) →
    ∃ d : Set ℕ, old d ∧ d.Infinite ∧ ∀ j hj, AlmostSubset d (p j hj)

/-- Ground-universe instance. To use it across models one still has to
identify the canonical histories and their old diagonal sets. -/
theorem ground_prefixClosure (listings : InitialListings κ) :
    A.PrefixClosure P (fun _ => True) r := by
  intro i p _ _ hinf hdesc
  obtain ⟨s, hs, hsub⟩ := diagonal_exists listings i p hinf hdesc
  exact ⟨s, trivial, hs, hsub⟩

theorem follows_levels (i : κ) :
    A.Follows P old r i (fun j _ => A.levels P old r j) := by
  intro j hj
  exact A.levels_eq P old r j

/-- Canonical prefixes are unique before any existence argument about
admissible candidates. -/
theorem follows_unique (i : κ) (p : (j : κ) → j < i → Set ℕ)
    (hp : A.Follows P old r i p) :
    ∀ j hj, p j hj = A.levels P old r j := by
  intro j
  refine A.wf.induction (C := fun k => ∀ hk : k < i, p k hk = A.levels P old r k) j ?_
  intro k ih hk
  have he : (fun l (hl : l < k) => p l (lt_trans hl hk)) =
      (fun l (_ : l < k) => A.levels P old r l) := by
    funext l hl
    exact ih l hl (lt_trans hl hk)
  rw [hp k hk, he]
  exact (A.levels_eq P old r k).symm

/-- At each index solve the scheduled request inside a diagonal set. -/
theorem levels_eligible (ho : OrdersBase old r)
    (closed : A.PrefixClosure P old r) (thin : P.Thinning old) (i : κ) :
    A.eligible P old i (fun j _ => A.levels P old r j) (A.levels P old r i) := by
  refine A.wf.induction (C := fun k =>
    A.eligible P old k (fun j _ => A.levels P old r j) (A.levels P old r k)) i ?_
  intro k ih
  obtain ⟨d, hd, hinf, hdiag⟩ :=
    closed k _ (A.follows_levels P old r k)
      (fun j hj => (ih j hj).1)
      (fun j hj => (ih j hj).2.1)
      (fun j l _ hl hjl => (ih l hl).2.2.1 j hjl)
  obtain ⟨s, hs, hsi, hsd, hsolve⟩ := thin (A.task k).1 (A.task k).2 d hd hinf
  have hex : ∃ t, A.eligible P old k (fun j _ => A.levels P old r j) t :=
    ⟨s, hs, hsi, fun j hj => (AlmostSubset.of_subset hsd).trans (hdiag j hj), hsolve⟩
  have hfirst := firstSet_spec (C := A.eligible P old k (fun j _ => A.levels P old r j))
    ho (fun _ ht => ht.1) hex
  rw [A.levels_eq P old r k]
  exact hfirst.1

end Agenda
end RoyalCourtWOB
