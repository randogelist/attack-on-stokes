import RoyalCourtWOB.Spine.MatchingUnion

/-!
For a fixed path shape, try to join two new endpoints which differ at a
specified bit. Each old edge has an independent witness. Only the seams
between successive witnesses are compared at a finite prefix length.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u

def LayerFresh {ι : Type u} [LinearOrder ι] (A : ι → LayerCode) : Prop :=
  ∀ i x y, (A i).endpoint x → (A i).endpoint y →
    Joined (earlierLayers A i) x y → x = y

def ClosedLayers {ι : Type u} (A : ι → LayerCode) : Prop :=
  ∀ i, IsClosed {e | (A i).edge e}

namespace PathTest

variable {ι : Type u}

def pin (b : Bool) (e : Edge) : Vertex := if b then e.2 else e.1

def agree : ℕ → Vertex → Vertex → Prop
  | 0, _, _ => True
  | n + 1, x, y => agree n x y ∧ x n = y n

def below [LinearOrder ι] (i : ι) : List (ι × Bool) → Prop
  | [] => True
  | d :: p => d.1 < i ∧ below i p

/-- The last edge comes first in the list. A true bit means we reach the
second endpoint, a false bit the first. Unused witness slots are ignored. -/
def run (A : ι → LayerCode) (R : Vertex → Vertex → Prop) :
    List (ι × Bool) → (ℕ → Edge) → Vertex → Vertex → Prop
  | [], _, x, y => R x y
  | d :: p, w, x, y =>
      (A d.1).edge (w 0) ∧ R (pin d.2 (w 0)) y ∧
      run A R p (fun n => w (n + 1)) x (pin (!d.2) (w 0))

abbrev Witness := Edge × Edge × (ℕ → Edge)

def bad (A : ι → LayerCode) (i : ι) (a b : Bool) (p : List (ι × Bool))
    (k n : ℕ) : Set Witness :=
  {z | (A i).edge z.1 ∧ (A i).edge z.2.1 ∧
    pin a z.1 k ≠ pin b z.2.1 k ∧
    run A (agree n) p z.2.2 (pin a z.1) (pin b z.2.1)}

theorem incident_pin (b : Bool) (e : Edge) : Incident (pin b e) e := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pin_of_incident {x : Vertex} {e : Edge} (h : Incident x e) :
    ∃ b, pin b e = x := by
  rcases h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private def pushEdge (e : Edge) (w : ℕ → Edge) : ℕ → Edge
  | 0 => e
  | n + 1 => w n

theorem run_of_joined [LinearOrder ι] {A : ι → LayerCode} {i : ι} {x y : Vertex}
    (h : Joined (earlierLayers A i) x y) :
    ∃ p w, below i p ∧ run A Eq p w x y := by
  induction h with
  | start => exact ⟨[], fun _ => (x, x), trivial, rfl⟩
  | @go e he _ ih =>
    obtain ⟨j, hji, hj⟩ := he
    obtain ⟨p, w, hp, hw⟩ := ih
    exact ⟨(j, true) :: p, pushEdge e w, ⟨hji, hp⟩, hj, rfl, hw⟩
  | @back e he _ ih =>
    obtain ⟨j, hji, hj⟩ := he
    obtain ⟨p, w, hp, hw⟩ := ih
    exact ⟨(j, false) :: p, pushEdge e w, ⟨hji, hp⟩, hj, rfl, hw⟩

theorem joined_of_run [LinearOrder ι] {A : ι → LayerCode} {i : ι}
    {p : List (ι × Bool)} {w : ℕ → Edge} {x y : Vertex}
    (hp : below i p) (h : run A Eq p w x y) :
    Joined (earlierLayers A i) x y := by
  induction p generalizing w y with
  | nil =>
    change x = y at h
    subst y
    exact Joined.start
  | cons d p ih =>
    obtain ⟨hj, heq, ht⟩ := h
    have he : earlierLayers A i (w 0) := ⟨d.1, hp.1, hj⟩
    have hprev := ih (w := fun n => w (n + 1)) (y := pin (!d.2) (w 0)) hp.2 ht
    subst y
    rcases d with ⟨j, b⟩
    cases b
    · exact Joined.back (e := w 0) he hprev
    · exact Joined.go (e := w 0) he hprev

theorem run_mono {A : ι → LayerCode} {R S : Vertex → Vertex → Prop}
    {p : List (ι × Bool)} {w : ℕ → Edge} {x y : Vertex}
    (hRS : ∀ x y, R x y → S x y) (h : run A R p w x y) :
    run A S p w x y := by
  induction p generalizing w y with
  | nil => exact hRS x y h
  | cons d p ih =>
    exact ⟨h.1, hRS _ _ h.2.1,
      ih (w := fun n => w (n + 1)) (y := pin (!d.2) (w 0)) h.2.2⟩

theorem agree_of_eq (n : ℕ) (x y : Vertex) (h : x = y) : agree n x y := by
  subst y
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, rfl⟩

theorem eq_of_agree {x y : Vertex} (h : ∀ n, agree n x y) : x = y := by
  funext k
  exact (h (k + 1)).2

theorem run_of_all {A : ι → LayerCode} {p : List (ι × Bool)}
    {w : ℕ → Edge} {x y : Vertex} (h : ∀ n, run A (agree n) p w x y) :
    run A Eq p w x y := by
  induction p generalizing w y with
  | nil => exact eq_of_agree h
  | cons d p ih =>
    exact ⟨(h 0).1, eq_of_agree (fun n => (h n).2.1),
      ih (w := fun n => w (n + 1)) (y := pin (!d.2) (w 0)) (fun n => (h n).2.2)⟩

theorem bad_step (A : ι → LayerCode) (i : ι) (a b : Bool)
    (p : List (ι × Bool)) (k n : ℕ) :
    bad A i a b p k (n + 1) ⊆ bad A i a b p k n := by
  intro z hz
  have hstep : ∀ x y, agree (n + 1) x y → agree n x y := fun _ _ h => h.1
  exact ⟨hz.1, hz.2.1, hz.2.2.1, run_mono hstep hz.2.2.2⟩

variable {X : Type} [TopologicalSpace X]

private theorem pin_continuous (b : Bool) {e : X → Edge} (he : Continuous e) :
    Continuous (fun t => pin b (e t)) := by
  cases b
  · exact he.fst
  · exact he.snd

private theorem agree_closed (n : ℕ) {x y : X → Vertex}
    (hx : Continuous x) (hy : Continuous y) :
    IsClosed {t | agree n (x t) (y t)} := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih =>
    exact ih.inter (isClosed_eq ((continuous_apply n).comp hx) ((continuous_apply n).comp hy))

private theorem run_closed {A : ι → LayerCode} (hc : ClosedLayers A)
    (n : ℕ) (p : List (ι × Bool)) :
    ∀ (w : X → ℕ → Edge) (x y : X → Vertex),
      (∀ k, Continuous (fun t => w t k)) → Continuous x → Continuous y →
      IsClosed {t | run A (agree n) p (w t) (x t) (y t)} := by
  induction p with
  | nil =>
    intro w x y hw hx hy
    exact agree_closed n hx hy
  | cons d p ih =>
    intro w x y hw hx hy
    have ht := ih (fun t k => w t (k + 1)) x (fun t => pin (!d.2) (w t 0))
      (fun k => hw (k + 1)) hx (pin_continuous (!d.2) (hw 0))
    exact ((hc d.1).preimage (hw 0)).inter
      ((agree_closed n (pin_continuous d.2 (hw 0)) hy).inter ht)

theorem bad_closed {A : ι → LayerCode} (hc : ClosedLayers A) (i : ι)
    (a b : Bool) (p : List (ι × Bool)) (k n : ℕ) :
    IsClosed (bad A i a b p k n) := by
  have he : Continuous (fun z : Witness => z.1) := continuous_fst
  have hf : Continuous (fun z : Witness => z.2.1) := continuous_snd.fst
  have hw : Continuous (fun z : Witness => z.2.2) := continuous_snd.snd
  have hx := pin_continuous a he
  have hy := pin_continuous b hf
  have hne : IsClosed {q : Bool × Bool | q.1 ≠ q.2} := (Set.toFinite _).isClosed
  have hd := hne.preimage
    (((continuous_apply k).comp hx).prodMk ((continuous_apply k).comp hy))
  have hr := run_closed hc n p (fun z : Witness => z.2.2)
    (fun z => pin a z.1) (fun z => pin b z.2.1)
    (fun m => (continuous_apply m).comp hw) hx hy
  exact ((hc i).preimage he).inter (((hc i).preimage hf).inter (hd.inter hr))

end PathTest

open PathTest

variable {ι : Type u} [LinearOrder ι]

/-- The length may depend on the entire finite route and the separating bit.
The test imposes no uniform bound across different routes. -/
def PrefixExclusion (A : ι → LayerCode) : Prop :=
  ∀ i a b p, below i p → ∀ k, ∃ n, ¬ (bad A i a b p k n).Nonempty

theorem fresh_of_prefixExclusion {A : ι → LayerCode} (h : PrefixExclusion A) :
    LayerFresh A := by
  rintro i x y ⟨e, he, hx⟩ ⟨f, hf, hy⟩ hp
  obtain ⟨a, hax⟩ := pin_of_incident hx
  obtain ⟨b, hby⟩ := pin_of_incident hy
  subst x
  subst y
  obtain ⟨p, w, hbelow, hr⟩ := run_of_joined hp
  funext k
  obtain ⟨n, hn⟩ := h i a b p hbelow k
  by_contra hdiff
  exact hn ⟨(e, f, w), he, hf, hdiff, run_mono (agree_of_eq n) hr⟩

theorem prefixExclusion_of_fresh {A : ι → LayerCode}
    (hc : ClosedLayers A) (h : LayerFresh A) : PrefixExclusion A := by
  intro i a b p hp k
  by_contra hn
  have hne : ∀ n, (bad A i a b p k n).Nonempty := by
    intro n
    by_contra hempty
    exact hn ⟨n, hempty⟩
  have hcl := bad_closed hc i a b p k
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (bad A i a b p k) (bad_step A i a b p k) hne (hcl 0).isCompact hcl
  have hall : ∀ n, z ∈ bad A i a b p k n := Set.mem_iInter.mp hz
  have hr : run A Eq p z.2.2 (pin a z.1) (pin b z.2.1) :=
    run_of_all (fun n => (hall n).2.2.2)
  have heq := h i (pin a z.1) (pin b z.2.1)
    ⟨z.1, (hall 0).1, incident_pin a z.1⟩
    ⟨z.2.1, (hall 0).2.1, incident_pin b z.2.1⟩
    (joined_of_run hp hr)
  exact (hall 0).2.2.1 (congrFun heq k)

theorem prefixExclusion_iff_fresh {A : ι → LayerCode} (hc : ClosedLayers A) :
    PrefixExclusion A ↔ LayerFresh A :=
  ⟨fresh_of_prefixExclusion, prefixExclusion_of_fresh hc⟩

def MatchingLayers.ofPrefix (A : ι → LayerCode) (h : PrefixExclusion A) :
    MatchingLayers ι where
  layer := A
  fresh := fresh_of_prefixExclusion h

end RoyalCourtWOB
