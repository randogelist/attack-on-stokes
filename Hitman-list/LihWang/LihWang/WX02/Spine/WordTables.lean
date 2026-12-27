import LihWang.WX02.Spine.CycleLift
import LihWang.WX02.Spine.Linearize
import LihWang.WX02.Spine.ColumnExchange

/-! Reduction to linear equalities for four sampling rules. The predicates
in this module do not quantify over matrices or varying ambient orders.
Only word values up to degree six enter the finite arithmetic. -/

noncomputable section
namespace LihWang.WX02.SixReplay
open Finset
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {R : Fin 6 → Fin n}

def momentsOf (L : WordValues) : Moments where
  sq := L [0,0]
  m3 := L [0,10,20]
  m4 := L [0,10,20,30]
  m22 := L [0,10,21,31]
  m5 := L [0,10,20,30,40]
  m32 := L [0,10,20,31,41]
  m6 := L [0,10,20,30,40,50]
  m42 := L [0,10,20,30,41,51]
  m33 := L [0,10,20,31,41,51]
  m222 := L [0,10,21,31,42,52]


def finiteCoeffs (L : WordValues) (k : ℕ) : ℝ :=
  (Nat.choose 6 k : ℝ) * L (diagEdges k)

def basisOf (L : WordValues) (q : ℕ) (i : Fin 40) : ℝ :=
  L (atomEdges i.val) / normalizer q

theorem moments_word (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n) :
    momentsOf (word A R 3) = empirical A R := by
  have he : word A R 3 [0,0] = average A R 3 (fun x => (x 0)^2) := by
    unfold word
    apply congrArg (average A R 3)
    funext x
    simp [monomial, sq]
  unfold momentsOf empirical
  rw [he] <;> rfl

theorem finite_controls (hn : 7 ≤ n) (hR : Frame A R) {q : ℕ}
    (hq : q ≠ 3) (z : ℝ) :
    sixBernstein (coeff A) z = sixBernstein (finiteCoeffs (word A R q)) z := by
  have h (k : ℕ) (hk : k ≤ 6) : coeff A k = finiteCoeffs (word A R q) k :=
    finite_coeff hn hR hk hq
  unfold sixBernstein
  rw [h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide)]

/-- This is an equality test against a universal linear functional.
The generator side is the fully distributed integer expression. -/
structure LinearRow (L : WordValues) (q p : ℕ) (y : ℝ) : Prop where
  control : y = evaluate (basisOf L q) (target p)
  columns : ∀ a ∈ terms p, evaluate (basisOf L q) (column q a.1) =
    assess L (expanded (catalogue a.1))

theorem LinearRow.realize {p q : ℕ} {y : ℝ} (h : LinearRow (word A R q) q p y)
    (hb : block p = q) : Expansion A R p y := by
  refine ⟨?_,?_⟩
  · rw [hb]
    exact h.control
  · intro a ha
    rw [hb, ← generator_form]
    exact h.columns a ha

/-- Only valid words of degree at most six are needed. The condition on
the length of the tail allows a singleton to be added at its head. -/
def Allowed (e : List ℕ) : Prop :=
  e.length ≤ 6 ∧ ∀ a ∈ e, a / 10 < 6 ∧ a % 10 < 6

structure Relations (q : ℕ) (L : WordValues) : Prop where
  reorder : ∀ {e f : List ℕ}, Allowed e → e.Perm f → L e = L f
  relabel : ∀ e, Allowed e → ∀ ρ κ : Equiv.Perm (Fin 6), L (e.map (renameEdge ρ κ)) = L e
  row : ∀ (I : Finset (Fin 6)) (r c : Fin 6) (e : List ℕ),
    e.length < 6 → Allowed e → r ∉ I → (∀ a ∈ e, idx (a / 10) ∈ I) →
    ((6 : ℝ) - I.card) * L ((10*r.val+c.val)::e) +
      (∑ i ∈ I, L ((10*i.val+c.val)::e)) = 0
  finite : q < 3 → ∀ (I : Finset (Fin 6)) (r c : Fin 6) (e : List ℕ),
    e.length < 6 → Allowed e → c ∉ I → (∀ a ∈ e, idx (a % 10) ∈ I) →
    (((7+q : ℕ) : ℝ) - I.card) * L ((10*r.val+c.val)::e) +
      (∑ i ∈ I, L ((10*r.val+i.val)::e)) = 0
  moment : q = 3 → ∀ (r c : Fin 6) (e : List ℕ),
    e.length < 6 → Allowed e → (∀ a ∈ e, idx (a % 10) ≠ c) →
    L ((10*r.val+c.val)::e) = 0

theorem relations_word (hn : 7 ≤ n) (hA : DS A) (hR : Frame A R)
    {q : ℕ} (hsize : q < 3 → n = 7+q) : Relations q (word A R q) where
  reorder := fun _ h => word_perm A R q h
  relabel := fun e _ => word_relabel A R q e
  row := fun I r c e _ he hr hi => word_singleton_row hR hA q I r c e hr hi he.2
  finite := by
    intro hq I r c e _ _ hc hi
    rw [← hsize hq]
    exact word_column_finite (by omega) hA R hq.ne I r c e hc hi
  moment := by
    intro hq r c e _ _ hc
    subst q
    exact word_column_moment hA R r c e hc

/-- Fixed linear identities on words in a six-by-six alphabet. The
independent arithmetic script recomputes these tables. This declaration
is a proposition and supplies no Lean proof of its own. -/
structure TableIdentities : Prop where
  finite : ∀ (q : ℕ), q < 3 → ∀ L : WordValues, Relations q L →
    ∀ z : ℕ, z < 5 → LinearRow L q (5*q+z) (sixBernstein (finiteCoeffs L) z)
  moment : ∀ L : WordValues, Relations 3 L →
    ∀ i z : ℕ, i < 4 → z < 5 →
      LinearRow L 3 (15+5*i+z) (diff ((momentsOf L).F z) i)

theorem TableIdentities.finite_expansion (T : TableIdentities) (hn : 7 ≤ n)
    (hu : n < 10) (hA : DS A) (hR : Frame A R) : FiniteExpansion A R := by
  intro z hz
  have hq : n-7 < 3 := by omega
  have he := T.finite (n-7) hq (word A R (n-7))
    (relations_word hn hA hR (fun _ => by omega)) z hz
  rw [finite_controls hn hR hq.ne]
  apply he.realize
  unfold block
  omega

theorem TableIdentities.moment_expansion (T : TableIdentities) (hn : 10 ≤ n)
    (hA : DS A) (hR : Frame A R) : MomentExpansion A R := by
  refine ⟨empirical_cycle hn hA hR, ?_⟩
  intro i z hi hz
  have hw : Relations 3 (word A R 3) := relations_word (by omega) hA hR (by omega)
  have he := T.moment _ hw i z hi hz
  rw [moments_word] at he
  apply he.realize
  unfold block
  omega

theorem TableIdentities.signs (T : TableIdentities) (hn : 7 ≤ n)
    (hA : DS A) (hs : RowSupport A 6) : SixSigns A := by
  obtain ⟨R,hR⟩ := exists_frame (by omega) hs
  exact signs_replay hA hn (fun h => T.finite_expansion hn h hA hR)
    (fun h => T.moment_expansion h hA hR)

end LihWang.WX02.SixReplay
end
