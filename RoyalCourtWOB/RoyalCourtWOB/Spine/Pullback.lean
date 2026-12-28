import RoyalCourtWOB.Spine.LevelColor
import RoyalCourtWOB.Spine.Projection

/-!
Digitwise transfer from product to iteration. With a continuous binary
reading, density at the finite window of one output digit suffices.
The source and target orders need not have the same generic filters.
-/
namespace RoyalCourtWOB

open Codes
set_option autoImplicit false

universe v w v' w'

def RectAgree (d : ℕ) (x y : Tape) : Prop :=
  ∀ i < d, ∀ j < d, x i j = y i j

structure BinaryReading where
  out : Tape → Vertex
  window : ∀ n, ∃ d, ∀ x y, RectAgree d x y → out x n = out y n

variable {Q : Type v} {N : Type w} {R : Type v'} {K : Type w'}
    {P : DigitOrder Q N} {S : DigitOrder R K}

/-- A continuous reading of the target name as a source name. Source
branches are the ground branches. Current branches may include new ones.
The refinement property expresses the availability of the preimage
condition. Its conclusion refers to individual digits only. -/
structure ReadingChart (P : DigitOrder Q N) (S : DigitOrder R K) (a : N) (p : Q) where
  code : BinaryReading
  sourceName : K
  start : R
  ground : R → Set Tape
  current : R → Set Tape
  approximate : ∀ s, S.stronger s start → ∀ y ∈ current s, ∀ d,
    ∃ x ∈ ground s, RectAgree d x y
  realize : ∀ s, S.stronger s start → ∀ x ∈ ground s, ∀ d,
    ∃ t, S.stronger t s ∧ ∃ y, RectAgree d x y ∧
      ∀ n b, S.bit t sourceName n b → code.out y n = b
  persist : ∀ s t, S.stronger t s → ∀ n b,
    S.bit s sourceName n b → S.bit t sourceName n b
  pull : ∀ s, S.stronger s start →
    ∃ q, P.stronger q p ∧ ∀ n b, (∀ y ∈ current s, code.out y n = b) → P.bit q a n b

namespace ReadingChart

variable {a : N} {p : Q} (D : ReadingChart P S a p)

theorem ground_bit {s : R} (hs : S.stronger s D.start) {n : ℕ} {b : Bool}
    (hb : S.bit s D.sourceName n b) : ∀ x ∈ D.ground s, D.code.out x n = b := by
  intro x hx
  obtain ⟨d, hd⟩ := D.code.window n
  obtain ⟨t, ht, y, he, hy⟩ := D.realize s hs x hx d
  exact (hd x y he).trans (hy n b (D.persist s t ht n b hb))

theorem current_bit {s : R} (hs : S.stronger s D.start) {n : ℕ} {b : Bool}
    (hb : S.bit s D.sourceName n b) : ∀ y ∈ D.current s, D.code.out y n = b := by
  intro y hy
  obtain ⟨d, hd⟩ := D.code.window n
  obtain ⟨x, hx, he⟩ := D.approximate s hs y hy d
  exact (hd x y he).symm.trans (D.ground_bit hs hb x hx)

theorem lift_set {u : Set ℕ} (h : S.solves D.sourceName D.start u) :
    P.solves a p u := by
  obtain ⟨s, b, hs, hb⟩ := h
  obtain ⟨q, hq, hp⟩ := D.pull s hs
  exact ⟨q, b, hq, fun n hn => hp n b (D.current_bit hs (hb n hn))⟩

end ReadingChart

def ReadableFrom (P : DigitOrder Q N) (S : DigitOrder R K) : Prop :=
  ∀ a p, Nonempty (ReadingChart P S a p)

theorem ReadableFrom.thinning {old : Family}
    (h : ReadableFrom P S) (thin : S.Thinning old) : P.Thinning old := by
  intro a p d hd hinf
  obtain ⟨D⟩ := h a p
  obtain ⟨u, hu, hi, hsub, hs⟩ := thin D.sourceName D.start d hd hinf
  exact ⟨u, hu, hi, hsub, D.lift_set hs⟩

end RoyalCourtWOB
