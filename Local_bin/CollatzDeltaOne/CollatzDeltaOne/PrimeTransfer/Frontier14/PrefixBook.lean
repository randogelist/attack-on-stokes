import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixWord

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open CollatzAP

/-- Distinct high odd sources cannot occur on a single forward orbit,
and a source cannot return to itself after a positive number of steps. -/
def Terminal (S : Finset ℕ) : Prop :=
  ∀ y ∈ S, ∀ z ∈ S, ∀ k : ℕ, orbit k y = z → k = 0

/-- The arithmetic condition used for a last high odd source. -/
structure Band (S : Finset ℕ) (A : ℕ) : Prop where
  high : ∀ y ∈ S, A ≤ y
  odd : ∀ y ∈ S, y % 2 = 1
  later : ∀ y ∈ S, ∀ k : ℕ, 0 < k → orbit k y % 2 = 1 → orbit k y < A

variable {S : Finset ℕ}

theorem Band.terminal {A : ℕ} (h : Band S A) : Terminal S := by
  intro y hy z hz k he
  by_contra hn
  have ho : orbit k y % 2 = 1 := by rw [he]; exact h.odd z hz
  have hl := h.later y hy k (Nat.pos_of_ne_zero hn) ho
  rw [he] at hl
  exact hl.not_ge (h.high z hz)

/-- Compare the two arrival times before comparing the words. -/
theorem arrivals (h : Terminal S) {x y z a b : ℕ}
    (hy : y ∈ S) (hz : z ∈ S) (ha : orbit a x = y) (hb : orbit b x = z) :
    a = b ∧ y = z := by
  have hab : a = b := by
    rcases le_total a b with hl|hl
    · have he : orbit (b-a) y = z := by
        rw [← ha, ← orbit_add, Nat.sub_add_cancel hl, hb]
      have := h y hy z hz _ he
      omega
    · have he : orbit (a-b) z = y := by
        rw [← hb, ← orbit_add, Nat.sub_add_cancel hl, ha]
      have := h z hz y hy _ he
      omega
  rw [hab] at ha
  exact ⟨hab,ha.symm.trans hb⟩

/-- The inverse code is fixed by its stop and length. Including the
empty extension in free also excludes duplicate indices for one word. -/
structure Book (S : Finset ℕ) where
  codes : ℕ → Finset ℕ
  stop : ℕ → ℕ → ℕ
  depth : ℕ → ℕ → ℕ
  lands : ∀ y ∈ S, ∀ i ∈ codes y, orbit (depth y i) (stop y i) = y
  free : ∀ y ∈ S, ∀ i ∈ codes y, ∀ j ∈ codes y, ∀ w : List ℕ,
    invWord (stop y j) (depth y j) = invWord (stop y i) (depth y i) ++ w → i = j

namespace Book
variable (p : Book S)

def code (y i : ℕ) := invWord (p.stop y i) (p.depth y i)
def mass (y : ℕ) := ∑ i ∈ p.codes y, weight (p.code y i)
def Safe (E : Finset ℕ) : Prop :=
  ∀ y ∈ S, ∀ i ∈ p.codes y,
    0 < p.stop y i ∧ ¬ 3 ∣ p.stop y i ∧ p.stop y i % 3^2091 ∉ E

/-- If one stop reaches the other, the second code is an initial
segment of the first inverse word. Prefix-freeness forces equal labels. -/
theorem recover (h : Terminal S) {y z i j k : ℕ}
    (hy : y ∈ S) (hi : i ∈ p.codes y) (hz : z ∈ S) (hj : j ∈ p.codes z)
    (link : orbit k (p.stop y i) = p.stop z j) : y = z ∧ i = j := by
  have hb : orbit (p.depth z j + k) (p.stop y i) = z := by
    rw [orbit_add, link, p.lands z hz j hj]
  obtain ⟨ht,ey⟩ := arrivals h hy hz (p.lands y hy i hi) hb
  subst z
  refine ⟨rfl, (p.free y hy j hj i hi (invWord (p.stop y i) k) ?_).symm⟩
  rw [ht, invWord_add, link]

/-- A common return time permits cancellation even when the attached
suffixes differ. No code ever depends on the chosen suffix. -/
theorem back {L k x z a b : ℕ} (ha : orbit L a = x) (hb : orbit L b = z)
    (hk : orbit k a = b) : orbit k x = z := by
  rw [← ha, ← orbit_add, Nat.add_comm, orbit_add, hk, hb]

theorem unique (h : Terminal S) {L k y z i j a b : ℕ}
    (hy : y ∈ S) (hi : i ∈ p.codes y) (hz : z ∈ S) (hj : j ∈ p.codes z)
    (ha : orbit L a = p.stop y i) (hb : orbit L b = p.stop z j)
    (hk : orbit k a = b) : y = z ∧ i = j :=
  p.recover h hy hi hz hj (back ha hb hk)

end Book

end CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
end
