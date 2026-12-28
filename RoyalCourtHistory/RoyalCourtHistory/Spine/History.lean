import RoyalCourtHistory.Spine.Suffix

/-! Exact histories are sets of all proper right divisors. Distinct
realizations can never be proper right divisors of one another. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

def Realizes (p : Set Orbit) (x : Orbit) : Prop := ∀ t, t ∈ p ↔ Proper t x

structure Seed (p : Set Orbit) where
  d : ℕ → Orbit
  inj : Function.Injective d
  mem : ∀ i, Realizes p (d i)

variable {p : Set Orbit} {x y t : Orbit} {L : Point}

theorem realizes_eq (hx : Realizes p x) (hy : Realizes p y) (hs : Suffix x y) : x = y := by
  rcases suffix_cases hs with e | hp
  · exact e
  · have hh := (hx x).mp ((hy x).mpr hp)
    exact (lt_irrefl x hh.lt).elim

theorem suffix_outside (hy : Realizes p y) (ht : t ∉ p) (h : Suffix t (prod x y)) :
    Suffix y t := by
  rcases suffix_chain (suffix_prod x y) h with h' | h'
  · exact h'
  · rcases suffix_cases h' with e | k
    · rw [e]
      exact suffix_self _
    · exact (ht ((hy t).mpr k)).elim

theorem sum_history (hl : WeakP L) (s : Seed p) (a : ℕ → Orbit) :
    Realizes p (sumType L (fun i => prod (a i) (s.d i))) := by
  intro t
  rw [proper_sum hl]
  constructor
  · exact fun ht => L.of_forall (fun i =>
      suffix_extend (a i) (((s.mem i t).mp ht).suffix))
  · intro h
    by_contra ht
    have hh : L.large (fun i => Suffix (s.d i) t) :=
      L.mono h (fun i hi => suffix_outside (s.mem i) ht hi)
    obtain ⟨i,hi⟩ := L.witness hh
    obtain ⟨j,hj,hij⟩ := L.witness (L.both hh (hl.free i))
    have he : s.d i = s.d j := by
      rcases suffix_chain hi hj with h' | h'
      · exact realizes_eq (s.mem i) (s.mem j) h'
      · exact (realizes_eq (s.mem j) (s.mem i) h').symm
    exact (Nat.ne_of_lt hij) (s.inj he)

/-- A sequence for (177), equipped with the common factor for (182). -/
structure Ladder (p : Set Orbit) extends Seed p where
  mark : Point
  free : Free mark
  above : ∀ n, cls mark ≤ d n
  grow : ∀ n, prod (cls mark) (d n) ≤ d (n+1)
  increasing : StrictMono d

def raiseType (L : Point) (s : Seed p) (x : Orbit) : Orbit :=
  sumType L (fun i => prod (prod (cls L) x) (s.d i))

theorem raise_bound (L : Point) (s : Seed p) (x : Orbit) :
    prod (cls L) x ≤ raiseType L s x :=
  sum_lower (L.of_forall (fun i => le_prod (prod (cls L) x) (s.d i)))

/-- No prescribed increasing chain is assumed. The seed can be unordered. -/
def makeLadder (hl : WeakP L) (s : Seed p) : Ladder p := by
  let b : ℕ → Orbit := Nat.rec (motive := fun _ => Orbit) (raiseType L s (cls L)) (fun _ z => raiseType L s z)
  have succ (n : ℕ) : b (n+1) = raiseType L s (b n) := rfl
  have grow (n : ℕ) : prod (cls L) (b n) ≤ b (n+1) := by
    rw [succ]
    exact raise_bound _ _ _
  have inc : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hc : Proper (b n) (prod (cls L) (b n)) := ⟨L,hl.free,rfl⟩
    exact lt_of_lt_of_le hc.lt (grow n)
  have good (x : Orbit) : Realizes p (raiseType L s x) :=
    sum_history hl s (fun _ => prod (cls L) x)
  have high (x : Orbit) : cls L ≤ raiseType L s x :=
    sum_outer L (fun i => prod (prod (cls L) x) (s.d i))
  refine { d := b, inj := inc.injective, mem := ?_, mark := L, free := hl.free,
           above := ?_, grow := grow, increasing := inc }
  · intro n
    cases n with
    | zero => exact good (cls L)
    | succ k => exact good (b k)
  · intro n
    cases n with
    | zero => exact high (cls L)
    | succ k => exact high (b k)

end
end RoyalCourtHistory
