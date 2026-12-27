import LihWang.WX02.Spine.SmallPacked

/-!
Certificate criterion for orders 4–6. A parent may occur more than once
in the zero marginal. Every other child goes to a strictly smaller node.
Checking all n terms avoids a separate counting lemma for unused labels.
Word lookup is checked by explicit permutation and transposition witnesses.
-/

noncomputable section
namespace LihWang.WX02.SmallReplay
open SixReplay Finset

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

abbrev Edges := List ℕ

/-- Each lookup supplies the target node and a permutation of either side.
A single Boolean selects optional transposition before the permutations. -/
structure Link (n : ℕ) where
  index : ℕ
  flipFirst : Bool
  rows : Equiv.Perm (Fin n)
  cols : Equiv.Perm (Fin n)

structure Cell where
  coords : List ℤ
  packed : ℤ
  correct : packed = Packed.pack (fun j => coords.getD j 0)

def cellData (v : List ℤ) : Cell :=
  ⟨v, Packed.pack (fun j => v.getD j 0), rfl⟩

structure Graph (n : ℕ) where
  source : ℕ → Edges
  data : ℕ → Cell
  tail : ℕ → Edges
  col : ℕ → Fin n
  route : Edges → Link n

variable {n : ℕ} [NeZero n]

namespace Graph
variable (D : Graph n)

def vector (k j : ℕ) : ℤ := (D.data k).coords.getD j 0

def node (k : ℕ) : Edges :=
  if k < 60 then atoms n k else D.source k

def target (e : Edges) : ℕ := (D.route e).index

def child (k : ℕ) (i : Fin n) : Edges :=
  (10*i.val + (D.col k).val) :: D.tail k

def nextNode (k : ℕ) (i : Fin n) : ℕ := D.target (D.child k i)

def translated (e : Edges) : Edges :=
  let f := if (D.route e).flipFirst then e.map (flip n) else e
  f.map (turn (D.route e).rows (D.route e).cols)

def matchesWord (e : Edges) : Bool :=
  decide ((D.translated e).Perm (D.node (D.target e)))

theorem matches_sound {L : WordValues} (h : Laws n L) {e : Edges}
    (ok : D.matchesWord e = true) : L e = L (D.node (D.target e)) := by
  unfold matchesWord at ok
  refine Eq.trans ?_ (h.reorder (of_decide_eq_true ok))
  simp only [translated, h.relabel]
  split_ifs
  · exact (h.transpose e).symm
  · rfl

/-- Leaf vectors are the coordinate axes in units of the common
denominator. All nontrivial local checks are integer zero sums. -/
def coefficientOK (k j : ℕ) : Bool :=
  if k < 60 then
    decide (D.vector k j = if j = k then ((n.factorial : ℤ)^2) else 0)
  else
    decide ((∑ i : Fin n, D.vector (D.nextNode k i) j) = 0)

def shapeOK (k : ℕ) : Bool :=
  if k < 60 then true else
    decide ((∃ i : Fin n, D.nextNode k i = k) ∧
      ∀ i : Fin n, D.nextNode k i ≤ k ∧ D.matchesWord (D.child k i) = true)

def nodeOK (k : ℕ) : Bool :=
  D.shapeOK k && ((List.range 60).all (D.coefficientOK k) &&
    (List.range 60).all fun j => decide (|D.vector k j| ≤ 10^15))

theorem coefficient {k : ℕ} (ok : D.nodeOK k = true) (j : Fin 60) :
    D.coefficientOK k j.val = true := by
  unfold nodeOK at ok
  exact List.all_eq_true.mp (splitAnd (splitAnd ok).2).1 j.val (List.mem_range.mpr j.isLt)

private theorem leaf {k : ℕ} (hk : k < 60) (ok : D.nodeOK k = true) (L : WordValues) :
    L (D.node k) = dot (base n L) (D.vector k) := by
  have he (j : Fin 60) :
      D.vector k j.val = if j.val = k then ((n.factorial : ℤ)^2) else 0 := by
    have hh := D.coefficient ok j
    rw [coefficientOK, if_pos hk] at hh
    exact of_decide_eq_true hh
  rw [node, if_pos hk, dot, sum_eq_single_of_mem (⟨k,hk⟩ : Fin 60) (mem_univ _)]
  · rw [he, if_pos (show (⟨k,hk⟩ : Fin 60).val = k from rfl)]
    have hf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
    unfold base
    rw [Int.cast_pow, Int.cast_natCast, mul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hf)]
  · intro j _ hj
    have hn : j.val ≠ k := fun e => hj (Fin.ext e)
    rw [he, if_neg hn, Int.cast_zero, zero_mul]

private theorem branch {k : ℕ} (hk : ¬ k < 60) (ok : D.nodeOK k = true)
    (B : Fin 60 → ℝ) :
    (∑ i : Fin n, dot B (D.vector (D.nextNode k i))) = 0 := by
  unfold dot
  rw [Finset.sum_comm]
  refine sum_eq_zero ?_
  intro j _
  have hh := D.coefficient ok j
  rw [coefficientOK, if_neg hk] at hh
  have he : (∑ i : Fin n, D.vector (D.nextNode k i) j.val) = 0 := of_decide_eq_true hh
  have hr := congrArg (Int.cast : ℤ → ℝ) he
  push_cast at hr
  rw [← sum_mul, hr, zero_mul]

/-- Every solution of the word laws agrees with the coordinates of the
verified graph. The error on the current parent has positive multiplicity
in a zero sum, and all other errors vanish by the induction hypothesis. -/
theorem node_sound {N : ℕ} {L : WordValues} (h : Laws n L)
    (good : ∀ k, k < N → D.nodeOK k = true) (k : ℕ) (hk : k < N) :
    L (D.node k) = dot (base n L) (D.vector k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 60
    · exact D.leaf small (good k hk) L
    have test := good k hk
    unfold nodeOK at test
    have hs := (splitAnd test).1
    rw [shapeOK, if_neg small] at hs
    obtain ⟨⟨r, hr⟩, hall⟩ := of_decide_eq_true hs
    let B := base n L
    let err (t : ℕ) := L (D.node t) - dot B (D.vector t)
    let I := univ.filter (fun i : Fin n => D.nextNode k i = k)
    have hpos : 0 < (I.card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩)
    have hz : (∑ i : Fin n, L (D.node (D.nextNode k i))) = 0 := by
      refine Eq.trans ?_ (h.marginal (D.col k) (D.tail k))
      exact sum_congr rfl fun i _ => (D.matches_sound h (hall i).2).symm
    have htotal : (∑ i : Fin n, err (D.nextNode k i)) = 0 := by
      unfold err
      rw [sum_sub_distrib, hz, D.branch small (good k hk), sub_zero]
    have hcancel : (I.card : ℝ) * err k = 0 := by
      calc
        _ = ∑ _i ∈ I, err k := by rw [sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ I, err (D.nextNode k i) := by
          refine sum_congr rfl ?_
          intro i hi
          rw [(mem_filter.mp hi).2]
        _ = ∑ i : Fin n, err (D.nextNode k i) := by
          refine sum_subset (filter_subset _ _) ?_
          intro i hi hnot
          have hne : D.nextNode k i ≠ k := fun he => hnot (mem_filter.mpr ⟨hi,he⟩)
          have hlt : D.nextNode k i < k := lt_of_le_of_ne (hall i).1 hne
          exact sub_eq_zero.mpr (ih _ hlt (hlt.trans hk))
        _ = 0 := htotal
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hpos.ne')

def hit (N : ℕ) (e : Edges) : Bool :=
  decide (D.target e < N) && D.matchesWord e

def run (N : ℕ) (f : Form) (v : ℕ → ℤ) : Bool :=
  Packed.test f v (fun e => (D.data (D.target e)).packed) (D.hit N)

theorem sound {N : ℕ} {L : WordValues} (h : Laws n L)
    (good : ∀ k, k < N → D.nodeOK k = true)
    (f : Form) (v : ℕ → ℤ) (ok : D.run N f v = true) :
    assess L f = dot (base n L) v := by
  refine Packed.sound (base n L) L (fun e => D.vector (D.target e))
    (fun e => (D.data (D.target e)).packed) (D.hit N) ?_ f v ok
  intro e he
  unfold hit at he
  obtain ⟨hi,hm⟩ := splitAnd he
  have ht : D.target e < N := of_decide_eq_true hi
  refine ⟨(D.matches_sound h hm).trans (D.node_sound h good _ ht),
    (D.data (D.target e)).correct, ?_⟩
  intro j hj
  have hn := good _ ht
  unfold nodeOK at hn
  have hb := (splitAnd (splitAnd hn).2).2
  exact of_decide_eq_true (List.all_eq_true.mp hb j (List.mem_range.mpr hj))

/-- Offsets 0, 3 and 7 are used for orders 4, 5 and 6. -/
def rowOK (N p : ℕ) : Bool :=
  D.run N (controlWords p) (rhs p) &&
    (witness p).all fun a => D.run N (generatorWords n a.1) (scaledEntry n a.1)

def verify (N first count : ℕ) : Bool :=
  (List.range N).all D.nodeOK &&
    (List.range count).all (fun z => D.rowOK N (first+z))

theorem row {N first count : ℕ} (ok : D.verify N first count = true)
    {L : WordValues} (h : Laws n L) (z : ℕ) (hz : z < count) {y : ℝ}
    (hy : y = assess L (controlWords (first+z))) : Row n L (first+z) y := by
  unfold verify at ok
  obtain ⟨hn,hs⟩ := splitAnd ok
  have good (k : ℕ) (hk : k < N) : D.nodeOK k = true :=
    List.all_eq_true.mp hn k (List.mem_range.mpr hk)
  have he := List.all_eq_true.mp hs z (List.mem_range.mpr hz)
  change D.rowOK N (first+z) = true at he
  unfold rowOK at he
  obtain ⟨ht,hg⟩ := splitAnd he
  refine ⟨hy.trans (D.sound h good _ _ ht), ?_⟩
  intro a ha
  have hc := D.sound h good (generatorWords n a.1) (scaledEntry n a.1)
    (List.all_eq_true.mp hg a ha)
  rw [generator_value h, dot_scaled] at hc
  exact hc.symm

end Graph

/-- Only finite Boolean tests on concrete combinatorial data remain. -/
structure Certificates : Prop where
  four : ∃ (D : Graph 4) (N : ℕ), D.verify N 0 3 = true
  five : ∃ (D : Graph 5) (N : ℕ), D.verify N 3 4 = true
  six : ∃ (D : Graph 6) (N : ℕ), D.verify N 7 5 = true

theorem Certificates.identities (C : Certificates) : Identities where
  four := by
    obtain ⟨D,N,ok⟩ := C.four
    intro L h z hz
    have hh := D.row ok h z hz (y := fourControl (diag 4 L) z)
      (by rw [zero_add]; exact four_form L z hz)
    rwa [zero_add] at hh
  five := by
    obtain ⟨D,N,ok⟩ := C.five
    intro L h z hz
    exact D.row ok h z hz (five_form L z hz)
  six := by
    obtain ⟨D,N,ok⟩ := C.six
    intro L h z hz
    exact D.row ok h z hz (six_form L z hz)

theorem Certificates.inputs (C : Certificates) : SmallInputs := LihWang.WX02.SmallReplay.inputs C.identities

end LihWang.WX02.SmallReplay
end
