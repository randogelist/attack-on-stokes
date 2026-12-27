import LihWang.WX02.Spine.TablePacked

/-!
Every relabeling is checked against the original word, and an elimination
may only refer to an earlier node. The address never certifies equality.
-/
noncomputable section
namespace LihWang.WX02.SixReplay.Reduction
open Finset
abbrev Edges := List ℕ

def address (e : Edges) : ℕ := (e.map fun a => 8 ^ (6 * (a / 10) + a % 10)).sum

def act (p : ℕ) (i : Fin 6) : Fin 6 := idx (p / 6 ^ i.val)

def actEdge (u v : ℕ) (a : ℕ) : ℕ :=
  10 * (act u (idx (a / 10))).val + (act v (idx (a % 10))).val

def reversible (p : ℕ) : Bool :=
  (List.range 6).all fun i => decide (act (p / 46656) (act p (idx i)) = idx i)

private def perm (p : ℕ) (h : reversible p = true) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (act p) (Finite.injective_iff_bijective.mp
    (show Function.LeftInverse (act (p / 46656)) (act p) from by
      intro i
      unfold reversible at h
      have hh := of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
      have he : idx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [he] at hh
      exact hh).injective)

def allowed (e : Edges) : Bool :=
  decide (e.length ≤ 6 ∧ ∀ a ∈ e, a / 10 < 6 ∧ a % 10 < 6)

private theorem allowed_sound {e : Edges} (he : allowed e = true) : Allowed e := by
  unfold Allowed
  unfold allowed at he
  exact of_decide_eq_true he

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

structure Rule where
  row : Bool
  r : Fin 6
  c : Fin 6
  tail : Edges

namespace Rule

def headWord (s : Rule) : Edges := (10 * s.r.val + s.c.val) :: s.tail
def slot (s : Rule) : Fin 6 := if s.row then s.r else s.c
def used (s : Rule) : Finset (Fin 6) :=
  ((List.range s.slot.val).map idx).toFinset

def child (s : Rule) (i : Fin 6) : Edges :=
  if s.row then (10 * i.val + s.c.val) :: s.tail
  else (10 * s.r.val + i.val) :: s.tail

def den (s : Rule) (q : ℕ) : ℕ :=
  if s.row then 6 - s.used.card
  else if q = 3 then 1 else 7 + q - s.used.card

def kids (s : Rule) (q : ℕ) : Finset (Fin 6) :=
  if s.row then s.used else if q = 3 then ∅ else s.used

def valid (s : Rule) : Bool :=
  allowed s.tail && decide (s.tail.length < 6 ∧ s.slot ∉ s.used ∧
    ∀ a ∈ s.tail, (if s.row then idx (a / 10) else idx (a % 10)) ∈ s.used)

theorem equation {q : ℕ} (hq : q < 4) {L : WordValues} (h : Relations q L)
    (s : Rule) (ok : s.valid = true) :
    (s.den q : ℝ) * L s.headWord + ∑ i ∈ s.kids q, L (s.child i) = 0 := by
  unfold valid at ok
  obtain ⟨ht,hw⟩ := splitAnd ok
  obtain ⟨hlen,hnot,hmem⟩ := of_decide_eq_true hw
  have hc : s.used.card ≤ 6 := by simpa using card_le_univ s.used
  cases hr : s.row with
  | true =>
    simp only [slot, hr, if_true] at hnot hmem
    simp only [den, kids, headWord, child, hr, if_true, Nat.cast_sub hc, Nat.cast_ofNat]
    exact h.row s.used s.r s.c s.tail hlen (allowed_sound ht) hnot hmem
  | false =>
    simp only [slot, hr, Bool.false_eq_true, if_false] at hnot hmem
    by_cases h3 : q = 3
    · have hzero := h.moment h3 s.r s.c s.tail hlen (allowed_sound ht)
        (fun a ha he => hnot (he ▸ hmem a ha))
      simp [den, kids, headWord, hr, h3, hzero]
    · have hc' : s.used.card ≤ 7 + q := by omega
      simp only [den, kids, headWord, child, hr, Bool.false_eq_true, if_false,
        if_neg h3, Nat.cast_sub hc']
      exact h.finite (by omega) s.used s.r s.c s.tail hlen (allowed_sound ht) hnot hmem
end Rule

structure Cell where
  vector : List ℤ
  packed : ℤ
  correct : packed = Packed.pack (fun j => vector.getD j 0)

def cell (v : List ℤ) : Cell := ⟨v, Packed.pack (fun j => v.getD j 0), rfl⟩

structure Book where
  route : ℕ → ℕ
  rule : ℕ → Rule
  data : ℕ → ℕ → Cell

namespace Book
variable (D : Book)

def node (i : ℕ) : Edges := if i < 40 then atomEdges i else (D.rule i).headWord

def point (q i j : ℕ) : ℤ := (D.data q i).vector.getD j 0

def index (e : Edges) : ℕ := D.route (address e) % 512
def rowKey (e : Edges) : ℕ := D.route (address e) / 512
def colKey (e : Edges) : ℕ := D.rowKey e / (46656 * 46656)

def matchWord (limit : ℕ) (e : Edges) : Bool :=
  decide (D.index e < limit) && (allowed e && (allowed (D.node (D.index e)) &&
    (reversible (D.rowKey e) && (reversible (D.colKey e) &&
      decide ((e.map (actEdge (D.rowKey e) (D.colKey e))).Perm (D.node (D.index e)))))))

theorem match_sound {q : ℕ} {L : WordValues} (h : Relations q L)
    {limit : ℕ} {e : Edges} (good : D.matchWord limit e = true) :
    D.index e < limit ∧ L e = L (D.node (D.index e)) := by
  simp only [matchWord, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨hi,ha,hb,hr,hc,he⟩ := good
  refine ⟨hi, ?_⟩
  have hrw := h.relabel e (allowed_sound ha) (perm _ hr) (perm _ hc)
  exact hrw.symm.trans (h.reorder (allowed_sound hb) he.symm).symm

def scaleZ : ℕ → ℤ
  | 0 => 3628800
  | 1 => 29030400
  | 2 => 261273600
  | _ => 518400

theorem basis_scale (L : WordValues) (q : ℕ) (hq : q < 4) (i : Fin 40) :
    (scaleZ q : ℝ) * basisOf L q i = L (atomEdges i.val) := by
  unfold basisOf
  interval_cases q <;> norm_num [scaleZ, normalizer] <;> ring

def stepOK (q i : ℕ) : Bool :=
  if i < 40 then true else
    let s := D.rule i
    s.valid && decide (0 < s.den q ∧ ∀ j ∈ s.kids q, D.matchWord i (s.child j) = true)

def coeffOK (q i j : ℕ) : Bool :=
  decide (|D.point q i j| ≤ 10^15) &&
  if i < 40 then decide (D.point q i j = if j = i then scaleZ q else 0) else
    let s := D.rule i
    decide ((s.den q : ℤ) * D.point q i j +
      (∑ l ∈ s.kids q, D.point q (D.index (s.child l)) j) = 0)

def nodeOK (q i : ℕ) : Bool :=
  D.stepOK q i && (List.range 40).all (D.coeffOK q i)

theorem entry {q i j : ℕ} (h : D.nodeOK q i = true) (hj : j < 40) :
    D.coeffOK q i j = true := by
  unfold nodeOK at h
  exact List.all_eq_true.mp (splitAnd h).2 j (List.mem_range.mpr hj)

theorem leaf {q i : ℕ} (hq : q < 4) (hi : i < 40) (ok : D.nodeOK q i = true)
    (L : WordValues) :
    L (D.node i) = evaluate (basisOf L q) (D.point q i) := by
  have he (j : Fin 40) :
      D.point q i j.val = if j.val = i then scaleZ q else 0 := by
    have hh := D.entry ok j.isLt
    simp only [coeffOK, Bool.and_eq_true, if_pos hi, decide_eq_true_eq] at hh
    exact hh.2
  rw [node, if_pos hi, evaluate, sum_eq_single_of_mem (⟨i,hi⟩ : Fin 40) (mem_univ _)]
  · rw [he, if_pos (show (⟨i,hi⟩ : Fin 40).val = i from rfl)]
    exact (basis_scale L q hq ⟨i,hi⟩).symm
  · intro j _ hj
    have hn : j.val ≠ i := fun e => hj (Fin.ext e)
    rw [he, if_neg hn, Int.cast_zero, zero_mul]

theorem branch {q i : ℕ} (hi : ¬ i < 40) (ok : D.nodeOK q i = true)
    (B : Fin 40 → ℝ) :
    ((D.rule i).den q : ℝ) * evaluate B (D.point q i) +
      (∑ l ∈ (D.rule i).kids q,
        evaluate B (D.point q (D.index ((D.rule i).child l)))) = 0 := by
  let s := D.rule i
  have he (j : Fin 40) :
      (s.den q : ℤ) * D.point q i j.val +
        (∑ l ∈ s.kids q, D.point q (D.index (s.child l)) j.val) = 0 := by
    have hh := D.entry ok j.isLt
    simp only [coeffOK, Bool.and_eq_true, if_neg hi, decide_eq_true_eq] at hh
    exact hh.2
  unfold evaluate
  rw [mul_sum, sum_comm, ← sum_add_distrib]
  refine sum_eq_zero ?_
  intro j _
  have hx := congrArg (Int.cast : ℤ → ℝ) (he j)
  push_cast at hx
  rw [← mul_assoc, ← sum_mul, ← add_mul, hx, zero_mul]

theorem node_sound {q N : ℕ} (hq : q < 4) {L : WordValues} (h : Relations q L)
    (good : ∀ i, i < N → D.nodeOK q i = true) (i : ℕ) (hi : i < N) :
    L (D.node i) = evaluate (basisOf L q) (D.point q i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < 40
    · exact D.leaf hq small (good i hi) L
    let s := D.rule i
    have hh := good i hi
    simp only [nodeOK, stepOK, if_neg small, Bool.and_eq_true, decide_eq_true_eq] at hh
    have hs : s.valid = true := hh.1.1
    have hp : 0 < s.den q := hh.1.2.1
    have hm : ∀ j ∈ s.kids q, D.matchWord i (s.child j) = true := hh.1.2.2
    have hsum : (∑ j ∈ s.kids q, L (s.child j)) =
        ∑ j ∈ s.kids q, evaluate (basisOf L q) (D.point q (D.index (s.child j))) := by
      refine sum_congr rfl ?_
      intro j hj
      obtain ⟨hl,he⟩ := D.match_sound h (hm j hj)
      exact he.trans (ih _ hl (hl.trans hi))
    have hc := s.equation hq h hs
    rw [hsum] at hc
    have hd := D.branch small (good i hi) (basisOf L q)
    rw [node, if_neg small]
    apply mul_left_cancel₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < s.den q).ne'
    exact add_right_cancel (hc.trans hd.symm)

def run (N q : ℕ) (f : Form) (v : ℕ → ℤ) : Bool :=
  Packed.test f v (fun e => (D.data q (D.index e)).packed) (D.matchWord N)

theorem sound {q N : ℕ} (hq : q < 4) {L : WordValues} (h : Relations q L)
    (good : ∀ i, i < N → D.nodeOK q i = true)
    (f : Form) (v : ℕ → ℤ) (hr : D.run N q f v = true) :
    assess L f = evaluate (basisOf L q) v := by
  refine Packed.sound (basisOf L q) L (fun e => D.point q (D.index e))
    (fun e => (D.data q (D.index e)).packed) (D.matchWord N) ?_ f v hr
  intro e he
  obtain ⟨hi,hl⟩ := D.match_sound h he
  refine ⟨hl.trans (D.node_sound hq h good _ hi), (D.data q (D.index e)).correct, ?_⟩
  intro j hj
  have hv := D.entry (good _ hi) hj
  unfold coeffOK at hv
  exact of_decide_eq_true (splitAnd hv).1

end Book
end LihWang.WX02.SixReplay.Reduction
end
