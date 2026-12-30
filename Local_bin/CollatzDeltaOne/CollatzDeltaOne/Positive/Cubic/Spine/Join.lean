import CollatzDeltaOne.Positive.Cubic.Spine.Trim

/-!
The block v is first in forward order. The inverse path reads u first,
so keeping the initial inverse tests constrains only u.
-/

noncomputable section
namespace CollatzDeltaOne.Positive.Cubic

open CollatzUniformPrefixBound Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

def link {n : ℕ} (u : Word n) : {m : ℕ} → Word m → Word (n+m)
  | 0, _ => u
  | m+1, v => firstBit (n+m) (v 0, link u (Fin.tail v))

private theorem first_tail {m : ℕ} (b : Bool) (v : Word m) :
    Fin.tail (firstBit m (b,v)) = v :=
  congrArg Prod.snd ((firstBit m).symm_apply_apply (b,v))

theorem link_head {n m : ℕ} (u : Word n) (b : Bool) (v : Word m) :
    link u (firstBit m (b,v)) = firstBit (n+m) (b, link u v) := by
  have hh : (firstBit m (b,v)) 0 = b :=
    congrArg Prod.fst ((firstBit m).symm_apply_apply (b,v))
  rw [link, hh, first_tail]

theorem link_sum (n m : ℕ) (f : Word (n+m) → ℝ) :
    (∑ w, f w) = ∑ u : Word n, ∑ v : Word m, f (link u v) := by
  induction m with
  | zero => simp [link, Word, Fintype.card_fun]
  | succ m ih =>
    let g : Word (n+m) → ℝ := fun w =>
      f (firstBit (n+m) (false,w)) + f (firstBit (n+m) (true,w))
    refine (sum_cons (n+m) f).trans ?_
    refine (ih g).trans ?_
    refine sum_congr rfl ?_
    intro u _
    refine Eq.trans ?_ (sum_cons m (fun v => f (link u v))).symm
    refine sum_congr rfl ?_
    intro v _
    rw [link_head u false v, link_head u true v] <;> rfl

theorem link_wt {n m : ℕ} (u : Word n) (v : Word m) :
    wt (link u v) = wt u + wt v := by
  induction m with
  | zero => simp [link, wt]
  | succ m ih =>
    have hv : wt v = wt (Fin.tail v) + (v 0).toNat := by rw [wt]
    rw [link, wt_head, ih (Fin.tail v), hv, Nat.add_assoc]

theorem link_offset {n m : ℕ} (u : Word n) (v : Word m) :
    offset (link u v) = 2^m * offset u + 3^(wt u) * offset v := by
  induction m with
  | zero => simp [link, offset]
  | succ m ih =>
    have hv : offset v = 2 * offset (Fin.tail v) +
        3^(wt (Fin.tail v)) * (v 0).toNat := by rw [offset]
    rw [link, offset_head, ih (Fin.tail v), link_wt u (Fin.tail v),
      pow_add (3 : ℕ) (wt u) (wt (Fin.tail v)), pow_succ 2 m, hv]
    ring

theorem link_keep {n m : ℕ} (u : Word n) (v : Word m) :
    keep n m (link u v) ↔ survives u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [link, keep]
    have ht := first_tail (m := n+m) (v 0) (link u (Fin.tail v))
    exact (iff_of_eq (congrArg (keep n m) ht)).trans (ih (Fin.tail v))

theorem link_survives {n m : ℕ} (u : Word n) (v : Word m)
    (h : survives (link u v)) : survives u := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [link, survives, first_tail] at h
    exact ih (Fin.tail v) h.1

end CollatzDeltaOne.Positive.Cubic
end
