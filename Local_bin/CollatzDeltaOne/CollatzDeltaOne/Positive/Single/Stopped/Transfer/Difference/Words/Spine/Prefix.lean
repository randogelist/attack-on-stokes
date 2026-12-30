import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Truncate
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Fair
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Reciprocal
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Spine.Scale

/-!
The actual fair prefixes of section 21.5, in forward word order.
v contains the first 2j inverse bits. u contains the later bits up to
the aligned cut. 'keep' may impose any additional prefix tests. The
offset cuts are imposed even when 'keep' is the full event.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n j m k r t : ℕ}

def keptMass (a : ℝ) (keep : Word n → Word (2*j) → Prop)
    (u : Word n) (v : Word (2*j)) : ℝ :=
  if keep u v ∧ (offset v : ℝ)/2^(2*j) ≤ Real.exp (9*a/2) ∧
      (jointCode u v : ℝ)/2^(n+2*j) ≤ 1 + (offset v : ℝ)/2^(2*j) then
    1 / 2^(n+2*j)
  else 0

def residueAt (perm : ℕ → Equiv.Perm (Fin m)) (hm : 0 < m)
    (u : Word n) (v : Word (2*j)) : Fin m :=
  perm (wt u + wt v) ⟨jointCode u v % m, Nat.mod_lt _ hm⟩

def prefixLaw (a : ℝ) (keep : Word n → Word (2*j) → Prop)
    (perm : ℕ → Equiv.Perm (Fin m)) (hm : 0 < m) : Fin k → Fin m → ℝ :=
  fairLaw (residueAt perm hm) (keptMass a keep)

theorem prefix_atoms {s : ℕ} {a : ℝ} (ha : 1 ≤ a)
    (keep : Word n → Word (2*j) → Prop)
    (perm : ℕ → Equiv.Perm (Fin m)) (hm : 0 < m)
    (hl : m ≤ 2^(n+2*j)) (hk : n+2*j < k)
    (hs : 0 < s) (hn : n+2*j = 2*s ∨ n+2*j+1 = 2*s) (hj : 50*((j:ℝ)+1)^2 ≤ s) :
    AtomBounds a (fun b : Fin k => countWeight s b.val) (prefixLaw a keep perm hm) := by
  have hp (u : Word n) (v : Word (2*j)) :
      0 ≤ keptMass a keep u v ∧ keptMass a keep u v ≤ 1 / 2^(n+2*j) := by
    unfold keptMass
    split <;> constructor <;> first | exact le_rfl | positivity
  refine atoms_of_fair (a := a) (n := n) (h := 2*j) hk
    (fun b : Fin k => countWeight s b.val) (residueAt (n := n) (j := j) perm hm) (keptMass a keep)
    (trimmedOffset (Real.exp (9*a/2))) hl hp ?_
    (fun v => trimmed_nonneg (Real.exp_pos (9*a/2)).le v) (early_moment (2*j) ha) ?_ ?_
  · intro u x v y hw he
    unfold residueAt at he
    rw [hw] at he
    exact congrArg Fin.val ((perm (wt x + wt y)).injective he)
  · intro u v huv
    unfold keptMass at huv
    split at huv
    · rename_i h
      change (jointCode u v : ℝ) / 2^(n+2*j) ≤ 1 + trimmedOffset (Real.exp (9*a/2)) v
      rw [trimmedOffset,min_eq_left h.2.1]
      exact h.2.2
    · exact (lt_irrefl _ huv).elim
  · intro v
    change (∑ u : Word n, countWeight s (wt u + wt v) * keptMass a keep u v) ≤ _
    calc
      _ ≤ ∑ u : Word n, countWeight s (wt u + wt v) * (1 / 2^(n+2*j)) :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hp u v).2 countWeight_pos.le
      _ = (∑ u : Word n, countWeight s (wt u + wt v)) / 2^(n+2*j) := by
        rw [← sum_mul,← mul_div_assoc,mul_one]
      _ ≤ (152/100*2^n) / 2^(n+2*j) :=
        div_le_div_of_nonneg_right (suffix_weight hs hn hj v) (by positivity)
      _ = _ := by rw [pow_add]; field_simp <;> ring

/-- NC114 for every such retained law. The permutation at each count
can absorb normalization by the power of two in the offset. -/
theorem nc114_words (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t)
    (htr : 100*t ≤ 101*r) (hj : (j:ℝ) ≤ 320 * Reserve.a (Real.log r) + 1)
    (hn : n+2*j = 2*middle r t ∨ n+2*j+1 = 2*middle r t)
    (hk : n+2*j < k) (keep : Word n → Word (2*j) → Prop)
    (perm : ℕ → Equiv.Perm (Fin (3^(remaining r t)))) :
    let α := prefixLaw (k := k) (Reserve.a (Real.log r)) keep perm (by positivity)
    (∑ b : Fin k, countWeight (middle r t) b.val *
      ((↑(3^(remaining r t) : ℕ) : ℝ) * ∑ z, α b z ^ 2)) ≤
      2 * (152/100) * (2 + 18*Reserve.a (Real.log r)) := by
  obtain ⟨hb,ha,hs,_,hh⟩ := scale_info hr hlt htr
  have hat := prefix_atoms ha keep perm (by positivity) (middle_modulus hb hlt hn) hk hs hn (hh j hj)
  exact atom_energy (w := fun b : Fin k => countWeight (middle r t) b.val)
    (show 0 < (3:ℕ)^(remaining r t) by positivity) (fun _ => countWeight_pos) hat

/-- A prefix can have either length parity. -/
def PrefixAt (r t : ℕ) (α : Fin k → Fin (3^(remaining r t)) → ℝ) : Prop :=
  ∃ (j n : ℕ) (keep : Word n → Word (2*j) → Prop)
    (perm : ℕ → Equiv.Perm (Fin (3^(remaining r t)))),
    (j:ℝ) ≤ 320 * Reserve.a (Real.log r) + 1 ∧
    (n+2*j = 2*middle r t ∨ n+2*j+1 = 2*middle r t) ∧ n+2*j < k ∧
    α = prefixLaw (Reserve.a (Real.log r)) keep perm (by positivity)

theorem at_atoms {α : Fin k → Fin (3^(remaining r t)) → ℝ}
    (hr : Real.exp shifted ≤ (r:ℝ)) (hlt : r ≤ t) (htr : 100*t ≤ 101*r)
    (h : PrefixAt r t α) :
    AtomBounds (Reserve.a (Real.log r)) (fun b => countWeight (middle r t) b.val) α := by
  obtain ⟨hb,ha,hs,_,hh⟩ := scale_info hr hlt htr
  obtain ⟨j,n,keep,perm,hj,hn,hk,rfl⟩ := h
  exact prefix_atoms ha keep perm (by positivity) (middle_modulus hb hlt hn) hk hs hn (hh j hj)

#print axioms nc114_words
end CollatzDeltaOne.Positive.Single.Steering
end
