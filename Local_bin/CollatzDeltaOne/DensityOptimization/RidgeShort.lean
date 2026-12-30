import CollatzDeltaOne.Positive.RidgeGap

/-!
Short returns to the fixed ridge address. An offset has a simple upper
bound. Checking the possible residue intervals for 24 lengths and eight
mark counts excludes short returns without enumerating words.

Longer collisions are allowed. The final theorem gives the bounds needed
to charge their prefix weights.
-/
namespace CollatzDeltaOne.Ridge
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def ShortNoReturn : Prop :=
  ∀ d m B : ℕ, 0 < d → d ≤ 24 → m ≤ 7 → Offset d m B →
    ¬ (2^d * address ≡ B + 3^m * address [MOD period])

theorem offset_bound {d m B : ℕ} (h : Offset d m B) : B ≤ 3^m * 2^d := by
  induction h with
  | empty => decide
  | @unmarked d m B _ ih =>
    calc
      _ ≤ 2 * (3^m * 2^d) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (2:ℕ) d]; ring
  | @marked d m B _ ih =>
    have hp : (3:ℕ)^m ≤ 3^m * 2^d := Nat.le_mul_of_pos_right _ (by positivity)
    calc
      _ ≤ 2 * (3^m * 2^d) + 3^m * 2^d :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) hp
      _ = 3 * (3^m * 2^d) := by ring
      _ ≤ 6 * (3^m * 2^d) := Nat.mul_le_mul_right _ (by decide : 3 ≤ 6)
      _ = _ := by rw [pow_succ (3:ℕ) m, pow_succ (2:ℕ) d]; ring

-- The interval of possible residues on the right never wraps modulo
-- period, and the residue on the left lies strictly outside it.
private theorem residue_table (d m : ℕ) (hd : 1 ≤ d) (hu : d ≤ 24) (hm : m ≤ 7) :
    3^m * 2^d + (3^m * address) % period < period ∧
    ((2^d * address) % period < (3^m * address) % period ∨
      3^m * 2^d + (3^m * address) % period < (2^d * address) % period) := by
  interval_cases d <;> interval_cases m <;> decide

theorem short_no_return : ShortNoReturn := by
  intro d m B hd hu hm ho he
  obtain ⟨hwrap,hsep⟩ := residue_table d m hd hu hm
  have hb := offset_bound ho
  have hlt : B + (3^m * address) % period < period :=
    lt_of_le_of_lt (Nat.add_le_add_right hb _) hwrap
  have hmod : B + 3^m * address ≡ B + (3^m * address) % period [MOD period] :=
    (Nat.mod_modEq (3^m * address) period).symm.add_left B
  have hx := he.trans hmod
  change (2^d * address) % period = (B + (3^m * address) % period) % period at hx
  rw [Nat.mod_eq_of_lt hlt] at hx
  rw [hx] at hsep
  rcases hsep with h | h
  · exact (not_lt_of_ge (Nat.le_add_left _ _)) h
  · exact (not_lt_of_ge (Nat.add_le_add_right hb _)) h

theorem cut_gap {x M : ℕ → ℕ} {n u v : ℕ} (ht : InverseTrace x M n)
    (cu : Cut x M u) (cv : Cut x M v) (huv : u < v) (hv : v+34743 ≤ n) :
    24 < v-u ∧ v-u ≤ 358 ∧ M u ≤ M v ∧ M v ≤ M u + 7 := by
  obtain ⟨hd,hmarks⟩ := block_gap ht cu cv huv hv
  have hlong : 24 < v-u := by
    apply lt_of_not_ge
    intro hs
    obtain ⟨m,B,hm,ho,he⟩ := trace_offset ht (u+34743) (v-u) (by omega)
    have hend : u+34743+(v-u) = v+34743 := by omega
    rw [hend] at hm he
    apply short_no_return (v-u) m B (by omega) hs (by omega) ho
    refine (cu.terminal.mul_left (2^(v-u))).symm.trans ?_
    rw [he]
    exact (cv.terminal.mul_left (3^m)).add_left B
  rw [cu.total, cv.total] at hmarks
  obtain ⟨k,_,hk,_,_⟩ := trace_offset ht u (v-u) (by omega)
  rw [Nat.add_sub_of_le huv.le] at hk
  exact ⟨hlong, hd, by omega, by omega⟩

def History.prefixMarks (a : History) : ℕ := marks a.endpoint a.sourceTime a.prefixLen

theorem history_eq {a b : History} (he : a.endpoint = b.endpoint)
    (hl : a.prefixLen = b.prefixLen) : a = b := by
  rcases a with ⟨x,n,u,hu,hn,cu⟩
  rcases b with ⟨y,k,v,hv,hk,cv⟩
  change x = y at he
  change u = v at hl
  subst y
  subst v
  have hnk := last_unique hn hk
  subst k
  rfl

theorem history_gap {a b : History} (he : a.endpoint = b.endpoint)
    (hl : a.prefixLen < b.prefixLen) :
    24 < b.prefixLen - a.prefixLen ∧ b.prefixLen - a.prefixLen ≤ 358 ∧
    a.prefixMarks ≤ b.prefixMarks ∧ b.prefixMarks ≤ a.prefixMarks + 7 := by
  rcases a with ⟨x,n,u,hu,hn,cu⟩
  rcases b with ⟨y,k,v,hv,hk,cv⟩
  change x = y at he
  change u < v at hl
  subst y
  have hnk := last_unique hn hk
  subst k
  exact cut_gap (back_trace x n) cu cv hl hv

#print axioms short_no_return
#print axioms history_eq
#print axioms history_gap

end CollatzDeltaOne.Ridge
