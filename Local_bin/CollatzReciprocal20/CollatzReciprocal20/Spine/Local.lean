import CollatzReciprocal20.Spine.Statement
import CollatzReciprocal20.Spine.Parity
import CollatzReciprocal20.Spine.LocalCount

/- Finite part of the proof. Only the time of a new strict minimum
   is used. No independence of successive blocks is assumed. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP ConditionalClosure
open scoped Classical

def threshold (j : ℕ) : ℕ := 2 ^ (1000000 * j)
def lowCut (j : ℕ) : ℕ := 2 ^ (2 ^ j)
noncomputable def survivors (j X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (OrbitTail (threshold j))

theorem dyadic_cover {n r : ℕ} (hn : 0 < n) (hr : n < 2 ^ r) :
    ∃ k < r, n ∈ Ico (2^k) (2^(k+1)) := by
  induction r with
  | zero => simp at hr; omega
  | succ r ih =>
    by_cases h : n < 2 ^ r
    · obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, by omega, hk'⟩
    · exact ⟨r, Nat.lt_succ_self _, mem_Ico.mpr ⟨le_of_not_gt h, hr⟩⟩

private theorem next_record {k n : ℕ} (h : orbit k n < 2 ^ k) :
    ∃ t ≤ k, orbit t n < 2 ^ k ∧ ∀ i < t, 2 ^ k ≤ orbit i n := by
  have E : ∃ t, orbit t n < 2 ^ k := ⟨k,h⟩
  refine ⟨Nat.find E, Nat.find_min' E h, Nat.find_spec E, ?_⟩
  exact fun i hi => le_of_not_gt (Nat.find_min E hi)

private theorem concatenate_record {n t u y z : ℕ}
    (ht : ∀ i < t, z ≤ orbit i n) (hz : y ≤ z)
    (hu : IsRecord u y (orbit t n)) : IsRecord (u+t) y n := by
  refine ⟨by rw [orbit_add]; exact hu.1, ?_⟩
  intro i hi
  by_cases hit : i < t
  · exact hz.trans (ht i hit)
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hit)
    rw [add_comm t v, orbit_add]
    exact hu.2 v (by omega)

theorem record_exception {j r n : ℕ} (hj : 1 ≤ j)
    (hr : n < 2 ^ r) (ht : OrbitTail (threshold j) n) :
    ∃ t ≤ r*r, ∃ k < r, ∃ y ∈ exceptionalShell k,
      2^k ≤ y ∧ threshold j < y ∧ 1000000*j ≤ k ∧ IsRecord t y n := by
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    obtain ⟨k,hk,hkn⟩ := dyadic_cover ht.1 hr
    obtain ⟨hl,hu⟩ := mem_Ico.mp hkn
    have hc : threshold j < n := ht.2 0
    have hkj : 1000000*j ≤ k := by
      by_contra! hbad
      have hpow : 2^(k+1) ≤ threshold j :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    by_cases he : n ∈ exceptionalShell k
    · exact ⟨0, Nat.zero_le _, k,hk,n,he,hl,hc,hkj,rfl,by simp⟩
    obtain ⟨t,htk,hlt,htmin⟩ :=
      next_record (orbit_lt_shell (by omega : 1000000 ≤ k) hkn he)
    have hshift : OrbitTail (threshold j) (orbit t n) := by
      refine ⟨lt_of_le_of_lt (Nat.zero_le _) (ht.2 t), ?_⟩
      intro i
      rw [← orbit_add]
      exact ht.2 (i+t)
    obtain ⟨u,hu',l,hlk,y,hy,hy1,hy2,hy3,hrec⟩ := ih k hk hlt hshift
    have htime : u+t ≤ r*r := by
      have hm := Nat.mul_le_mul (show k+1 ≤ r by omega) (show k+1 ≤ r by omega)
      nlinarith
    exact ⟨u+t,htime,l,by omega,y,hy,hy1,hy2,hy3,
      concatenate_record htmin (hrec.le_start.trans hlt.le) hrec⟩

theorem small_sample {j X : ℕ} (hj : 1 ≤ j) (hX : X < lowCut j) :
    (survivors j X).card * 2^(50001*j) ≤ 8*X := by
  apply local_count (survivors j X) exceptionalShell
  · intro n hn
    obtain ⟨hn',ht⟩ := mem_filter.mp hn
    have hnX := (mem_Icc.mp hn').2
    obtain ⟨t,ht',k,hk,y,hy,hy1,hy2,hy3,hrec⟩ :=
      record_exception (r := 2^j) hj (hnX.trans_lt hX) ht
    have htime : t ≤ 2^(2*j) := by rwa [two_mul, pow_add]
    have hthreshold : 2^(2*j) ≤ threshold j :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact ⟨hnX,t,htime,k,hk.le,y,hy,hy1,hthreshold.trans hy2.le,hy3,hrec⟩
  · exact exceptionalShell_scaled j

end CollatzRS20
