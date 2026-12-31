import CollatzMonks.R4.Spine.Gap
import CollatzMonks.R3.Spine.Native
import CollatzMonks.Spine.Transfer

namespace CollatzMonks.R4

/-- Exact integer encoding of A(N)^2 B(T,N) ≤ N^(21/10). -/
def CX_ARITH_POWER : Prop :=
  ∀ L : ℕ, ∃ N T : ℕ, L ≤ N ∧ ((A N)^2 * B T N)^10 ≤ N^21

/-- Larger exponent 11/5. -/
def Relaxed : Prop :=
  ∀ L : ℕ, ∃ N T : ℕ, L ≤ N ∧ ((A N)^2 * B T N)^5 ≤ N^11

lemma relax (hp : CX_ARITH_POWER) : Relaxed := by
  intro L
  obtain ⟨N,T,hn,hu⟩ := hp (L+1)
  refine ⟨N,T,by omega,?_⟩
  by_contra! h
  have he : N^21 ≤ N^22 := by
    calc
      N^21 = N^21 * 1 := by ring
      _ ≤ N^21 * N := Nat.mul_le_mul_left _ (by omega)
      _ = N^22 := by ring
  have hb : (N^11)^2 < (((A N)^2 * B T N)^5)^2 := by
    rw [sq,sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h.le)
      (Nat.mul_lt_mul_of_pos_right h (lt_of_le_of_lt (Nat.zero_le _) h))
  rw [← pow_mul, ← pow_mul] at hb
  exact (not_lt_of_ge (hu.trans he)) hb

lemma fifth {a b d N : ℕ} (hn : 0 < N) (ha : N < d*a)
    (hu : (a^2*b)^5 ≤ N^11) : b^5 ≤ d^10*N := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N^10 by positivity)
  calc
    N^10 * b^5 ≤ (d*a)^10 * b^5 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha.le 10)
    _ = d^10 * (a^2*b)^5 := by ring
    _ ≤ d^10 * N^11 := Nat.mul_le_mul_left _ hu
    _ = N^10 * (d^10*N) := by ring

lemma ninth {k c N b : ℕ} (hn : k*(k*c^2)^9 < N) (hb : b^5 ≤ c*N) :
    k*b^9 < N^2 := by
  by_cases h : b ≤ k*c^2
  · have hN : 0 < N := by omega
    calc
      k*b^9 ≤ k*(k*c^2)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 9)
      _ < N := hn
      _ ≤ N^2 := by simpa [sq] using Nat.mul_le_mul_left N (show 1 ≤ N by omega)
  · have hN : 0 < N := by omega
    have hh : k*b^9*b < N^2*b := by
      calc
        k*b^9*b = k*(b^5)^2 := by ring
        _ ≤ k*(c*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
        _ = N^2*(k*c^2) := by ring
        _ < N^2*b := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    exact lt_of_not_ge (fun hg => hh.not_ge (Nat.mul_le_mul_right b hg))

theorem sparse_of_relaxed (hne : R3.Nonvanishing) (hr : Relaxed) : Sparse := by
  obtain ⟨d,M,hd⟩ := positive_share (R3.native_positive hne)
  intro k L
  obtain ⟨N,T,hn,hu⟩ := hr (L+M+k*(k*(d^10)^2)^9+1)
  refine ⟨N,T,by omega,?_⟩
  exact ninth (c := d^10) (by omega)
    (fifth (by omega) (hd N (by omega)) hu)

theorem power_of_collatz (h : Collatz) : CX_ARITH_POWER := by
  intro L
  obtain ⟨t,ht⟩ := zero_deadline h L
  exact ⟨L,t,le_rfl,by simp [ht t le_rfl]⟩

end CollatzMonks.R4
