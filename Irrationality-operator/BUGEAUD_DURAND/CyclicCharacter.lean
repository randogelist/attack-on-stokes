import BUGEAUD_DURAND.FourierWindow

/-! Exact cyclic character orthogonality and window reconstruction.
The root is a parameter of the cyclic character representation; no
analytic estimate or number-theoretic cancellation is assumed. -/
namespace BugeaudDurand.CyclicCharacter

open scoped BigOperators
open BugeaudDurand.FourierWindow

noncomputable section

/-- Elementary telescoping identity, avoiding any external DFT API. -/
theorem BD_character_geom {K : Type*} [Field K] (z : K) (n : ℕ) :
    (z-1)*(∑ l ∈ Finset.range n, z^l) = z^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

/-- Literal cyclic algebra data. For the complex character this is
the primitive M-th root of unity; these are structural identities. -/
structure RootCharacter (K : Type*) [Field K] (M : ℕ) where
  z : K
  period : z^M=1
  primitive : ∀ r : ℕ, r < M → r ≠ 0 → z^r ≠ 1

/-- Orthogonality on the canonical representatives. -/
theorem BD_character_orthogonal {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (r : ℕ) (hr : r < M) :
    (∑ l ∈ Finset.range M, Z.z^(l*r)) =
      if r=0 then (M:K) else 0 := by
  classical
  by_cases h : r=0
  · subst r
    simp
  · rw [if_neg h]
    have hsum : (∑ l ∈ Finset.range M, (Z.z^r)^l) = 0 := by
      have hp : (Z.z^r)^M = 1 := by
        rw [← pow_mul,mul_comm r M,pow_mul,Z.period,one_pow]
      have he := BD_character_geom (Z.z^r) M
      rw [hp,sub_self] at he
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Z.primitive r hr h))
    calc
      _ = ∑ l ∈ Finset.range M, (Z.z^r)^l := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [← pow_mul,mul_comm l r]
      _ = 0 := hsum

def phase (M r s : ℕ) : ℕ := (r+M-s)%M

theorem BD_phase_zero {M r s : ℕ}
    (hM : 0 < M) (hr : r < M) (hs : s < M) :
    phase M r s = 0 ↔ r=s := by
  unfold phase
  by_cases h : s ≤ r
  · have he : r+M-s = M+(r-s) := by omega
    have hl : r-s < M := by omega
    rw [he,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hl]
    omega
  · have hl : r+M-s < M := by omega
    rw [Nat.mod_eq_of_lt hl]
    omega

/-- Canonical cyclic Kronecker delta. -/
theorem BD_character_delta {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (hM : 0 < M) {r s : ℕ}
    (hr : r < M) (hs : s < M) :
    (∑ l ∈ Finset.range M, Z.z^(l*phase M r s)) =
      if r=s then (M:K) else 0 := by
  have hphase : phase M r s < M := Nat.mod_lt _ hM
  rw [BD_character_orthogonal Z (phase M r s) hphase]
  by_cases he : r=s
  · have hz := (BD_phase_zero hM hr hs).mpr he
    rw [if_pos hz,if_pos he]
  · have hz : phase M r s ≠ 0 := fun h => he ((BD_phase_zero hM hr hs).mp h)
    rw [if_neg hz,if_neg he]

/-- Window reconstruction without division: M times the exact
indicator equals the cyclic double character sum. -/
theorem BD_window_reconstruction {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (hM : 0 < M) (r b c : ℕ) (hr : r < M) :
    (∑ s ∈ residueWindow M b c,
      ∑ l ∈ Finset.range M, Z.z^(l*phase M r s)) =
        if r ∈ residueWindow M b c then (M:K) else 0 := by
  classical
  have he (s : ℕ) (hs : s ∈ residueWindow M b c) :
      s < M := by
    unfold residueWindow at hs
    exact Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  calc
    _ = ∑ s ∈ residueWindow M b c, if r=s then (M:K) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      exact BD_character_delta Z hM hr (he s hs)
    _ = _ := by
      by_cases h : r ∈ residueWindow M b c
      · rw [if_pos h]
        rw [Finset.sum_eq_single r]
        · simp
        · intro b hb hbr
          simp [Ne.symm hbr]
        · exact fun hn => False.elim (hn h)
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro s hs
        have hne : r ≠ s := by intro heq; subst s; exact h hs
        simp [hne]

#print axioms BD_character_geom
#print axioms BD_character_orthogonal
#print axioms BD_character_delta
#print axioms BD_window_reconstruction

end
end BugeaudDurand.CyclicCharacter
