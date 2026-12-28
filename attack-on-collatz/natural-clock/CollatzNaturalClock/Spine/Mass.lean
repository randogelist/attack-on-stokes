import CollatzNaturalClock.Spine.Defs

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- A free shortcut segment before any leading or trailing halvings.
    The terminal ratio bounds its full positive affine correction.
    The prefix condition allows one extra odd input at odd lengths. -/
structure Row (e m d x : ℕ) : Prop where
  terminal : site x (2*m) = 2^e
  odds : oddCount x (2*m) = m-d
  high : ∀ i : ℕ, i ≤ 2*m → 1 < site x i
  imbalance : ∀ i : ℕ, i ≤ 2*m → 2 * oddCount x i ≤ i+1
  lo : 3 * (4^m * 2^e) ≤ 4 * (3^(m-d) * x)
  hi : 3^(m-d) * x < 4^m * 2^e

noncomputable def rows (e m d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (4^m * 2^e)).filter (Row e m d)

theorem row_mem {e m d x : ℕ} : x ∈ rows e m d ↔ Row e m d x := by
  classical
  rw [rows, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hx : 1 * x ≤ 3^(m-d) * x :=
    Nat.mul_le_mul_right _ (show 0 < (3 : ℕ)^(m-d) by positivity)
  rw [one_mul] at hx
  exact hx.trans_lt h.hi

/-- An arithmetic specialization of the window d ≍ √m in BX106. -/
def Central (m d : ℕ) : Prop :=
  d ≤ m ∧ d ^ 2 ≤ 4 * m ∧ m ≤ 16 * d ^ 2

/-- The count in (225), restricted to the single anchor 2^e. -/
def LocalMass : Prop :=
  ∃ e A M : ℕ, 1 ≤ A ∧ ∀ m d : ℕ, M ≤ m → Central m d →
    4^m ≤ A * m * 3^(m-d) * (rows e m d).card

namespace BX106

/-- The low 2m bits parametrize all forward shortcut parity words.
    The last 2k bits of the word are read in inverse order. -/
def tailOnes (m k z : ℕ) : ℕ :=
  oddCount z (2*m) - oddCount z (2*(m-k))

def test (e B m d k z : ℕ) : Prop :=
  oddCount z (2*m) = m-d ∧
  (∀ i : ℕ, i ≤ m → oddCount z (2*i) ≤ i) ∧
  (∀ i : ℕ, i ≤ 97*k/100 → 20 * tailOnes m i z ≤ 21*i + 20*B) ∧
  site z (2*m) % 3^(tailOnes m k z) = 2^e % 3^(tailOnes m k z)

/-- The numerator of a fair weighted count, even at the last cut.
    No terminal Collatz row or successful first hit occurs in this test. -/
noncomputable def words (e B m d k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (4^m)).filter (test e B m d k)

noncomputable def mass (e B m d k : ℕ) : ℕ :=
  ∑ z ∈ words e B m d k, 3^(tailOnes m k z)

def cap (B : ℕ) : ℕ := 3^(B+4)

/-- The whole analytic input is visible. The first comparison supplies
    the seed at one fixed cut. The second bounds each downward change
    with a telescoping reserve. Both comparisons use only integers. -/
def Control : Prop :=
  ∃ e B A K M : ℕ, 1 ≤ A ∧ K < M ∧ 4 < M ∧ 32 * cap B ≤ 2^e ∧
    ∀ m d : ℕ, M ≤ m → Central m d →
    (K+1+A) * 4^m ≤ (K+1) * (A * m * mass e B m d K) ∧
    ∀ k : ℕ, K ≤ k → k < m →
      (k+1) * (k+2) * (A * m * mass e B m d k) ≤
      (k+1) * (k+2) * (A * m * mass e B m d (k+1)) + A * 4^m

theorem telescope {K m A V : ℕ} (u : ℕ → ℕ) (hK : K ≤ m)
    (seed : (K+1+A)*V ≤ (K+1)*u K)
    (drop : ∀ k : ℕ, K ≤ k → k < m →
      (k+1)*(k+2)*u k ≤ (k+1)*(k+2)*u (k+1) + A*V) : V ≤ u m := by
  have aux : ∀ k : ℕ, K ≤ k → k ≤ m → (k+1+A)*V ≤ (k+1)*u k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => seed
    | succ k hle ih =>
      intro hkm
      have h := Nat.mul_le_mul_left (k+2) (ih (by omega))
      have h' := drop k hle (by omega)
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < k+1 by omega)
      change (k+1) * ((k+2+A)*V) ≤ (k+1) * ((k+2)*u (k+1))
      linarith only [h, h']
  have endpt := aux m hK le_rfl
  exact Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right V (Nat.le_add_right (m+1) A)).trans endpt)
    (by omega)

end BX106
end CollatzNaturalClock
