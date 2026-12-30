import CollatzDeltaOne.Spine.OneCell.Initial

/-! A witness at precision m can be reused at precision n with 0 < 2n ≤ m. -/
namespace CollatzDeltaOne.OneCell
set_option autoImplicit false
set_option maxHeartbeats 850000

def Passes (p : ℚ) (m : ℕ) : Prop :=
  ∃ X T : ℕ, m ≤ X ∧ prefixCheck p m X T = true

def UnboundedTests (p : ℚ) : Prop :=
  ∀ R : ℕ, ∃ m : ℕ, R ≤ m ∧ Passes p m

private theorem scale_slack {n m : ℕ} (hn : 0 < n) (h : 2*n ≤ m) :
    (logFloor m : ℝ) + 1 / (m:ℝ) ≤ (logFloor n : ℝ) + 1 / (n:ℝ) := by
  have hm : 0 < m := by omega
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h' : 2 * (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
  have he : 1 / (3 * (n:ℝ)) + 1 / (2 * (n:ℝ)) ≤ 1 / (n:ℝ) := by
    field_simp
    <;> linarith only [hn']
  have hi := one_div_le_one_div_of_le (by positivity : 0 < 2 * (n:ℝ)) h'
  linarith only [(logFloor_bounds m hm).2.1,(logFloor_bounds n hn).2.2,hi,he]

/-- Reuse the same cutoff and the same ordinary orbit witnesses. -/
theorem reuse_test {p : ℚ} {n m X T : ℕ} (hn : 0 < n) (h : 2*n ≤ m)
    (ht : prefixCheck p m X T = true) : prefixCheck p n X T = true := by
  apply (check_iff p n X T).mpr
  exact ((check_iff p m X T).mp ht).trans_le
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scale_slack hn h) (by norm_num)) (by positivity))

theorem tests_of_unbounded {p : ℚ} (h : UnboundedTests p) : PrefixTests p := by
  intro n hn
  obtain ⟨m,hm,X,T,hx,ht⟩ := h (2*n)
  have hnm : n ≤ m := (show n ≤ 2*n by omega).trans hm
  exact ⟨X,T,hnm.trans hx,reuse_test hn hm ht⟩

theorem unbounded_of_tests {p : ℚ} (h : PrefixTests p) : UnboundedTests p :=
  fun R => ⟨R+1,Nat.le_succ R,h (R+1) (Nat.succ_pos R)⟩

theorem explicit_iff_unbounded :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔
      UnboundedTests (rationalReserve Q L) :=
  explicit_iff_prefix.trans ⟨unbounded_of_tests,tests_of_unbounded⟩

/-- A symbolic starting precision. No computation of this integer is used. -/
noncomputable def startPrecision : ℕ := (heldNat (2^(Q*L))).val

theorem startPrecision_eq : startPrecision = 2^(Q*L) :=
  (heldNat (2^(Q*L))).property

private theorem scale_pos (s n : ℕ) (h : s = 2^n) : 0 < s := by
  rw [h]
  exact pow_pos (by decide : 0 < (2:ℕ)) n

theorem start_pos : 0 < startPrecision :=
  scale_pos startPrecision (Q*L) startPrecision_eq

private theorem transfer_cutoff (s t X : ℕ) (h : s = t) :
    X ≤ 5*s ↔ X ≤ 5*t := by rw [h]

theorem seedRange_start (X : ℕ) : seedRange X = true ↔ X ≤ 5 * startPrecision :=
  (seedRange_iff X).trans
    (transfer_cutoff startPrecision (2^(Q*L)) X startPrecision_eq).symm

theorem initial_at_start (m : ℕ) (hm : 0 < m) (hs : m ≤ 5 * startPrecision) :
    prefixCheck (rationalReserve Q L) m m 0 = true :=
  initial_dyadic m m hm hm ((transfer_cutoff startPrecision (2^(Q*L)) m startPrecision_eq).mp hs)

theorem initial_prefix (m : ℕ) (hm : 0 < m) (hs : m ≤ 5 * startPrecision) :
    Passes (rationalReserve Q L) m :=
  ⟨m,0,le_rfl,initial_at_start m hm hs⟩

/-- The outstanding extension statement. The next precision, cutoff and
witness time can all be chosen anew. -/
def Extension : Prop :=
  ∀ m : ℕ, startPrecision ≤ m → Passes (rationalReserve Q L) m →
    ∃ k : ℕ, 2*m ≤ k ∧ Passes (rationalReserve Q L) k

private theorem unbounded_aux (p : ℚ) (s : ℕ) (hs : 0 < s) (h0 : Passes p s)
    (step : ∀ m : ℕ, s ≤ m → Passes p m → ∃ k : ℕ, 2*m ≤ k ∧ Passes p k) :
    UnboundedTests p := by
  have build (R : ℕ) : ∃ m : ℕ, s ≤ m ∧ R ≤ m ∧ Passes p m := by
    induction R with
    | zero => exact ⟨s,le_rfl,Nat.zero_le _,h0⟩
    | succ R ih =>
      obtain ⟨m,hm,hr,hpass⟩ := ih
      obtain ⟨k,hk,hpass'⟩ := step m hm hpass
      have hnext : m+1 ≤ k := by omega
      exact ⟨k,hm.trans ((Nat.le_succ m).trans hnext),
        (Nat.succ_le_succ hr).trans hnext,hpass'⟩
  intro R
  obtain ⟨m,_,hr,hpass⟩ := build R
  exact ⟨m,hr,hpass⟩

private theorem five_bound (x : ℕ) : x ≤ 5*x := by omega

theorem unbounded_of_extension (h : Extension) :
    UnboundedTests (rationalReserve Q L) :=
  unbounded_aux (rationalReserve Q L) startPrecision start_pos
    (initial_prefix startPrecision start_pos (five_bound startPrecision)) h

theorem explicit_iff_extension :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ Extension := by
  constructor
  · intro h m _ _
    exact explicit_iff_unbounded.mp h (2*m)
  · intro h
    exact explicit_iff_unbounded.mpr (unbounded_of_extension h)

end CollatzDeltaOne.OneCell
