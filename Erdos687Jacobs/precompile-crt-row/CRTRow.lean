import Mathlib

set_option autoImplicit false
noncomputable section
namespace AttackOnCollatz

/-- Positive integer interval used by the exact CRT row counter. -/
def starts (X : ℕ) : Finset ℕ := Finset.Icc 1 X

/-- Literal residue count on the positive integer interval [1,X]. -/
def intervalResidue (X M s : ℕ) : Finset ℕ :=
  (starts X).filter (fun n => n % M = s)

/-- Every complete block contributes one element, and the final incomplete
block contributes at most one. Prove this by injections, not enumeration. -/
theorem intervalResidue_card_bounds (X M s : ℕ) (hM : 0 < M) (hs : s < M) :
    X/M ≤ (intervalResidue X M s).card ∧
      (intervalResidue X M s).card ≤ X/M+1 := by
  classical
  let A := intervalResidue X M s
  let a := if s=0 then M else s
  have ha0 : 0<a := by dsimp [a]; split <;> omega
  have haM : a≤M := by dsimp [a]; split <;> omega
  have haMod : a%M=s := by
    by_cases h : s=0
    · simp [a,h]
    · simp [a,h,Nat.mod_eq_of_lt hs]
  have hfull : M*(X/M)≤X := by
    have hh := Nat.mod_add_div X M
    omega
  have hlo : (Finset.range (X/M)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ => M*k+a)
    · intro k hk
      have hk' : k<X/M := Finset.mem_range.mp hk
      have hle : M*k+a≤X := by
        calc
          M*k+a≤M*(k+1) := by rw [Nat.mul_succ]; omega
          _≤M*(X/M) := Nat.mul_le_mul_left M (by omega)
          _≤X := hfull
      have hmod : (M*k+a)%M=s := by
        have h : M*k+a ≡ a [MOD M] := Nat.ModEq.modulus_mul_add
        change (M*k+a)%M=a%M at h
        exact h.trans haMod
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by exact le_trans (Nat.succ_le_of_lt ha0) (Nat.le_add_left _ _),hle⟩,hmod⟩
    · intro k hk j hj he
      have he' : M*k+a=M*j+a := he
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel he')
  have hhi : A.card ≤ (Finset.range (X/M+1)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n/M)
    · intro n hn
      have hn' := Finset.mem_filter.mp (show n∈A from hn)
      have hnX := (Finset.mem_Icc.mp hn'.1).2
      have hdiv : n/M≤X/M := Nat.div_le_div_right hnX
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv)
    · intro n hn m hm he
      have hn' := (Finset.mem_filter.mp (show n∈A from hn)).2
      have hm' := (Finset.mem_filter.mp (show m∈A from hm)).2
      have hmod : n%M=m%M := hn'.trans hm'.symm
      have hq : n/M=m/M := he
      calc
        n=n%M+M*(n/M) := (Nat.mod_add_div n M).symm
        _=m%M+M*(m/M) := by rw [hmod,hq]
        _=m := Nat.mod_add_div m M
  constructor
  · simpa only [Finset.card_range,A] using hlo
  · simpa only [Finset.card_range,A] using hhi

theorem intervalResidue_error_le_one (X M s : ℕ) (hM : 0<M) (hs : s<M) :
    |((intervalResidue X M s).card : ℝ)-(X : ℝ)/(M : ℝ)|≤1 := by
  obtain ⟨hlo,hhi⟩ := intervalResidue_card_bounds X M s hM hs
  have hMr : 0<(M : ℝ) := by exact_mod_cast hM
  have hrem : X%M<M := Nat.mod_lt X hM
  have hdiv := Nat.mod_add_div X M
  have hdivR : ((X%M : ℕ) : ℝ)+(M : ℝ)*((X/M : ℕ) : ℝ)=(X : ℝ) := by
    exact_mod_cast hdiv
  have hremR : ((X%M : ℕ) : ℝ)<(M : ℝ) := by exact_mod_cast hrem
  have hrem0 : 0≤((X%M : ℕ) : ℝ) := by positivity
  have hflo : ((X/M : ℕ) : ℝ)≤(X : ℝ)/(M : ℝ) := by
    apply (le_div_iff₀ hMr).mpr
    calc
      _=(M : ℝ)*((X/M : ℕ) : ℝ) := by ring
      _≤_ := by linarith
  have hfhi : (X : ℝ)/(M : ℝ)≤((X/M : ℕ) : ℝ)+1 := by
    apply (div_le_iff₀ hMr).mpr
    calc
      _≤(M : ℝ)*((X/M : ℕ) : ℝ)+(M : ℝ) := by linarith
      _=_ := by ring
  have hloR : ((X/M : ℕ) : ℝ)≤((intervalResidue X M s).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : ((intervalResidue X M s).card : ℝ)≤((X/M : ℕ) : ℝ)+1 := by
    exact_mod_cast hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end AttackOnCollatz
