import AttackOnCollatz.SieveEnergy

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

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
        ⟨Finset.mem_Icc.mpr ⟨by omega,hle⟩,hmod⟩
    · intro k hk j hj he
      have he' : M*k+a=M*j+a := he
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel he')
  have hhi : A.card ≤ (Finset.range (X/M+1)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n/M)
    · intro n hn
      have hn' := Finset.mem_filter.mp (show n∈A from hn)
      have hnX := (Finset.mem_Icc.mp hn'.1).2
      have hdiv : n/M≤X/M := Nat.div_le_div_right hnX
      exact Finset.mem_range.mpr (by omega)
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

/-- Odd sieve divisors have lcm coprime to every dyadic modulus. -/
theorem dyadic_coprime_lcm (t z d e : ℕ)
    (hd : d∈oddSquarefreeDivisors z) (he : e∈oddSquarefreeDivisors z) :
    Nat.Coprime (2^t) (Nat.lcm d e) := by
  have hdOdd := (Finset.mem_filter.mp hd).2.1
  have heOdd := (Finset.mem_filter.mp he).2.1
  have hd2 : ¬ 2 ∣ d := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have he2 : ¬ 2 ∣ e := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have hlcm : Nat.lcm d e ∣ d*e :=
    Nat.lcm_dvd_iff.mpr ⟨⟨e,rfl⟩,⟨d,Nat.mul_comm d e⟩⟩
  have hlcm2 : ¬ 2 ∣ Nat.lcm d e := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp (h.trans hlcm) with hh|hh
    · exact hd2 hh
    · exact he2 hh
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr hlcm2).pow_left t

/-- CRT identifies the two divisibility tests and the dyadic residue with
one literal residue class modulo q*lcm(d,e). No equidistribution assumption. -/
theorem dyadicSieveRow_error (X t r z d e : ℕ) (hr : r<2^t)
    (hd : d∈oddSquarefreeDivisors z) (he : e∈oddSquarefreeDivisors z) :
    |sieveRowCount (dyadicProgression X t r) d e -
        ((X : ℝ)/(2 : ℝ)^t)/(Nat.lcm d e : ℝ)|≤1 := by
  classical
  let q : ℕ := 2^t
  let l := Nat.lcm d e
  have hq : 0<q := by dsimp [q]; positivity
  have hd0 : d≠0 := Nat.ne_of_gt (mem_oddSquarefreeDivisors_bounds hd).1
  have he0 : e≠0 := Nat.ne_of_gt (mem_oddSquarefreeDivisors_bounds he).1
  have hl : 0<l := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0 he0)
  have hc : Nat.Coprime q l := dyadic_coprime_lcm t z d e hd he
  let k := Nat.chineseRemainder hc r 0
  let s : ℕ := k
  have hs : s<q*l := Nat.chineseRemainder_lt_mul hc r 0 hq.ne' hl.ne'
  have hrep : s ≡ r [MOD q] ∧ s ≡ 0 [MOD l] := k.property
  have hqr : r<q := hr
  have hset : (dyadicProgression X t r).filter (fun n => d∣n ∧ e∣n) =
      intervalResidue X (q*l) s := by
    ext n
    constructor
    · intro hn
      have hh := Finset.mem_filter.mp hn
      have hp := Finset.mem_filter.mp hh.1
      have h1 : n ≡ r [MOD q] := by
        change n%q=r%q
        rw [Nat.mod_eq_of_lt hqr]
        exact hp.2
      have h2 : n ≡ 0 [MOD l] :=
        Nat.modEq_zero_iff_dvd.mpr (Nat.lcm_dvd_iff.mpr hh.2)
      have hmod := Nat.chineseRemainder_modEq_unique hc h1 h2
      have hmod' : n%(q*l)=s := by
        change n%(q*l)=s%(q*l) at hmod
        rw [Nat.mod_eq_of_lt hs] at hmod
        exact hmod
      exact Finset.mem_filter.mpr ⟨hp.1,hmod'⟩
    · intro hn
      have hh := Finset.mem_filter.mp hn
      have hmod : n ≡ s [MOD q*l] := by
        change n%(q*l)=s%(q*l)
        rw [Nat.mod_eq_of_lt hs]
        exact hh.2
      obtain ⟨hqmod,hlmod⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hmod
      have h1 : n ≡ r [MOD q] := hqmod.trans hrep.1
      have h2 : n ≡ 0 [MOD l] := hlmod.trans hrep.2
      have h1' : n%q=r := by
        change n%q=r%q at h1
        rw [Nat.mod_eq_of_lt hqr] at h1
        exact h1
      have h2' : d∣n ∧ e∣n :=
        Nat.lcm_dvd_iff.mp (Nat.modEq_zero_iff_dvd.mp h2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hh.1,h1'⟩,h2'⟩
  have h := intervalResidue_error_le_one X (q*l) s (Nat.mul_pos hq hl) hs
  unfold sieveRowCount
  rw [hset]
  have hcast : ((q*l : ℕ) : ℝ)=(2 : ℝ)^t*(Nat.lcm d e : ℝ) := by
    simp [q,l]
  rw [hcast] at h
  simpa only [div_div] using h

/-- Finite dyadic sieve with both the energy and CRT row premises removed. -/
theorem native_dyadicClassCount_le_square_budget (X t r z : ℕ)
    (hr : r<2^t) (hz : 1≤z) :
    (dyadicClassCount X t r : ℝ) ≤
      (z : ℝ)+((X : ℝ)/(2 : ℝ)^t)*(oddSquarefreeHarmonic z)⁻¹+(z : ℝ)^4 :=
  dyadicClassCount_le_energy_closed_budget X t r z hz
    (fun d hd e he => dyadicSieveRow_error X t r z d e hr hd he)

end AttackOnCollatz
