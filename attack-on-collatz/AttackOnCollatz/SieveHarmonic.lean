import AttackOnCollatz.SieveCRT

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- Only existence of a squarefree-square decomposition is needed.
Strong induction removes a prime square whenever n is not squarefree. -/
theorem odd_squarefree_square_decomp (n : ℕ) :
    0<n → n%2=1 →
    ∃ a b : ℕ, 0<a ∧ a%2=1 ∧ Squarefree a ∧ 0<b ∧ n=a*b^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn ho
      by_cases hs : Squarefree n
      · exact ⟨n,1,hn,ho,hs,by decide,by simp⟩
      · have hnot : ¬ ∀ p : ℕ, Nat.Prime p → ¬ p*p ∣ n :=
          fun h => hs (Nat.squarefree_iff_prime_squarefree.mpr h)
        push_neg at hnot
        obtain ⟨p,hp,hdiv⟩ := hnot
        obtain ⟨k,hk⟩ := hdiv
        have hkpos : 0<k := by
          by_contra h
          have hk0 : k=0 := by omega
          rw [hk0,mul_zero] at hk
          omega
        have hp2 := hp.two_le
        have h4 : 4≤p*p := by
          calc
            4=2*2 := by decide
            _≤p*p := Nat.mul_le_mul hp2 hp2
        have hklt : k<n := by
          calc
            k<4*k := by omega
            _≤(p*p)*k := Nat.mul_le_mul_right k h4
            _=n := hk.symm
        have hkn : k∣n := ⟨p*p,by rw [hk]; ring⟩
        have hkodd : k%2=1 := by
          rcases Nat.mod_two_eq_zero_or_one k with h|h
          · have h2 : 2∣n := (Nat.dvd_of_mod_eq_zero h).trans hkn
            have hz := Nat.mod_eq_zero_of_dvd h2
            omega
          · exact h
        obtain ⟨a,b,ha,hao,has,hb,hab⟩ := ih k hklt hkpos hkodd
        refine ⟨a,b*p,ha,hao,has,Nat.mul_pos hb hp.pos,?_⟩
        rw [hk,hab]
        ring

def oddStarts (z : ℕ) : Finset ℕ :=
  (starts z).filter (fun n => n%2=1)

def oddHarmonic (z : ℕ) : ℝ :=
  ∑ n ∈ oddStarts z, (n : ℝ)⁻¹

def squareReciprocalSum (z : ℕ) : ℝ :=
  ∑ n ∈ starts z, ((n : ℝ)^2)⁻¹

theorem starts_succ_insert (n : ℕ) :
    starts (n+1)=insert (n+1) (starts n) := by
  ext m
  simp only [starts,Finset.mem_Icc,Finset.mem_insert]
  omega

theorem squareReciprocalSum_succ (n : ℕ) :
    squareReciprocalSum (n+1)=squareReciprocalSum n+
      (((n+1 : ℕ) : ℝ)^2)⁻¹ := by
  unfold squareReciprocalSum
  rw [starts_succ_insert,Finset.sum_insert]
  · ring
  · simp [starts]

/-- A finite telescoping upper bound, avoiding an infinite zeta sum. -/
theorem squareReciprocalSum_succ_bound (n : ℕ) :
    squareReciprocalSum (n+1)≤2-((n+1 : ℕ) : ℝ)⁻¹ := by
  induction n with
  | zero => norm_num [squareReciprocalSum,starts]
  | succ n ih =>
      have hstep :
          (((n+2 : ℕ) : ℝ)^2)⁻¹ ≤
            ((n+1 : ℕ) : ℝ)⁻¹-((n+2 : ℕ) : ℝ)⁻¹ := by
        let a : ℝ := (n : ℝ)+1
        let b : ℝ := (n : ℝ)+2
        have ha : 0<a := by dsimp [a]; positivity
        have hb : 0<b := by dsimp [b]; positivity
        have hab : a≤b := by dsimp [a,b]; linarith
        have hba : b-a=1 := by dsimp [a,b]; ring
        have hprod : a*b≤b^2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hab hb.le
        have hle : (b^2)⁻¹≤(a*b)⁻¹ := by
          simpa only [one_div] using
            (one_div_le_one_div_of_le (mul_pos ha hb) hprod)
        have he : (a*b)⁻¹=a⁻¹-b⁻¹ := by
          field_simp [ha.ne',hb.ne'] <;> linarith
        have hh := hle.trans_eq he
        simpa [a,b,Nat.cast_add] using hh
      change squareReciprocalSum (n+2)≤2-((n+2 : ℕ) : ℝ)⁻¹
      rw [show n+2=n+1+1 by omega,squareReciprocalSum_succ]
      change squareReciprocalSum (n+1)+(((n+2 : ℕ) : ℝ)^2)⁻¹≤_
      linarith only [ih,hstep]

theorem squareReciprocalSum_le_two (z : ℕ) : squareReciprocalSum z≤2 := by
  cases z with
  | zero => simp [squareReciprocalSum,starts]
  | succ n =>
      exact (squareReciprocalSum_succ_bound n).trans
        (sub_le_self _ (by positivity))

/-- The selected squarefree-square decomposition stays inside the literal
finite divisor support times the positive square-factor interval. -/
theorem oddStarts_square_cover (z n : ℕ) (hn : n∈oddStarts z) :
    ∃ v : ℕ × ℕ, v∈(oddSquarefreeDivisors z).product (starts z) ∧
      v.1*v.2^2=n := by
  have hn' := Finset.mem_filter.mp hn
  have hnI := Finset.mem_Icc.mp hn'.1
  obtain ⟨a,b,ha,hao,has,hb,hab⟩ :=
    odd_squarefree_square_decomp n hnI.1 hn'.2
  have hbs : 1≤b^2 := by positivity
  have haN : a≤n := by
    calc
      a=a*1 := by simp
      _≤a*b^2 := Nat.mul_le_mul_left a hbs
      _=n := hab.symm
  have hbN : b≤n := by
    have hb2 : b≤b^2 := by
      rw [pow_two]
      exact (show b=1*b by simp).le.trans
        (Nat.mul_le_mul_right b (show 1≤b by omega))
    calc
      b≤b^2 := hb2
      _=1*b^2 := by simp
      _≤a*b^2 := Nat.mul_le_mul_right _ ha
      _=n := hab.symm
  refine ⟨(a,b),Finset.mem_product.mpr ⟨?_,?_⟩,hab.symm⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha,haN.trans hnI.2⟩,hao,has⟩
  · exact Finset.mem_Icc.mpr ⟨hb,hbN.trans hnI.2⟩

/-- An injection into a finite product suffices. No unique factorization
normal form, asymptotic density, or squarefree counting theorem is assumed. -/
theorem oddHarmonic_le_squarefree_product (z : ℕ) :
    oddHarmonic z≤oddSquarefreeHarmonic z*squareReciprocalSum z := by
  classical
  let S := oddStarts z
  let D := oddSquarefreeDivisors z
  let f : ℕ → ℕ × ℕ := fun n =>
    if h : n∈S then Classical.choose (oddStarts_square_cover z n h) else (1,1)
  have hf : ∀ n∈S, f n∈D.product (starts z) ∧ (f n).1*(f n).2^2=n := by
    intro n hn
    dsimp only [f]
    rw [dif_pos hn]
    exact Classical.choose_spec (oddStarts_square_cover z n hn)
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro n hn m hm he
    have h1 := (hf n hn).2
    have h2 := (hf m hm).2
    rw [he] at h1
    exact h1.symm.trans h2
  let F : ℕ × ℕ → ℝ := fun v => (v.1 : ℝ)⁻¹*((v.2 : ℝ)^2)⁻¹
  have hterms : ∀ n∈S, (n : ℝ)⁻¹=F (f n) := by
    intro n hn
    have hmul : ((f n).1 : ℝ)*((f n).2 : ℝ)^2=(n : ℝ) := by
      exact_mod_cast (hf n hn).2
    change (n : ℝ)⁻¹=((f n).1 : ℝ)⁻¹*((((f n).2 : ℝ)^2))⁻¹
    rw [← hmul,mul_inv_rev]
    ring
  have hsub : S.image f ⊆ D.product (starts z) := by
    intro v hv
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
    exact (hf n hn).1
  unfold oddHarmonic
  change (∑ n ∈ S, (n : ℝ)⁻¹)≤_
  calc
    _=∑ n ∈ S,F (f n) := Finset.sum_congr rfl hterms
    _=∑ v ∈ S.image f,F v := (Finset.sum_image hinj).symm
    _≤∑ v ∈ D.product (starts z),F v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun v _ _ => by dsimp [F]; positivity)
    _=∑ a ∈ D,∑ b ∈ starts z,F (a,b) :=
      Finset.sum_product D (starts z) F
    _=∑ a ∈ D,(a : ℝ)⁻¹*squareReciprocalSum z := by
      apply Finset.sum_congr rfl
      intro a ha
      unfold squareReciprocalSum
      rw [Finset.mul_sum] <;> rfl
    _=_ := by
      unfold oddSquarefreeHarmonic
      rw [Finset.sum_mul]

theorem oddHarmonic_le_twice_squarefree (z : ℕ) :
    oddHarmonic z≤2*oddSquarefreeHarmonic z := by
  have hG : 0≤oddSquarefreeHarmonic z := by
    unfold oddSquarefreeHarmonic
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    _≤oddSquarefreeHarmonic z*squareReciprocalSum z :=
      oddHarmonic_le_squarefree_product z
    _≤oddSquarefreeHarmonic z*2 :=
      mul_le_mul_of_nonneg_left (squareReciprocalSum_le_two z) hG
    _=_ := mul_comm _ _

/-- Pair each positive even index with its preceding odd index. -/
theorem harmonic_le_twice_oddHarmonic (z : ℕ) :
    (∑ n ∈ starts z,(n : ℝ)⁻¹)≤2*oddHarmonic z := by
  classical
  let E := (starts z).filter (fun n => ¬ n%2=1)
  let O := oddStarts z
  let f : ℕ → ℕ := fun n => n-1
  have hmem : ∀ n∈E, 2≤n ∧ f n∈O := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hi := Finset.mem_Icc.mp hn'.1
    have he : n%2=0 := by omega
    have h2 : 2≤n := by omega
    refine ⟨h2,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩
    · dsimp [f]
      omega
  have hinj : Set.InjOn f (E : Set ℕ) := by
    intro n hn m hm he
    have h1 := (hmem n hn).1
    have h2 := (hmem m hm).1
    dsimp [f] at he
    omega
  have hsub : E.image f⊆O := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
    exact (hmem n hn).2
  have heven : (∑ n ∈ E,(n : ℝ)⁻¹)≤oddHarmonic z := by
    calc
      _≤∑ n ∈ E,(f n : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        have h2 := (hmem n hn).1
        have hp : 0<(f n : ℝ) := by
          dsimp [f]
          exact_mod_cast (show 0<n-1 by omega)
        have hle : (f n : ℝ)≤(n : ℝ) := by
          dsimp [f]
          exact_mod_cast Nat.sub_le n 1
        simpa only [one_div] using one_div_le_one_div_of_le hp hle
      _=∑ m ∈ E.image f,(m : ℝ)⁻¹ := (Finset.sum_image hinj).symm
      _≤oddHarmonic z := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => by positivity)
  have hsplit : (∑ n ∈ O,(n : ℝ)⁻¹)+(∑ n ∈ E,(n : ℝ)⁻¹)=
      ∑ n ∈ starts z,(n : ℝ)⁻¹ :=
    Finset.sum_filter_add_sum_filter_not (starts z) (fun n => n%2=1) (fun n => (n : ℝ)⁻¹)
  rw [← hsplit]
  change oddHarmonic z+(∑ n ∈ E,(n : ℝ)⁻¹)≤_
  linarith only [heven]

/-- Exact logarithmic denominator for the chosen odd-squarefree sieve. -/
theorem native_oddSquarefreeHarmonic_log_lower (z : ℕ) :
    Real.log ((z+1 : ℕ) : ℝ)/4≤oddSquarefreeHarmonic z := by
  have hh : Real.log ((z+1 : ℕ) : ℝ)≤∑ n ∈ starts z,(n : ℝ)⁻¹ := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,starts]
      using log_add_one_le_harmonic z
  have h1 := harmonic_le_twice_oddHarmonic z
  have h2 := oddHarmonic_le_twice_squarefree z
  linarith only [hh,h1,h2]

end AttackOnCollatz
