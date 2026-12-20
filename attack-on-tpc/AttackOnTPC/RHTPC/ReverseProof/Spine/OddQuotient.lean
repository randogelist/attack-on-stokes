import AttackOnTPC.RHTPC.Spine.MellinRates
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Associated

/-!
# Cofinal equalities of the shifted LCM quotient

The arithmetic equivalence uses the jumps at primes and prime squares.
-/
set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

/-- Entries are 1, composites, and numbers two below a composite. -/
def shiftedEntries (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun a => ¬ a.Prime ∨ ¬ (a+2).Prime

def shiftedLCM (n : ℕ) : ℕ := (shiftedEntries n).lcm id

def qNumerator (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 n, shiftedLCM (n / j)

/-- Divide each even index 2j out twice to have exponent -1.
The floor in that factor is exactly ⌊⌊n/2⌋/j⌋. -/
def qDenominator (n : ℕ) : ℕ := qNumerator (n / 2) ^ 2

def QEqual (m : ℕ) : Prop :=
  qNumerator (2*m) * qDenominator (2*m+1) =
  qNumerator (2*m+1) * qDenominator (2*m)

def CofinalQEquality : Prop := ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ QEqual m

private theorem entry_bounds {a n : ℕ} (h : a ∈ shiftedEntries n) :
    1 ≤ a ∧ a ≤ n :=
  Finset.mem_Icc.mp (Finset.mem_filter.mp h).1

private theorem shiftedLCM_pos (n : ℕ) : 0 < shiftedLCM n := by
  unfold shiftedLCM
  apply Nat.pos_of_ne_zero
  refine Finset.lcm_ne_zero_iff.mpr ?_
  intro a ha
  exact Nat.ne_of_gt (show 0 < a from (entry_bounds ha).1)

private theorem shiftedLCM_zero : shiftedLCM 0 = 1 := by
  simp [shiftedLCM, shiftedEntries, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]

private theorem shiftedLCM_one : shiftedLCM 1 = 1 := by
  apply Nat.eq_one_of_dvd_one
  unfold shiftedLCM
  refine Finset.lcm_dvd ?_
  intro a ha
  obtain ⟨ha1,ha2⟩ := entry_bounds ha
  rw [show a = 1 by omega]
  exact one_dvd _

private theorem shiftedLCM_mono {n k : ℕ} (h : n ≤ k) :
    shiftedLCM n ≤ shiftedLCM k := by
  apply Nat.le_of_dvd (shiftedLCM_pos k)
  unfold shiftedLCM
  refine Finset.lcm_dvd ?_
  intro a ha
  have hak : a ∈ shiftedEntries k := by
    obtain ⟨hl,hu⟩ := entry_bounds ha
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans h⟩, (Finset.mem_filter.mp ha).2⟩
  exact Finset.dvd_lcm hak

theorem qNumerator_pos (n : ℕ) : 0 < qNumerator n :=
  Finset.prod_pos fun _ _ => shiftedLCM_pos _

theorem qDenominator_pos (n : ℕ) : 0 < qDenominator n :=
  pow_pos (qNumerator_pos _) _

theorem qEqual_iff_numerator (m : ℕ) :
    QEqual m ↔ qNumerator (2*m) = qNumerator (2*m+1) := by
  have h : qDenominator (2*m+1) = qDenominator (2*m) := by
    unfold qDenominator
    rw [show (2*m+1)/2 = (2*m)/2 by omega]
  unfold QEqual
  rw [h]
  exact ⟨fun he => mul_right_cancel₀ (qDenominator_pos _).ne' he,
    fun he => congrArg (fun x => x * qDenominator (2*m)) he⟩

private theorem numerator_extend {n k : ℕ} (h : n ≤ k) :
    qNumerator n = ∏ j ∈ Finset.Icc 1 k, shiftedLCM (n / j) := by
  unfold qNumerator
  refine Finset.prod_subset ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hl,hu.trans h⟩
  · intro j hj hnot
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hlt : n < j := lt_of_not_ge fun hle =>
      hnot (Finset.mem_Icc.mpr ⟨hj1,hle⟩)
    rw [Nat.div_eq_of_lt hlt, shiftedLCM_zero]

/-- Equality of products forces equality in every positive monotone factor. -/
private theorem numerator_factors {n k : ℕ} (h : n ≤ k)
    (he : qNumerator n = qNumerator k) {j : ℕ} (hj : j ∈ Finset.Icc 1 k) :
    shiftedLCM (n/j) = shiftedLCM (k/j) := by
  rw [numerator_extend h] at he
  unfold qNumerator at he
  have hle : ∀ i : ℕ, shiftedLCM (n/i) ≤ shiftedLCM (k/i) :=
    fun _ => shiftedLCM_mono (Nat.div_le_div_right h)
  by_contra hne
  let s := (Finset.Icc 1 k).erase j
  have hp : 0 < ∏ i ∈ s, shiftedLCM (n/i) :=
    Finset.prod_pos fun _ _ => shiftedLCM_pos _
  have hm : (∏ i ∈ s, shiftedLCM (n/i)) ≤ ∏ i ∈ s, shiftedLCM (k/i) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hle i)
  have hc := (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle j) hne) hp).trans_le
    (Nat.mul_le_mul_left _ hm)
  unfold s at hc
  rw [Finset.mul_prod_erase _ (fun i => shiftedLCM (n/i)) hj,
    Finset.mul_prod_erase _ (fun i => shiftedLCM (k/i)) hj] at hc
  exact hc.ne he

/-- For each d dividing 2m+1 the j=(2m+1)/d factor crosses d. -/
theorem shiftedLCM_stable_of_qEqual {m d : ℕ} (he : QEqual m)
    (hd : d ∣ 2*m+1) : shiftedLCM d = shiftedLCM (d-1) := by
  obtain ⟨j,hj⟩ := hd
  have hdj : j ∣ 2*m+1 := by rw [hj]; exact Nat.dvd_mul_left _ _
  have hj0 : 0 < j := Nat.pos_of_dvd_of_pos hdj (by omega)
  have hjle : j ≤ 2*m+1 := Nat.le_of_dvd (by omega) hdj
  have hnum := (qEqual_iff_numerator m).mp he
  have hf := numerator_factors (by omega) hnum (j := j) (Finset.mem_Icc.mpr ⟨hj0,hjle⟩)
  have ha : (2*m+1)/j = d := by rw [hj, Nat.mul_div_cancel _ hj0]
  have hb : (2*m)/j < d := (Nat.div_lt_iff_lt_mul hj0).mpr (by omega)
  rw [ha] at hf
  refine le_antisymm ?_ (shiftedLCM_mono (by omega))
  rw [← hf]
  exact shiftedLCM_mono (by omega)

private theorem prime_avoids_product {p : ℕ} (hp : p.Prime)
    (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ a ∈ s, ¬ p ∣ f a) :
    ¬ p ∣ ∏ a ∈ s, f a := by
  intro hd
  obtain ⟨a,ha,hd'⟩ := hp.prime.exists_mem_finset_dvd hd
  exact h a ha hd'

theorem twin_divisor_of_qEqual {m p : ℕ} (he : QEqual m)
    (hp : p.Prime) (hd : p ∣ 2*m+1) : TwinAt p := by
  refine ⟨hp,?_⟩
  by_contra hnot
  have hm : p ∈ shiftedEntries p :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,le_rfl⟩,Or.inr hnot⟩
  have hpd : p ∣ shiftedLCM p := Finset.dvd_lcm (f := id) hm
  rw [shiftedLCM_stable_of_qEqual he hd] at hpd
  have hfree : ∀ a ∈ shiftedEntries (p-1), ¬ p ∣ id a := by
    intro a ha hpa
    obtain ⟨hl,hu⟩ := entry_bounds ha
    have hle : p ≤ a := Nat.le_of_dvd hl hpa
    omega
  apply prime_avoids_product hp _ id hfree
  refine dvd_trans hpd ?_
  unfold shiftedLCM
  exact Finset.lcm_dvd fun _ ha => Finset.dvd_prod_of_mem id ha

/-- Strip at most one p from each integer below p². A single p times
the product of those stripped entries is a common multiple free of p². -/
theorem no_square_of_qEqual {m p : ℕ} (he : QEqual m)
    (hp : p.Prime) : ¬ p * p ∣ 2*m+1 := by
  intro hd
  have hp2 := hp.two_le
  have hsm : p < p*p := by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  have hnp : ¬ (p*p).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp (Nat.dvd_mul_right p p) with h1 | h2 <;> omega
  have hm : p*p ∈ shiftedEntries (p*p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,Or.inl hnp⟩
  have hpd : p*p ∣ shiftedLCM (p*p) := Finset.dvd_lcm (f := id) hm
  rw [shiftedLCM_stable_of_qEqual he hd] at hpd
  let f (a : ℕ) := if p ∣ a then a / p else a
  let s := shiftedEntries (p*p-1)
  have hfree : ∀ a ∈ s, ¬ p ∣ f a := by
    intro a ha
    obtain ⟨hl,hu⟩ := entry_bounds ha
    unfold f
    split_ifs with h
    · intro hd'
      have hbad : p*p ∣ a := by
        have hbad' := Nat.mul_dvd_mul_left p hd'
        rwa [Nat.mul_div_cancel' h] at hbad'
      have hle := Nat.le_of_dvd (show 0 < a by omega) hbad
      omega
    · exact h
  have hmult : shiftedLCM (p*p-1) ∣ p * (∏ a ∈ s, f a) := by
    unfold shiftedLCM
    refine Finset.lcm_dvd ?_
    intro a ha
    have hstep : a ∣ p * f a := by
      unfold f
      split_ifs with h
      · simpa only [Nat.mul_div_cancel' h] using (dvd_refl a)
      · exact Nat.dvd_mul_left _ _
    exact dvd_trans hstep (Nat.mul_dvd_mul_left p (Finset.dvd_prod_of_mem f ha))
  exact prime_avoids_product hp s f hfree
    (Nat.dvd_of_mul_dvd_mul_left hp.pos (dvd_trans hpd hmult))

private theorem factorial_bound {N n : ℕ} (hn : 0 < n)
    (hb : ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ N)
    (hs : ∀ p : ℕ, Nat.Prime p → ¬ p * p ∣ n) : n ∣ Nat.factorial N := by
  induction N generalizing n with
  | zero =>
    by_cases h : n = 1
    · rw [h]; exact one_dvd _
    · have hp := Nat.minFac_prime h
      have hl := hb _ hp (Nat.minFac_dvd n)
      exact False.elim ((not_lt_of_ge hl) hp.pos)
  | succ N ih =>
    rw [Nat.factorial_succ]
    by_cases h : Nat.Prime (N+1) ∧ (N+1) ∣ n
    · obtain ⟨hp, m, rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
      have hmn : m ∣ (N+1) * m := Nat.dvd_mul_left _ _
      have hb' : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≤ N := by
        intro p hpp hd
        have hl := hb p hpp (dvd_trans hd hmn)
        have hne : p ≠ N+1 := by
          intro he
          subst p
          exact hs (N+1) hp (Nat.mul_dvd_mul_left _ hd)
        omega
      have hs' : ∀ p : ℕ, Nat.Prime p → ¬ p * p ∣ m := by
        intro p hpp hd
        exact hs p hpp (dvd_trans hd hmn)
      exact Nat.mul_dvd_mul_left _ (ih hm hb' hs')
    · have hb' : ∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ N := by
        intro p hp hd
        have hl := hb p hp hd
        have hne : p ≠ N+1 := by
          intro he
          subst p
          exact h ⟨hp,hd⟩
        omega
      exact dvd_trans (ih hn hb' hs) (Nat.dvd_mul_left _ _)

/-- Even when 2m+1 is composite the equality yields a large twin divisor. -/
theorem twin_above_of_qEqual {m N : ℕ} (he : QEqual m)
    (hN : Nat.factorial N < 2*m+1) : ∃ p : ℕ, N < p ∧ p ∣ 2*m+1 ∧ TwinAt p := by
  by_contra h
  have hb : ∀ p : ℕ, p.Prime → p ∣ 2*m+1 → p ≤ N := by
    intro p hp hd
    exact le_of_not_gt fun hlt => h ⟨p,hlt,hd,twin_divisor_of_qEqual he hp hd⟩
  have hd := factorial_bound (by omega) hb (fun _ hp => no_square_of_qEqual he hp)
  exact hN.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) hd)

theorem tpc_of_cofinalQ (h : CofinalQEquality) : AttackOnTPC.TwinPrimeConjecture := by
  intro N
  obtain ⟨m,hm,he⟩ := h (Nat.factorial N)
  obtain ⟨p,hp,_,ht⟩ := twin_above_of_qEqual (N := N) he (by omega)
  exact ⟨p,hp.le,ht⟩

private theorem shiftedLCM_twin {n : ℕ} (ht : TwinAt (n+1)) :
    shiftedLCM n = shiftedLCM (n+1) := by
  have h : shiftedEntries n = shiftedEntries (n+1) := by
    ext a
    simp only [shiftedEntries, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hl,hu⟩,ha⟩
      exact ⟨⟨hl,by omega⟩,ha⟩
    · rintro ⟨⟨hl,hu⟩,ha⟩
      have hne : a ≠ n+1 := by
        intro he
        subst a
        exact ha.elim (fun h => h ht.1) (fun h => h ht.2)
      exact ⟨⟨hl,by omega⟩,ha⟩
  unfold shiftedLCM
  rw [h]

/-- At a prime index, only the first and last floors can change. -/
theorem qEqual_of_twin {m : ℕ} (ht : TwinAt (2*m+1)) : QEqual m := by
  apply (qEqual_iff_numerator m).mpr
  rw [numerator_extend (Nat.le_succ (2*m))]
  unfold qNumerator
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hj0 : 0 < j := (Finset.mem_Icc.mp hj).1
  by_cases h : (2*m)/j = (2*m+1)/j
  · rw [h]
  have hlt : (2*m)/j < (2*m+1)/j :=
    lt_of_le_of_ne (Nat.div_le_div_right (by omega)) h
  have hl := (Nat.div_lt_iff_lt_mul hj0).mp hlt
  have hu := Nat.div_mul_le_self (2*m+1) j
  have hd : j ∣ 2*m+1 := by
    have he : 2*m+1 = (2*m+1)/j * j := by omega
    rw [he]
    exact Nat.dvd_mul_left _ _
  rcases (Nat.dvd_prime ht.1).mp hd with hj1 | hjp
  · rw [hj1, Nat.div_one, Nat.div_one]
    exact shiftedLCM_twin ht
  · rw [hjp, Nat.div_eq_of_lt (by omega : 2*m < 2*m+1),
      Nat.div_self (by omega : 0 < 2*m+1), shiftedLCM_zero, shiftedLCM_one]

theorem cofinalQ_of_tpc (h : AttackOnTPC.TwinPrimeConjecture) : CofinalQEquality := by
  intro M
  obtain ⟨p,hp,ht⟩ := h (2*M+3)
  obtain ⟨m,hm⟩ := ht.1.odd_of_ne_two (by omega)
  exact ⟨m,by omega,qEqual_of_twin (by rw [show 2*m+1 = p by omega]; exact ht)⟩

theorem tpc_iff_cofinalQ : AttackOnTPC.TwinPrimeConjecture ↔ CofinalQEquality :=
  ⟨cofinalQ_of_tpc,tpc_of_cofinalQ⟩

end AttackOnTPC.RHTPC
