import CubicPrimeWitnesses.Spine.Roots

/-!
For each prime, separate the indices by their residue in the prime field.
In each nonempty fiber take out one term with maximal valuation. The prime
parts of the other terms divide the distances to this representative.
-/

set_option autoImplicit false

namespace CubicPrimeWitnesses

open Finset

theorem blockLcm_ne_zero (N : ℕ) : blockLcm N ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro n _
  unfold F
  omega

theorem blockProduct_ne_zero (N : ℕ) : blockProduct N ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro n _
  unfold F
  omega

theorem block_dvd_lcm {n N : ℕ} (hn : n ∈ Icc 1 N) : F n ∣ blockLcm N :=
  Finset.dvd_lcm hn

namespace Factorial

private theorem f_ne (n : ℕ) : F n ≠ 0 := by unfold F; omega

private def cofactor (a b : ℕ) : ℕ :=
  108 * (a^5 + a^4*b + a^3*b^2 + a^2*b^3 + a*b^4 + b^5)

private theorem diff (a b : ℕ) (h : b ≤ a) :
    F a = F b + (a - b) * cofactor a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  unfold F cofactor
  ring

private theorem gap_dvd {p a b k : ℕ} (hp : p.Prime) (hab : b ≤ a)
    (hc : (a : ZMod p) = (b : ZMod p)) (hb : p ∣ F b)
    (ha' : p^k ∣ F a) (hb' : p^k ∣ F b) : p^k ∣ a - b := by
  letI : Fact p.Prime := ⟨hp⟩
  have he : (1 : ZMod p) + 108*(b : ZMod p)^6 = 0 := by
    simpa [F] using (ZMod.natCast_eq_zero_iff (F b) p).mpr hb
  have hunit : ¬ p ∣ cofactor a b := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff (cofactor a b) p).mpr hd
    unfold cofactor at hz
    push_cast at hz
    rw [hc] at hz
    have hs : (6 : ZMod p) = 0 := by
      linear_combination 6 * he - (b : ZMod p) * hz
    have bad : (1 : ZMod p) = 0 := by
      linear_combination he - 18*(b : ZMod p)^6 * hs
    exact one_ne_zero bad
  have hu : Nat.Coprime (p^k) (cofactor a b) :=
    (hp.coprime_pow_of_not_dvd hunit).symm
  apply hu.dvd_of_dvd_mul_right
  rw [diff a b hab] at ha'
  exact (Nat.dvd_add_iff_right hb').mpr ha'

private theorem prod_interval (k : ℕ) :
    (∏ i ∈ Icc 1 k, i) = Nat.factorial k := by
  rw [Nat.factorial_eq_prod_range_add_one]
  refine Finset.prod_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_Icc.mp hi
    apply Finset.mem_range.mpr
    omega
  · intro i hi j hj hij
    have h1 := Finset.mem_Icc.mp hi
    have h2 := Finset.mem_Icc.mp hj
    omega
  · intro i hi
    have := Finset.mem_range.mp hi
    exact ⟨i+1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    have := Finset.mem_Icc.mp hi
    omega

private theorem val_fact (p k : ℕ) :
    (∑ i ∈ Icc 1 k, i.factorization p) = (Nat.factorial k).factorization p := by
  have h : ∀ i ∈ Icc 1 k, i ≠ (0 : ℕ) := by
    intro i hi
    exact Nat.ne_of_gt (Finset.mem_Icc.mp hi).1
  have e := Nat.factorization_prod_apply (p := p) (S := Icc 1 k)
    (g := fun n => n) h
  rw [prod_interval] at e
  exact e.symm

private theorem sum_bound {p k : ℕ} (hp : p.Prime) (s : Finset ℕ) (d : ℕ → ℕ)
    (hs : ∀ n ∈ s, d n ∈ Icc 1 k) (hinj : Set.InjOn d (↑s : Set ℕ))
    (hd : ∀ n ∈ s, p ^ ((F n).factorization p) ∣ d n) :
    (∑ n ∈ s, (F n).factorization p) ≤ (Nat.factorial k).factorization p := by
  have hsub : s.image d ⊆ Icc 1 k := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    exact hs n hn
  calc
    _ ≤ ∑ n ∈ s, (d n).factorization p := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hpos : 0 < d n := (Finset.mem_Icc.mp (hs n hn)).1
      exact (hp.pow_dvd_iff_le_factorization hpos.ne').mp (hd n hn)
    _ = ∑ i ∈ s.image d, i.factorization p := (Finset.sum_image (f := fun i : ℕ => i.factorization p) hinj).symm
    _ ≤ ∑ i ∈ Icc 1 k, i.factorization p := Finset.sum_le_sum_of_subset hsub
    _ = _ := val_fact p k


private theorem val_mul (p : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

private theorem class_bound {p N : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ∈ Icc 1 N) (hd : ∀ n ∈ s, p ∣ F n)
    (hc : ∀ n ∈ s, ∀ m ∈ s, (n : ZMod p) = (m : ZMod p)) :
    (∑ n ∈ s, (F n).factorization p) ≤
      (Nat.factorial (N-1) * blockLcm N).factorization p := by
  by_cases hne : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun n => (F n).factorization p) hne
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp (hs m hm)
    have hself (n : ℕ) : p ^ ((F n).factorization p) ∣ F n :=
      (hp.pow_dvd_iff_le_factorization (f_ne n)).mpr le_rfl
    have htop (n : ℕ) (hn : n ∈ s) : p ^ ((F n).factorization p) ∣ F m :=
      (hp.pow_dvd_iff_le_factorization (f_ne m)).mpr (hmax n hn)
    let L := (s.erase m).filter (fun n => n < m)
    let R := (s.erase m).filter (fun n => ¬ n < m)
    have left (n : ℕ) (hn : n ∈ L) : n ∈ s ∧ 1 ≤ n ∧ n < m := by
      obtain ⟨h, e⟩ := Finset.mem_filter.mp hn
      have h' := Finset.mem_of_mem_erase h
      exact ⟨h', (Finset.mem_Icc.mp (hs n h')).1, e⟩
    have right (n : ℕ) (hn : n ∈ R) : n ∈ s ∧ m < n ∧ n ≤ N := by
      obtain ⟨h, e⟩ := Finset.mem_filter.mp hn
      obtain ⟨hne', h'⟩ := Finset.mem_erase.mp h
      exact ⟨h', by omega, (Finset.mem_Icc.mp (hs n h')).2⟩
    have hl : (∑ n ∈ L, (F n).factorization p) ≤ (Nat.factorial (m-1)).factorization p := by
      refine sum_bound hp L (fun n => m - n) ?_ ?_ ?_
      · intro n hn
        obtain ⟨_, h1, h2⟩ := left n hn
        exact Finset.mem_Icc.mpr (by omega)
      · intro a ha b hb he
        have h1 := (left a ha).2.2
        have h2 := (left b hb).2.2
        change m - a = m - b at he
        omega
      · intro n hn
        obtain ⟨h, _, hlt⟩ := left n hn
        exact gap_dvd hp hlt.le (hc m hm n h) (hd n h) (htop n h) (hself n)
    have hr : (∑ n ∈ R, (F n).factorization p) ≤ (Nat.factorial (N-m)).factorization p := by
      refine sum_bound hp R (fun n => n - m) ?_ ?_ ?_
      · intro n hn
        obtain ⟨_, h1, h2⟩ := right n hn
        exact Finset.mem_Icc.mpr (by omega)
      · intro a ha b hb he
        have h1 := (right a ha).2.1
        have h2 := (right b hb).2.1
        change a - m = b - m at he
        omega
      · intro n hn
        obtain ⟨h, hlt, _⟩ := right n hn
        exact gap_dvd hp hlt.le (hc n h m hm) (hd m hm) (hself n) (htop n h)
    have hf : Nat.factorial (m-1) * Nat.factorial (N-m) ∣ Nat.factorial (N-1) := by
      have cut : m-1 + (N-m) = N-1 := by omega
      simpa only [cut] using Nat.factorial_mul_factorial_dvd_factorial_add (m-1) (N-m)
    have hv := (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)).mpr hf p
    rw [val_mul p (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hv
    have hm' := (Nat.factorization_le_iff_dvd (f_ne m) (blockLcm_ne_zero N)).mpr
      (block_dvd_lcm (hs m hm)) p
    rw [val_mul p (Nat.factorial_ne_zero _) (blockLcm_ne_zero N),
      ← Finset.sum_erase_add _ _ hm]
    refine Nat.add_le_add ?_ hm'
    rw [← Finset.sum_filter_add_sum_filter_not (s.erase m) (fun n => n < m)]
    exact (Nat.add_le_add hl hr).trans hv
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Nat.zero_le _


open Polynomial in
private theorem valuation_bound (N p : ℕ) (hp : p.Prime) :
    (blockProduct N).factorization p ≤
      ((Nat.factorial (N-1) * blockLcm N)^6).factorization p := by
  letI : Fact p.Prime := ⟨hp⟩
  classical
  let P : Polynomial (ZMod p) := 1 + C 108 * X^6
  have hp0 : P ≠ 0 := by
    intro he
    have hz := congrArg (fun q : Polynomial (ZMod p) => q.eval 0) he
    simpa [P] using hz
  have hdeg : P.natDegree ≤ 6 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_C_mul_X_pow_le (108 : ZMod p) 6
  let t := P.roots.toFinset
  have ht : t.card ≤ 6 := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' P).trans hdeg)
  let s := (Icc 1 N).filter (fun n => p ∣ F n)
  let r : ℕ → ZMod p := fun n => n
  let v : ℕ → ℕ := fun n => (F n).factorization p
  let c := (Nat.factorial (N-1) * blockLcm N).factorization p
  have hmap : ∀ n ∈ s, r n ∈ t := by
    intro n hn
    have hd := (Finset.mem_filter.mp hn).2
    have hz := (ZMod.natCast_eq_zero_iff (F n) p).mpr hd
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp0).mpr
    change P.eval (r n) = 0
    simpa [P, r, F] using hz
  have hfiber (x : ZMod p) : (∑ n ∈ s with r n = x, v n) ≤ c := by
    apply class_bound hp
    · intro n hn
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    · intro n hn
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    · intro n hn m hm
      exact (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm).2.symm
  calc
    (blockProduct N).factorization p = ∑ n ∈ Icc 1 N, v n :=
      Nat.factorization_prod_apply (S := Icc 1 N) (g := F) (fun n _ => f_ne n)
    _ = ∑ n ∈ s, v n := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn hns
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun hd => hns (Finset.mem_filter.mpr ⟨hn, hd⟩))
    _ = ∑ x ∈ t, ∑ n ∈ s with r n = x, v n :=
      (Finset.sum_fiberwise_of_maps_to hmap v).symm
    _ ≤ ∑ _x ∈ t, c := Finset.sum_le_sum (fun x _ => hfiber x)
    _ = t.card * c := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ 6 * c := Nat.mul_le_mul_right c ht
    _ = _ := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul]

theorem divides (N : ℕ) :
    blockProduct N ∣ (Nat.factorial (N-1) * blockLcm N)^6 := by
  have hpos := mul_ne_zero (Nat.factorial_ne_zero (N-1)) (blockLcm_ne_zero N)
  exact (Nat.factorization_prime_le_iff_dvd (blockProduct_ne_zero N)
    (pow_ne_zero 6 hpos)).mp (valuation_bound N)

private theorem lower (N : ℕ) :
    108^N * (Nat.factorial N)^6 ≤ blockProduct N := by
  have hcard : (Icc 1 N).card = N := by simp [Nat.card_Icc]
  calc
    108^N * (Nat.factorial N)^6 = ∏ n ∈ Icc 1 N, 108 * n^6 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_pow, prod_interval]
    _ ≤ blockProduct N := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro n _
      unfold F
      omega

theorem growth (N : ℕ) (hN : 1 ≤ N) : 108^N * N^6 ≤ (blockLcm N)^6 := by
  have hfac : Nat.factorial N = N * Nat.factorial (N-1) := by
    cases N with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  have hf := Nat.factorial_pos (N-1)
  have hl := Nat.pos_of_ne_zero (blockLcm_ne_zero N)
  have h := (lower N).trans (Nat.le_of_dvd (pow_pos (Nat.mul_pos hf hl) 6) (divides N))
  rw [hfac, mul_pow, mul_pow, ← mul_assoc, mul_comm ((Nat.factorial (N-1))^6)] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos hf 6)

end Factorial

theorem e02 : E02 := by
  intro N hN
  exact ⟨Factorial.divides N, Factorial.growth N hN⟩

end CubicPrimeWitnesses

