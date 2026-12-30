import CollatzDeltaOne.PrimeTransfer.Agreement.BasinColumns

/-! A density-one test with arbitrary, column-specific meeting points. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Agreement
open Finset Filter Topology CollatzAP
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Rich (R : ℕ → Prop) : Prop :=
  ∀ B : ℝ, ∃ Q : Finset ℕ, B < mass Q ∧ ∀ q ∈ Q, Nat.Prime q ∧ R q

def Test (R : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∀ N : ℕ,
    ∃ X ≥ N, 0 < X ∧ ∃ Q : Finset ℕ, B < mass Q ∧ grid X Q ∧
      ∀ q ∈ Q, Nat.Prime q ∧ R q ∧ Cluster X q ε

lemma cluster_from_hits {X q : ℕ} {ε : ℝ} (hd : q ∣ X)
    (h : (q:ℝ) * (1-share X) ≤ ε) : Cluster X q ε := by
  let S := (Icc 1 X).filter (fun n => q ∣ n ∧ hit n)
  refine ⟨1, S, filter_subset _ _, ?_, ?_⟩
  · intro n hn
    obtain ⟨_,hdn,hn'⟩ := mem_filter.mp hn
    exact ⟨hdn, (terminates_iff_meets_one _).mp
      ((CollatzDensity.terminates_iff_ordinary n).mpr hn'.2)⟩
  · have hq : 0 < q ∨ X = 0 := by
      by_cases hh : q = 0
      · right; simpa [hh] using hd
      · exact Or.inl (Nat.pos_of_ne_zero hh)
    rcases hq with hq|hx
    · have hmiss (n : ℕ) :
          col q n - (if q ∣ n ∧ hit n then (q:ℝ) else 0) ≤ q * (1 - bit n) := by
        by_cases hd' : q ∣ n <;> by_cases hh : hit n <;> simp [col,bit,hd',hh]
      have hsum := sum_le_sum (s := Icc 1 X) (fun n _ => hmiss n)
      rw [sum_sub_distrib, col_sum hq hd, ← sum_filter, ← mul_sum,
        sum_sub_distrib, bit_sum, sum_const, sum_const] at hsum
      simp only [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one] at hsum
      unfold S
      nlinarith only [hsum, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
    · rw [hx, Nat.cast_zero, mul_zero]; positivity

theorem test_of_one {R : ℕ → Prop} (hr : Rich R)
    (ho : Tendsto share atTop (𝓝 1)) : Test R := by
  intro ε he B N
  obtain ⟨Q,hB,hQ⟩ := hr B
  let P := ∏ q ∈ Q, q
  have hp : 0 < P := prod_pos fun q hq => (hQ q hq).1.pos
  have hp' : (0:ℝ) < P := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((tendsto_order.mp ho).1 (1 - ε/P) (sub_lt_self _ (div_pos he hp')))
  let X := P * (M+N+1)
  have hl : M+N+1 ≤ X := Nat.le_mul_of_pos_left _ hp
  have dv (q : ℕ) (hq : q ∈ Q) : q ∣ P := dvd_prod_of_mem _ hq
  have ds (q : ℕ) (hq : q ∈ Q) : q ∣ X := dvd_mul_of_dvd_left (dv q hq) _
  refine ⟨X, by omega, by omega, Q,hB, ⟨?_,?_⟩, ?_⟩
  · exact fun q hq => ⟨(hQ q hq).1.one_lt, ds q hq⟩
  · exact fun p h q k => (Nat.coprime_primes (hQ p h).1 (hQ q k).1).mpr
  · intro q hq
    refine ⟨(hQ q hq).1,(hQ q hq).2, cluster_from_hits (ds q hq) ?_⟩
    have hh := hM X (by omega)
    have ha : 1 - share X ≤ ε/P := by linarith
    have hle : (q:ℝ) ≤ P := by exact_mod_cast Nat.le_of_dvd hp (dv q hq)
    calc
      _ ≤ (P : ℝ) * (ε/P) := mul_le_mul hle ha (by
          rw [share, ← hits_count]
          apply sub_nonneg.mpr
          exact (div_le_one (by exact_mod_cast (show 0 < X by omega) : (0:ℝ)<X)).mpr
            (by exact_mod_cast hits_bound X)) hp'.le
      _ = ε := by field_simp

theorem one_of_test {R : ℕ → Prop} (ht : Test R) : Tendsto share atTop (𝓝 1) := by
  obtain ⟨hp,δ,hl,hu,hd⟩ := Improved.density
  have hdpos : 0 < δ := hp.trans_le hl
  suffices δ = 1 by rwa [← this]
  by_contra hn
  have hlt : δ < 1 := lt_of_le_of_ne hu hn
  let a := min δ (1-δ) / 4
  have ha : 0 < a := by unfold a; exact div_pos (lt_min hdpos (by linarith)) (by norm_num)
  have hl' : a+a < δ := by unfold a; linarith [min_le_left δ (1-δ)]
  have hu' : δ < 1-a-a := by unfold a; linarith [min_le_right δ (1-δ)]
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((tendsto_order.mp hd).1 _ hl').and ((tendsto_order.mp hd).2 _ hu'))
  obtain ⟨X,hx,hX,Q,hq,hg,hc⟩ := ht a ha (1/(4*a^2)) N
  obtain ⟨hs,ht'⟩ := hN X hx
  have he := obstruction hX hg (fun q h => (hc q h).2.2) ha.le hs.le ht'.le
  have hb := (div_lt_iff₀ (by positivity : 0 < 4*a^2)).mp hq
  nlinarith only [he,hb,sq_nonneg (2*share X-1)]

theorem density_one_iff {R : ℕ → Prop} (hr : Rich R) :
    Tendsto share atTop (𝓝 1) ↔ Test R := ⟨test_of_one hr, one_of_test⟩

#print axioms density_one_iff
#print axioms one_of_test
end CollatzDeltaOne.PrimeTransfer.Agreement
end
