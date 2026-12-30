import CollatzDeltaOne.PrimeTransfer.Agreement.RootMass

/-! A diagonal certificate using rational weights, integer counts and
finite orbit tables. The anchor need not terminate. -/
namespace CollatzDeltaOne.PrimeTransfer.Agreement
open CollatzAP Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

def rootCheck (q : ℕ) : Bool := decide (Nat.Prime q ∧ 3 ≤ q ∧
  ∀ p ∈ range q, Nat.Prime p → 3 ≤ p → step p ≠ q)

lemma rootCheck_iff (q : ℕ) : rootCheck q = true ↔ Root q := by
  rw [rootCheck, decide_eq_true_eq]
  constructor
  · rintro ⟨hp,h3,hx⟩
    refine ⟨hp,h3,?_⟩
    rintro ⟨p,h,hp3,rfl⟩
    have := step_large h hp3
    exact hx p (mem_range.mpr (by omega)) h hp3 rfl
  · rintro ⟨hp,h3,hx⟩
    exact ⟨hp,h3,fun p _ h k he => hx ⟨p,h,k,he⟩⟩

def joined (X q y T : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => q ∣ n ∧
    0 < ((range (T+1)).filter fun i =>
      0 < ((range (T+1)).filter fun j => orbit i n = orbit j y).card).card

lemma joined_iff (X q y T n : ℕ) :
    n ∈ joined X q y T ↔ n ∈ Icc 1 X ∧ q ∣ n ∧
      ∃ i ∈ range (T+1), ∃ j ∈ range (T+1), orbit i n = orbit j y := by
  simp only [joined, mem_filter, card_pos, Finset.Nonempty, and_assoc]

def heavy (Q : Finset ℕ) (k : ℕ) : Bool :=
  decide ((k:ℚ) < ∑ q ∈ Q, ((q:ℚ) - 1)⁻¹)

lemma heavy_iff (Q : Finset ℕ) (k : ℕ) : heavy Q k = true ↔ (k:ℝ) < mass Q := by
  rw [heavy, decide_eq_true_eq, mass]
  have h : ((∑ q ∈ Q, ((q:ℚ)-1)⁻¹ : ℚ) : ℝ) = ∑ q ∈ Q, weight q := by
    unfold weight
    push_cast
    rfl
  rw [← h]
  norm_cast

def certify (k X : ℕ) (Q : Finset ℕ) (y T : ℕ → ℕ) : Bool :=
  decide (k ≤ X ∧ heavy Q k = true ∧ ∀ q ∈ Q, rootCheck q = true ∧ q ∣ X ∧
    (k-1)*X ≤ k*q*(joined X q (y q) (T q)).card)

lemma scaled {k : ℕ} (hk : 1 ≤ k) (X q r : ℕ) :
    (k-1)*X ≤ k*q*r ↔ (1 - 1/(k:ℝ)) * X ≤ (q:ℝ) * r := by
  have ha : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [← mul_le_mul_iff_right₀ ha, ← mul_assoc, ← mul_assoc,
    mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']
  rw [← Nat.cast_le (α := ℝ)]
  push_cast [hk]
  rfl

lemma bounded_join {X q k : ℕ} (hk : 1 ≤ k) (hc : Cluster X q (1/k)) :
    ∃ y T, (k-1)*X ≤ k*q*(joined X q y T).card := by
  obtain ⟨y,S,hs,hh,hc⟩ := hc
  have plan : ∀ n : ℕ, ∃ i j : ℕ, n ∈ S → orbit i n = orbit j y := by
    intro n
    by_cases h : n ∈ S
    · obtain ⟨i,j,e⟩ := (hh n h).2
      exact ⟨i,j,fun _ => e⟩
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose i j hplan using plan
  let T := S.sup (fun n => max (i n) (j n))
  have sub : S ⊆ joined X q y T := by
    intro n hn
    have ht : max (i n) (j n) ≤ T := le_sup (f := fun m => max (i m) (j m)) hn
    exact (joined_iff X q y T n).mpr ⟨hs hn, (hh n hn).1, i n, mem_range.mpr (by omega),
      j n, mem_range.mpr (by omega), hplan n hn⟩
  exact ⟨y,T,(scaled hk X q S.card).mpr hc |>.trans
    (Nat.mul_le_mul_left _ (card_le_card sub))⟩

lemma read_certificate {k X : ℕ} (hk : 1 ≤ k) {Q : Finset ℕ} {y T : ℕ → ℕ}
    (hc : certify k X Q y T = true) :
    k ≤ X ∧ (k:ℝ) < mass Q ∧ grid X Q ∧
    ∀ q ∈ Q, Root q ∧ Cluster X q (1/k) := by
  rw [certify, decide_eq_true_eq] at hc
  obtain ⟨hx,hb,hc⟩ := hc
  have root (q : ℕ) (h : q ∈ Q) := (rootCheck_iff q).mp (hc q h).1
  refine ⟨hx,(heavy_iff Q k).mp hb,⟨?_,?_⟩,?_⟩
  · exact fun q h => ⟨(root q h).1.one_lt,(hc q h).2.1⟩
  · exact fun p h q h' => (Nat.coprime_primes (root p h).1 (root q h').1).mpr
  · intro q h
    refine ⟨root q h, y q, joined X q (y q) (T q), filter_subset _ _, ?_,
      (scaled hk _ _ _).mp (hc q h).2.2⟩
    intro n hn
    obtain ⟨_,hd,i,_,j,_,he⟩ := (joined_iff _ _ _ _ _).mp hn
    exact ⟨hd,i,j,he⟩

/-- Each k needs only one successful certificate. -/
theorem finite_criterion :
    Tendsto share atTop (𝓝 1) ↔
      ∀ k : ℕ, 1 ≤ k → ∃ X Q y T, certify k X Q y T = true := by
  rw [root_criterion]
  constructor
  · intro ht k hk
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    obtain ⟨X,hx,_,Q,hb,hg,hc⟩ := ht (1/k) (by positivity) k k
    have plan (q : ℕ) : ∃ y T, q ∈ Q →
        (k-1)*X ≤ k*q*(joined X q y T).card := by
      by_cases h : q ∈ Q
      · obtain ⟨y,T,he⟩ := bounded_join hk (hc q h).2.2
        exact ⟨y,T,fun _ => he⟩
      · exact ⟨0,0,fun h' => (h h').elim⟩
    choose y T ht using plan
    refine ⟨X,Q,y,T,?_⟩
    rw [certify, decide_eq_true_eq]
    exact ⟨hx,(heavy_iff Q k).mpr hb,fun q h =>
      ⟨(rootCheck_iff q).mpr (hc q h).2.1,(hg.1 q h).2,ht q h⟩⟩
  · intro all ε he B N
    obtain ⟨k,hk⟩ := exists_nat_gt (max (max B (1/ε)) (N:ℝ))
    obtain ⟨⟨hb,ha⟩,hn⟩ := (show (B < (k:ℝ) ∧ 1/ε < (k:ℝ)) ∧ (N:ℝ) < k by
      simpa only [max_lt_iff] using hk)
    have hnk : N < k := by exact_mod_cast hn
    have hk' : 1 ≤ k := by omega
    obtain ⟨X,Q,y,T,hc⟩ := all k hk'
    obtain ⟨hx,hw,hg,hh⟩ := read_certificate hk' hc
    have hε : 1 / (k:ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity : 0 < (k:ℝ)), mul_comm]
      exact (div_lt_iff₀ he).mp ha
    refine ⟨X, by omega, by omega, Q,hb.trans hw,hg,?_⟩
    intro q h
    obtain ⟨hr,y',S,hs,hm,hl⟩ := hh q h
    exact ⟨hr.1,hr,y',S,hs,hm,le_trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hε.le 1) (Nat.cast_nonneg X)) hl⟩

#print axioms finite_criterion
end CollatzDeltaOne.PrimeTransfer.Agreement
