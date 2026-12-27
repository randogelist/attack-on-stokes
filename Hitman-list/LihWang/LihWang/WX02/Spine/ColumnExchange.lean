import LihWang.WX02.Spine.Exchange

/-!
§42.3, the column reductions for the two sampling rules. The tail of a
word may repeat labels. The hypotheses only concern its decoded columns,
so no auxiliary restriction on its rows is required.
-/

noncomputable section
namespace LihWang.WX02.SixReplay
open Finset

variable {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
  {e : List ℕ} {I : Finset (Fin 6)} {c : Fin 6}

private theorem col_head (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (s : Labels n) (r i : Fin 6) (e : List ℕ) :
    monomial ((10 * r.val + i.val) :: e) (entries A R s) =
      X A (R (s.1 r)) (s.2 i) * monomial e (entries A R s) := by
  simp only [monomial, List.map_cons, List.prod_cons, entries_pair]

private theorem col_tail_congr (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (σ : Equiv.Perm (Fin 6)) (u w : Fin 6 → Fin n)
    (h : ∀ t ∈ e, u (idx (t % 10)) = w (idx (t % 10))) :
    monomial e (entries A R (σ, u)) = monomial e (entries A R (σ, w)) := by
  unfold monomial
  apply congrArg List.prod
  apply List.map_congr_left
  intro t ht
  change X A (R (σ (idx (t / 10)))) (u (idx (t % 10))) =
    X A (R (σ (idx (t / 10)))) (w (idx (t % 10)))
  rw [h t ht]

/-! Finite sampling. A label j in the ambient set of n positions is
postcomposed by the same permutation as the tail. -/

private def colOrbit (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (y : Fin 6 ↪ Fin n) (r : Fin 6) (e : List ℕ) (j : Fin n) : ℝ :=
  ∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin 6),
    X A (R (σ r)) (τ j) * monomial e (entries A R (σ, fun i => τ (y i)))

private theorem colOrbit_zero (hA : DS A) (R : Fin 6 → Fin n)
    (y : Fin 6 ↪ Fin n) (r : Fin 6) (e : List ℕ) :
    (∑ j, colOrbit A R y r e j) = 0 := by
  unfold colOrbit
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro τ _
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro σ _
  have hx : (∑ j, X A (R (σ r)) (τ j)) = ∑ j, X A (R (σ r)) j :=
    Fintype.sum_equiv τ _ _ (fun _ => rfl)
  rw [← Finset.sum_mul, hx, X_row_sum hA, zero_mul]

private theorem colOrbit_unused (A : Matrix (Fin n) (Fin n) ℝ) (R : Fin 6 → Fin n)
    (y : Fin 6 ↪ Fin n) (r : Fin 6) (hc : c ∉ I)
    (he : ∀ t ∈ e, idx (t % 10) ∈ I) (j : Fin n) (hj : j ∉ I.image y) :
    colOrbit A R y r e j = colOrbit A R y r e (y c) := by
  let π := Equiv.swap j (y c)
  have hc' : π (y c) = j := Equiv.swap_apply_right _ _
  have hfix (i : Fin 6) (hi : i ∈ I) : π (y i) = y i := by
    have h₁ : y i ≠ j := fun h => hj (Finset.mem_image.mpr ⟨i, hi, h⟩)
    have h₂ : y i ≠ y c := fun h => hc (y.injective h ▸ hi)
    exact Equiv.swap_apply_of_ne_of_ne h₁ h₂
  unfold colOrbit
  refine Fintype.sum_equiv (Equiv.equivCongr π.symm (Equiv.refl (Fin n))) _ _ ?_
  intro τ
  refine Finset.sum_congr rfl ?_
  intro σ _
  change X A (R (σ r)) (τ j) * monomial e (entries A R (σ, fun i => τ (y i))) =
    X A (R (σ r)) (τ (π (y c))) * monomial e (entries A R (σ, fun i => τ (π (y i))))
  rw [hc']
  apply congrArg (fun z : ℝ => X A (R (σ r)) (τ j) * z)
  exact col_tail_congr A R σ (fun i => τ (y i)) (fun i => τ (π (y i)))
    (fun t ht => congrArg τ (hfix _ (he t ht)).symm)

private theorem colOrbit_relation (hA : DS A) (R : Fin 6 → Fin n)
    (y : Fin 6 ↪ Fin n) (r : Fin 6) (hc : c ∉ I)
    (he : ∀ t ∈ e, idx (t % 10) ∈ I) :
    ((n : ℝ) - I.card) * colOrbit A R y r e (y c) +
      (∑ i ∈ I, colOrbit A R y r e (y i)) = 0 := by
  let f := colOrbit A R y r e
  have hz : (∑ j, f j) = 0 := colOrbit_zero hA R y r e
  have h : (∑ j, (f j - f (y c))) = ∑ i ∈ I, (f (y i) - f (y c)) := by
    calc
      _ = ∑ j ∈ I.image y, (f j - f (y c)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro j _ hj
        have hje : f j = f (y c) := colOrbit_unused A R y r hc he j hj
        rw [hje, sub_self]
      _ = _ := Finset.sum_image y.injective.injOn
  rw [Finset.sum_sub_distrib, hz, Finset.sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  change ((n : ℝ) - I.card) * f (y c) + (∑ i ∈ I, f (y i)) = 0
  rw [sub_mul]
  linarith only [h]

private theorem finite_col_transport (A : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin 6 → Fin n) (y : Fin 6 ↪ Fin n) (hq : q ≠ 3)
    (r i : Fin 6) (e : List ℕ) :
    (n.factorial : ℝ) * word A R q ((10 * r.val + i.val) :: e) =
      (d n * (n.descFactorial 6 : ℝ) / ((samples n q).card : ℝ)) *
        colOrbit A R y r e (y i) := by
  let F (u : Fin 6 ↪ Fin n) := ∑ σ : Equiv.Perm (Fin 6),
    X A (R (σ r)) (u i) * monomial e (entries A R (σ, u))
  have hp := Blocks.perm_average y F
  rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin] at hp
  change colOrbit A R y r e (y i) * (n.descFactorial 6 : ℝ) =
    (n.factorial : ℝ) * ∑ u, F u at hp
  have hw : word A R q ((10 * r.val + i.val) :: e) =
      d n * (∑ u, F u) / ((samples n q).card : ℝ) := by
    unfold word average
    rw [finite_sample_sum hq]
    simp only [col_head] <;> rfl
  rw [hw]
  calc
    _ = d n * ((n.factorial : ℝ) * ∑ u, F u) / ((samples n q).card : ℝ) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [← hp]
      simp only [div_eq_mul_inv]
      ring

/-- Finite column deletion. The other column labels can occupy any
subset I that excludes c. -/
theorem word_column_finite (hn : 6 ≤ n) (hA : DS A) (R : Fin 6 → Fin n)
    (hq : q ≠ 3) (I : Finset (Fin 6)) (r c : Fin 6) (e : List ℕ)
    (hc : c ∉ I) (he : ∀ t ∈ e, idx (t % 10) ∈ I) :
    ((n : ℝ) - I.card) * word A R q ((10 * r.val + c.val) :: e) +
      (∑ i ∈ I, word A R q ((10 * r.val + i.val) :: e)) = 0 := by
  let y : Fin 6 ↪ Fin n := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩,
    by
      intro i j h
      have hv := congrArg (fun z : Fin n => z.val) h
      exact Fin.ext hv⟩
  let D := d n * (n.descFactorial 6 : ℝ) / ((samples n q).card : ℝ)
  let f (i : Fin 6) := colOrbit A R y r e (y i)
  let v (i : Fin 6) := word A R q ((10 * r.val + i.val) :: e)
  have h (i : Fin 6) : (n.factorial : ℝ) * v i = D * f i :=
    finite_col_transport A R y hq r i e
  have hh : ((n : ℝ) - I.card) * f c + (∑ i ∈ I, f i) = 0 :=
    colOrbit_relation hA R y r hc he
  have hs : (n.factorial : ℝ) * (∑ i ∈ I, v i) = D * ∑ i ∈ I, f i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => h i)
  have hN : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
  change ((n : ℝ) - I.card) * v c + (∑ i ∈ I, v i) = 0
  refine mul_left_cancel₀ hN ?_
  rw [mul_zero, mul_add, mul_left_comm (n.factorial : ℝ), h c, hs,
    mul_left_comm ((n : ℝ) - I.card) D, ← mul_add, hh, mul_zero]

/-! Independent sampling. Exchange the column at c with a free
ambient index. The exchange fixes the entire tail and hence its weight. -/

private def resample (c : Fin 6) (p : Labels n × Fin n) : Labels n × Fin n :=
  ((p.1.1, fun i => if i = c then p.2 else p.1.2 i), p.1.2 c)

private theorem resample_twice (c : Fin 6) (p : Labels n × Fin n) :
    resample c (resample c p) = p := by
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext i
    by_cases h : i = c <;> simp [resample, h]
  · simp [resample]

private theorem col_independent_zero (hA : DS A) (R : Fin 6 → Fin n)
    (r c : Fin 6) (e : List ℕ) (he : ∀ t ∈ e, idx (t % 10) ≠ c) :
    (∑ s : Labels n, X A (R (s.1 r)) (s.2 c) * monomial e (entries A R s)) = 0 := by
  let v (s : Labels n) (j : Fin n) :=
    X A (R (s.1 r)) j * monomial e (entries A R s)
  let π : Equiv.Perm (Labels n × Fin n) :=
    ⟨resample c, resample c, resample_twice c, resample_twice c⟩
  have hi := (R 0).isLt
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < n by omega)).ne'
  change (∑ s : Labels n, v s (s.2 c)) = 0
  refine mul_left_cancel₀ hn ?_
  rw [mul_zero]
  calc
    _ = ∑ p : Labels n × Fin n, v p.1 (p.1.2 c) := by
      rw [Fintype.sum_prod_type (fun p : Labels n × Fin n => v p.1 (p.1.2 c))]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum]
    _ = ∑ p : Labels n × Fin n, v p.1 p.2 := by
      refine Fintype.sum_equiv π _ _ ?_
      rintro ⟨⟨σ,u⟩,j⟩
      change X A (R (σ r)) (u c) * monomial e (entries A R (σ,u)) =
        X A (R (σ r)) (u c) * monomial e
          (entries A R (σ, fun i => if i = c then j else u i))
      apply congrArg (fun z : ℝ => X A (R (σ r)) (u c) * z)
      refine col_tail_congr A R σ u (fun i => if i = c then j else u i) ?_
      intro t ht
      exact (if_neg (he t ht)).symm
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero ?_
      intro s _
      change (∑ j : Fin n, X A (R (s.1 r)) j * monomial e (entries A R s)) = 0
      rw [← Finset.sum_mul, X_row_sum hA, zero_mul]

/-- A column that appears once kills the whole moment. The existence
of R already guarantees n > 0. -/
theorem word_column_moment (hA : DS A) (R : Fin 6 → Fin n)
    (r c : Fin 6) (e : List ℕ) (he : ∀ t ∈ e, idx (t % 10) ≠ c) :
    word A R 3 ((10 * r.val + c.val) :: e) = 0 := by
  have hu : samples n 3 = univ := by
    classical
    simp [samples]
  unfold word average
  rw [hu]
  simp only [col_head]
  rw [col_independent_zero hA R r c e he, mul_zero, zero_div]

/-- The moment version using the same set of remaining labels as in
the finite rule. -/
theorem word_column_moment_of_mem (hA : DS A) (R : Fin 6 → Fin n)
    (I : Finset (Fin 6)) (r c : Fin 6) (e : List ℕ)
    (hc : c ∉ I) (he : ∀ t ∈ e, idx (t % 10) ∈ I) :
    word A R 3 ((10 * r.val + c.val) :: e) = 0 := by
  refine word_column_moment hA R r c e ?_
  intro t ht ht'
  exact hc (ht' ▸ he t ht)

/-- The two branches as one rewrite for a reduction of the edge list.
The finite denominator is positive because c is outside I. -/
theorem word_singleton_column (hn : 6 ≤ n) (hA : DS A) (R : Fin 6 → Fin n)
    (q : ℕ) (I : Finset (Fin 6)) (r c : Fin 6) (e : List ℕ)
    (hc : c ∉ I) (he : ∀ t ∈ e, idx (t % 10) ∈ I) :
    word A R q ((10 * r.val + c.val) :: e) =
      if q = 3 then 0 else
        -(∑ i ∈ I, word A R q ((10 * r.val + i.val) :: e)) / ((n : ℝ) - I.card) := by
  by_cases hq : q = 3
  · rw [if_pos hq, hq]
    exact word_column_moment_of_mem hA R I r c e hc he
  · have hsub : I ⊂ (univ : Finset (Fin 6)) :=
      ⟨Finset.subset_univ I, fun h => hc (h (mem_univ c))⟩
    have hlt : I.card < 6 := by simpa using Finset.card_lt_card hsub
    have hp : (I.card : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hlt hn)
    rw [if_neg hq, eq_div_iff (sub_pos.mpr hp).ne', mul_comm _ ((n : ℝ) - I.card)]
    exact eq_neg_of_add_eq_zero_left (word_column_finite hn hA R hq I r c e hc he)

end LihWang.WX02.SixReplay
end

