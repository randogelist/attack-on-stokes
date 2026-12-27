import OldroydBConcentration.Spine.Defs

/-!
The endpoint budget is retained during induction. This allows the same
estimate on a singleton, on a restriction of a global path, and on a path
with freshly initialized pivots.
-/

namespace OldroydBConcentration

open Finset

noncomputable section

/-- Local diagonal budgets on a path of m edges. A downward rounding of
the next pivot is permitted. The final pivot is never a denominator. -/
def PathCert (q : ℕ → ℝ) (α L : ℝ) (m : ℕ) : Prop :=
  ∃ b : ℕ → ℝ, b 0 ≤ L ∧ (∀ k < m, 0 < b k) ∧ 0 ≤ b m ∧
    (∀ k < m, (q k - α) ^ 2 ≤ b k * (L - b (k + 1)))

/-- The one-sided division recurrence implies the polynomial certificate. -/
theorem PathCert.of_recurrence {q b : ℕ → ℝ} {α L : ℝ} {m : ℕ}
    (hstart : b 0 ≤ L) (hp : ∀ k < m, 0 < b k) (hend : 0 ≤ b m)
    (hrec : ∀ k < m, b (k + 1) ≤ L - (q k - α) ^ 2 / b k) :
    PathCert q α L m := by
  refine ⟨b, hstart, hp, hend, ?_⟩
  intro k hk
  have hdiv : (q k - α) ^ 2 / b k ≤ L - b (k + 1) := by
    linarith only [hrec k hk]
  rw [mul_comm (b k)]
  exact (div_le_iff₀ (hp k hk)).mp hdiv

/-- A start-specific check through the largest admissible edge count
also covers every shorter run starting at the same vertex. -/
theorem PathCert.truncate {q : ℕ → ℝ} {α L : ℝ} {m M : ℕ}
    (hc : PathCert q α L M) (hm : m ≤ M) : PathCert q α L m := by
  obtain ⟨b, hb, hp, he, hw⟩ := hc
  refine ⟨b, hb, fun k hk => hp k (lt_of_lt_of_le hk hm), ?_,
    fun k hk => hw k (lt_of_lt_of_le hk hm)⟩
  rcases hm.eq_or_lt with h | h
  · exact h.symm ▸ he
  · exact (hp m h).le

/-- The two adjacent diagonal budgets dominate their edge by a square. -/
theorem pivot_young {b d w : ℝ} (hb : 0 < b) (hw : w ^ 2 ≤ b * d)
    (x y : ℝ) : 2 * w * x * y ≤ b * x ^ 2 + d * y ^ 2 := by
  apply (mul_le_mul_iff_right₀ hb).mp
  have h := mul_le_mul_of_nonneg_right hw (sq_nonneg y)
  linarith only [sq_nonneg (b * x - w * y), h]

/-- Every interior vertex receives a total budget equal to L. -/
theorem path_budget (v q b : ℕ → ℝ) (α L : ℝ) (m : ℕ)
    (hstart : b 0 ≤ L)
    (hp : ∀ k < m, 0 < b k)
    (hw : ∀ k < m, (q k - α) ^ 2 ≤ b k * (L - b (k + 1))) :
    2 * ((∑ k ∈ range m, q k * (v k * v (k + 1))) -
        α * ∑ k ∈ range m, v k * v (k + 1)) + b m * v m ^ 2 ≤
      L * ∑ k ∈ range (m + 1), v k ^ 2 := by
  induction m with
  | zero =>
    simpa using mul_le_mul_of_nonneg_right hstart (sq_nonneg (v 0))
  | succ m ih =>
    have hprev := ih (fun k hk => hp k (Nat.lt_succ_of_lt hk))
      (fun k hk => hw k (Nat.lt_succ_of_lt hk))
    have hed := pivot_young (hp m (Nat.lt_succ_self m))
      (hw m (Nat.lt_succ_self m)) (v m) (v (m + 1))
    simp only [Nat.succ_eq_add_one, sum_range_succ] at hprev ⊢
    linarith only [hprev, hed]

/-- Dropping the nonnegative last budget gives the weighted path estimate. -/
theorem path_bound (v q b : ℕ → ℝ) (α L : ℝ) (m : ℕ)
    (hstart : b 0 ≤ L)
    (hp : ∀ k < m, 0 < b k)
    (hend : 0 ≤ b m)
    (hw : ∀ k < m, (q k - α) ^ 2 ≤ b k * (L - b (k + 1))) :
    2 * ((∑ k ∈ range m, q k * (v k * v (k + 1))) -
        α * ∑ k ∈ range m, v k * v (k + 1)) ≤
      L * ∑ k ∈ range (m + 1), v k ^ 2 := by
  have h := path_budget v q b α L m hstart hp hw
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hend (sq_nonneg _))) h

/-- Sum over all vertices of the progression. The contribution leaving
its final vertex vanishes, so exactly m edges enter the estimate. -/
theorem progression_estimate (n a m : ℕ) (v q : ℕ → ℝ) {α L : ℝ}
    (hn : 0 < n) (hz : v (a + (m + 1) * n) = 0)
    (hc : PathCert (fun k => q (a + k * n)) α L m) :
    let J := (range (m + 1)).image (fun k => a + k * n)
    2 * ((∑ i ∈ J, q i * (v i * v (i + n))) - α * ∑ i ∈ J, v i * v (i + n)) ≤
      L * ∑ i ∈ J, v i ^ 2 := by
  obtain ⟨b, hb, hp, he, hw⟩ := hc
  have hstep (k : ℕ) : a + k * n + n = a + (k + 1) * n := by ring
  dsimp only
  rw [run_sum n a (m + 1) hn (fun i => q i * (v i * v (i + n))),
    run_sum n a (m + 1) hn (fun i => v i * v (i + n)),
    run_sum n a (m + 1) hn (fun i => v i ^ 2)]
  conv_lhs => simp only [hstep, sum_range_succ, hz, mul_zero, add_zero]
  exact path_bound (fun k => v (a + k * n)) (fun k => q (a + k * n))
    b α L m hb hp he hw

/-- Every finite segment of a positive residue class has a pivot sequence. -/
def FullCert (p : ℕ → ℕ → ℝ) (α ε : ℝ) : Prop :=
  ∀ n a m : ℕ, 0 < n → 0 < a →
    PathCert (fun k => p n (a + k * n)) α (2 * (1 - α + ε)) m

/-- Reinitialize the budgets for each short or low progression. -/
def ShortCert (p : ℕ → ℕ → ℝ) (D H : ℕ) (δ : ℝ) : Prop :=
  ∀ n a m : ℕ, 0 < n → 0 < a → (m + 1 < D ∨ a + m * n ≤ H * n) →
    PathCert (fun k => p n (a + k * n)) 0 (2 * (1 - δ)) m

/-- One pivot function on the positive indices suffices for every
restriction to a subpath. There is no need to restart it at each head. -/
theorem fullCert_of_global {p b : ℕ → ℕ → ℝ} {α ε : ℝ}
    (hb : ∀ n i, 0 < n → 0 < i → 0 < b n i ∧ b n i ≤ 2 * (1 - α + ε))
    (hw : ∀ n i, 0 < n → 0 < i →
      (p n i - α) ^ 2 ≤ b n i * (2 * (1 - α + ε) - b n (i + n))) :
    FullCert p α ε := by
  intro n a m hn ha
  have pos (k : ℕ) : 0 < a + k * n := by omega
  refine ⟨fun k => b n (a + k * n), ?_, fun k _ => (hb n _ hn (pos k)).1,
    (hb n _ hn (pos m)).1.le, ?_⟩
  · exact (hb n _ hn (pos 0)).2
  · intro k _
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hw n _ hn (pos k)

theorem full_of_cert {p : ℕ → ℕ → ℝ} {α ε : ℝ} (hc : FullCert p α ε) :
    FullBound p α ε := by
  intro N n x hn _ cut J hj
  obtain ⟨a, l, ha, hl, hJ, _, hz⟩ := run_spec N n x hn cut hj
  cases l with
  | zero => omega
  | succ m =>
    have hz' : x (a + (m + 1) * n) = 0 := hz
    have hv : u x (a + (m + 1) * n) = 0 := by
      unfold u
      rw [hz', mul_zero]
    have h : 2 * (weight p x n J - α * corr x n J) ≤
        2 * (1 - α + ε) * energy x J := by
      rw [hJ]
      exact progression_estimate n a m (u x) (p n) hn hv (hc n a m hn ha)
    linarith only [h]

theorem short_of_cert {p : ℕ → ℕ → ℝ} {D H : ℕ} {δ : ℝ} (hc : ShortCert p D H δ) :
    ShortBound p D H δ := by
  intro N n x hn _ cut J hj hshort
  obtain ⟨a, l, ha, hl, hJ, _, hz⟩ := run_spec N n x hn cut hj
  cases l with
  | zero => omega
  | succ m =>
    have hsmall : m + 1 < D ∨ a + m * n ≤ H * n := by
      rcases hshort with hcard | hall
      · left
        have hinj : Function.Injective (fun k : ℕ => a + k * n) := by
          intro i j he
          exact mul_right_cancel₀ hn.ne' (Nat.add_left_cancel he)
        rw [hJ, card_image_of_injective _ hinj, card_range] at hcard
        exact hcard
      · right
        apply hall
        rw [hJ]
        exact mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_succ_self m), rfl⟩
    have hz' : x (a + (m + 1) * n) = 0 := hz
    have hv : u x (a + (m + 1) * n) = 0 := by
      unfold u
      rw [hz', mul_zero]
    have h : 2 * (weight p x n J - 0 * corr x n J) ≤
        2 * (1 - δ) * energy x J := by
      rw [hJ]
      exact progression_estimate n a m (u x) (p n) hn hv (hc n a m hn ha hsmall)
    linarith only [h]

end

end OldroydBConcentration
