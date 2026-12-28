import RoyalCourtWOB.PrimeReal.Spine.Core

/-!
BX33. Enumerate the reserved filler weights in increasing order of their
indices. The estimate at stage n bounds the original target from above.
The algorithm subtracts the mass already committed before comparing.
-/
namespace RoyalCourtWOB.PrimeReal

open Filter
open scoped Classical Topology

set_option autoImplicit false
noncomputable section

structure Filler (w : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < w n
  summable : Summable w
  overlap : ∀ n, 2 * w n ≤ ∑' k : ℕ, w (n + 1 + k)

/-- Accepted mass strictly before the next decision. -/
def paid (w est : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => paid w est n +
      if 3 * w n / 2 ≤ est n - paid w est n then w n else 0

def fill (w est : ℕ → ℝ) : Set ℕ :=
  {n | 3 * w n / 2 ≤ est n - paid w est n}

theorem paid_eq_sum (w est : ℕ → ℝ) (n : ℕ) :
    paid w est n = ∑ k ∈ Finset.range n, if k ∈ fill w est then w k else 0 := by
  induction n with
  | zero => simp [paid]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, paid]
    by_cases h : 3 * w n / 2 ≤ est n - paid w est n
    · simp [fill, h]
    · simp [fill, h]

variable {w : ℕ → ℝ}

/-- The tail after n can absorb a rejection. -/
theorem Filler.reserve (F : Filler w) (n : ℕ) :
    2 * w n ≤ (∑' k, w k) - ∑ k ∈ Finset.range (n+1), w k := by
  have h : (∑ k ∈ Finset.range (n+1), w k) + (∑' k : ℕ, w (n + 1 + k)) =
      ∑' k, w k := by
    simpa only [add_comm] using F.summable.sum_add_tsum_nat_add (n+1)
  exact (F.overlap n).trans (le_of_eq (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)))

theorem Filler.residual (F : Filler w) {t : ℝ} (ht : 0 ≤ t)
    (hcap : t ≤ ∑' n, w n) (est : ℕ → ℝ)
    (he : ∀ n, t ≤ est n ∧ est n ≤ t + w n / 4) (n : ℕ) :
    0 ≤ t - paid w est n ∧
      t - paid w est n ≤ (∑' k, w k) - ∑ k ∈ Finset.range n, w k := by
  induction n with
  | zero => simpa [paid] using And.intro ht hcap
  | succ n ih =>
    have hw := F.pos n
    obtain ⟨hl,hu⟩ := he n
    rw [paid]
    by_cases h : 3 * w n / 2 ≤ est n - paid w est n
    · rw [if_pos h, Finset.sum_range_succ]
      constructor
      · linarith only [hw, hu, h]
      · linarith only [ih.2]
    · rw [if_neg h, add_zero]
      exact ⟨ih.1, by linarith only [hw, hl, h, F.reserve n]⟩

/-- Only the summability, overlap and numerical error bounds are inputs.
The subset is obtained by the recursion above. -/
theorem BX33_fill (F : Filler w) {t : ℝ} (ht : 0 ≤ t)
    (hcap : t ≤ ∑' n, w n) (est : ℕ → ℝ)
    (he : ∀ n, t ≤ est n ∧ est n ≤ t + w n / 4) :
    (∑' n, if n ∈ fill w est then w n else 0) = t := by
  have hs : Summable (fun n => if n ∈ fill w est then w n else 0) := by
    refine Summable.of_nonneg_of_le ?_ ?_ F.summable
    · intro n
      by_cases h : n ∈ fill w est <;> simp [h, (F.pos n).le]
    · intro n
      by_cases h : n ∈ fill w est <;> simp [h, (F.pos n).le]
  have hp := hs.hasSum.tendsto_sum_nat
  have htend : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hall : Tendsto (fun _ : ℕ => ∑' n, w n) atTop (𝓝 (∑' n, w n)) :=
    tendsto_const_nhds
  have hlow := htend.sub (hall.sub F.summable.hasSum.tendsto_sum_nat)
  rw [sub_self, sub_zero] at hlow
  have limit : Tendsto (paid w est) atTop (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow htend
    · intro n
      change t - ((∑' k, w k) - ∑ k ∈ Finset.range n, w k) ≤ paid w est n
      linarith only [(F.residual ht hcap est he n).2]
    · intro n
      exact sub_nonneg.mp (F.residual ht hcap est he n).1
  rw [show paid w est = (fun n =>
    ∑ k ∈ Finset.range n, if k ∈ fill w est then w k else 0) from
      funext (paid_eq_sum w est)] at limit
  exact tendsto_nhds_unique hp limit

theorem BX33_range (F : Filler w) {t : ℝ} (ht : 0 ≤ t) (hcap : t ≤ ∑' n, w n) :
    (∑' n, if n ∈ fill w (fun _ => t) then w n else 0) = t :=
  BX33_fill F ht hcap (fun _ => t) (fun n => ⟨le_rfl, by linarith [F.pos n]⟩)

/-- p is the total prescribed mass from the marker and free channels. -/
theorem BX33 (F : Filler w) (hcap : 1 ≤ ∑' n, w n) {p : ℝ}
    (hp : 0 ≤ p) (hsmall : p ≤ 1 / 4) (est : ℕ → ℝ)
    (he : ∀ n, 1 / 2 - p ≤ est n ∧ est n ≤ 1 / 2 - p + w n / 4) :
    p + (∑' n, if n ∈ fill w est then w n else 0) = 1 / 2 := by
  have h := BX33_fill F (t := 1 / 2 - p) (by linarith) (by linarith) est he
  rw [h]
  ring

theorem paid_congr {f g : ℕ → ℝ} (n : ℕ) (h : ∀ k < n, f k = g k) :
    paid w f n = paid w g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    simp only [paid, hp, h n (Nat.lt_succ_self _)]

/-- Each finite prefix of the filling is determined by one finite input
prefix whenever the stage estimates individually have that property. -/
theorem BX33_finite (w : ℕ → ℝ) (est : Set ℕ → ℕ → ℝ)
    (locality : ∀ n, ∃ m : ℕ, ∀ A B : Set ℕ,
      (∀ i < m, i ∈ A ↔ i ∈ B) → est A n = est B n) (N : ℕ) :
    ∃ m : ℕ, ∀ A B : Set ℕ, (∀ i < m, i ∈ A ↔ i ∈ B) →
      ∀ n < N, n ∈ fill w (est A) ↔ n ∈ fill w (est B) := by
  choose width hw using locality
  refine ⟨(Finset.range N).sup width, ?_⟩
  intro A B hab
  have he : ∀ k < N, est A k = est B k := by
    intro k hk
    have hle := Finset.le_sup (f := width) (Finset.mem_range.mpr hk)
    exact hw k A B (fun i hi => hab i (lt_of_lt_of_le hi hle))
  intro n hn
  have hp := paid_congr (w := w) n (f := est A) (g := est B)
    (fun k hk => he k (lt_trans hk hn))
  simp only [fill, Set.mem_setOf_eq, he n hn, hp]

end
end RoyalCourtWOB.PrimeReal
