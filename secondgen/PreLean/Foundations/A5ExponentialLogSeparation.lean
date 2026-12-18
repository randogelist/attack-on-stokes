import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# A5 — Finite exponential-logarithmic separation

Use exp(-alpha * log n) for n>0 rather than overloaded real powers.
Index by distinct pairs (alpha,m), allowing several logarithmic degrees
at a common decay exponent.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A5

def decay (α : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-α * Real.log (n : ℝ))

def row {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ s, c i * decay (α i) n *
    (Real.log (n : ℝ)) ^ (m i)

def DistinctPair {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (m : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (α i, m i) ≠ (α j, m j)

def VanishesOnUnboundedRows {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (U : Set ℕ) : Prop :=
  U.Infinite ∧ ∀ n ∈ U, 2 ≤ n → row s c α m n = 0

def LogPowerDecayTarget (δ : ℝ) (r : ℕ) : Prop :=
  0 < δ →
    Filter.Tendsto
      (fun n : ℕ => Real.exp (-δ * Real.log (n : ℝ)) *
        (Real.log (n : ℝ)) ^ r)
      Filter.atTop (nhds 0)


/-- The nonzero leading term, normalized by its own positive row factor.
The limit below is derived from distinct pairs and divergence of q. -/
def LeadingRowRecovery {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (q : ℕ → ℕ) : Prop :=
  (∃ i ∈ s, c i ≠ 0) →
    ∃ i ∈ s, c i ≠ 0 ∧
      Filter.Tendsto
        (fun k : ℕ => row s c α m (q k) /
          (decay (α i) (q k) * (Real.log (q k : ℝ)) ^ (m i)))
        Filter.atTop (nhds (c i))

/-- Separation receiver: once the leading-term limit has been proved along
the chosen row sequence, exact row vanishing contradicts nonzero support.
The provider is constructed below. -/
theorem separation_of_leading_row_recovery {ι : Type*} (s : Finset ι)
    (c α : ι → ℝ) (m : ι → ℕ) (q : ℕ → ℕ)
    (hrec : LeadingRowRecovery s c α m q)
    (hzero : ∀ k, row s c α m (q k) = 0) :
    ∀ i ∈ s, c i = 0 := by
  intro i hi
  by_contra hci
  obtain ⟨j, _, hcj, hlim⟩ := hrec ⟨i, hi, hci⟩
  have heq :
      (fun k : ℕ => row s c α m (q k) /
        (decay (α j) (q k) * (Real.log (q k : ℝ)) ^ (m j))) =
        (fun _ : ℕ => (0 : ℝ)) := by
    funext k
    rw [hzero k, zero_div]
  rw [heq] at hlim
  have hlim0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_nhds
  exact hcj (tendsto_nhds_unique hlim hlim0)

open Filter
open scoped Topology

private theorem log_nat_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem logPowerDecay (δ : ℝ) (r : ℕ) : LogPowerDecayTarget δ r := by
  intro hδ
  simpa only [Function.comp_def, Real.rpow_natCast, mul_comm] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r : ℝ) δ hδ).comp log_nat_atTop

/-- A strictly larger decay exponent dominates any signed difference
of log degrees. Only the eventual positive-log tail is used. -/
theorem ratio_decay {α β : ℝ} (h : α < β) (m r : ℕ) :
    Tendsto (fun n : ℕ => (decay β n * Real.log (n : ℝ) ^ m) /
      (decay α n * Real.log (n : ℝ) ^ r)) atTop (𝓝 0) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((m : ℝ) - (r : ℝ)) (β - α) (sub_pos.mpr h)
  refine (ht.comp log_nat_atTop).congr' ?_
  filter_upwards [log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  simp only [Function.comp_apply, decay]
  rw [Real.rpow_sub hn, Real.rpow_natCast, Real.rpow_natCast,
    show -(β - α) * Real.log (n : ℝ) = -β * Real.log (n : ℝ) - -α * Real.log (n : ℝ) by ring,
    Real.exp_sub, mul_comm, div_mul_div_comm]

theorem ratio_log (α : ℝ) {m r : ℕ} (hm : m < r) :
    Tendsto (fun n : ℕ => (decay α n * Real.log (n : ℝ) ^ m) /
      (decay α n * Real.log (n : ℝ) ^ r)) atTop (𝓝 0) := by
  have hh : (0 : ℝ) < (r : ℝ) - (m : ℝ) := sub_pos.mpr (by exact_mod_cast hm)
  refine ((tendsto_rpow_neg_atTop hh).comp log_nat_atTop).congr' ?_
  filter_upwards [log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  simp only [Function.comp_apply, decay]
  rw [neg_sub, Real.rpow_sub hn, Real.rpow_natCast, Real.rpow_natCast,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

/-- Select the slowest decay on the nonzero support and then the largest
log degree at that exponent. Exactly one normalized term survives. -/
theorem leadingRowRecovery_of_distinct {ι : Type*} {s : Finset ι}
    {α : ι → ℝ} {m : ι → ℕ} (c : ι → ℝ) (hd : DistinctPair s α m)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) : LeadingRowRecovery s c α m q := by
  classical
  rintro ⟨j, hj, hjc⟩
  let S := s.filter (fun k => c k ≠ 0)
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image α ⟨j, Finset.mem_filter.mpr ⟨hj, hjc⟩⟩
  let T := S.filter (fun k => α k = α a)
  obtain ⟨i, hi, hmax⟩ := T.exists_max_image m ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨his, hia⟩ := Finset.mem_filter.mp hi
  obtain ⟨his', hci⟩ := Finset.mem_filter.mp his
  refine ⟨i, his', hci, ?_⟩
  let B (k : ι) (n : ℕ) := decay (α k) n * Real.log (n : ℝ) ^ m k
  let F (k : ι) (n : ℕ) := c k * (B k n / B i n)
  let L (k : ι) := if k = i then c i else 0
  have ht : Tendsto (fun n => ∑ k ∈ s, F k n) atTop (𝓝 (∑ k ∈ s, L k)) := by
    refine tendsto_finsetSum (f := F) (a := L) s ?_
    intro k hk
    by_cases hki : k = i
    · subst k
      have hc : Tendsto (fun _ : ℕ => L i) atTop (𝓝 (L i)) := tendsto_const_nhds
      refine hc.congr' ?_
      filter_upwards [log_nat_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      have hb : B i n ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ hn.ne')
      simp [F, L, hb]
    · simp only [L, if_neg hki]
      by_cases hck : c k = 0
      · simpa only [F, hck, zero_mul] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      have hks : k ∈ S := Finset.mem_filter.mpr ⟨hk, hck⟩
      have hr : Tendsto (fun n => B k n / B i n) atTop (𝓝 0) := by
        rcases (hmin k hks).eq_or_lt with he | he
        · have hm : m k < m i := (hmax k (Finset.mem_filter.mpr ⟨hks, he.symm⟩)).lt_of_ne
            (fun heq => hd k hk i his' hki (Prod.ext (he.symm.trans hia.symm) heq))
          simp only [B, hia, ← he]
          exact ratio_log (α a) hm
        · exact ratio_decay (hia.trans_lt he) (m k) (m i)
      simpa only [F, mul_zero] using hr.const_mul (c k)
  have hl : (∑ k ∈ s, L k) = c i := by simp [L, his']
  rw [hl] at ht
  simpa only [Function.comp_def, row, Finset.sum_div, F, B, mul_assoc, mul_div_assoc]
    using ht.comp hq

/-- Arbitrary infinite subsets of the naturals suffice, including sparse ones. -/
theorem separation {ι : Type*} {s : Finset ι} {c α : ι → ℝ} {m : ι → ℕ}
    {U : Set ℕ} (hd : DistinctPair s α m) (hv : VanishesOnUnboundedRows s c α m U) :
    ∀ i ∈ s, c i = 0 := by
  choose q hq hgt using fun k : ℕ => hv.1.exists_gt (max k 2)
  have hge : ∀ k, k ≤ q k := fun k => (le_max_left k 2).trans (hgt k).le
  have ht : Tendsto q atTop atTop := tendsto_atTop_mono hge tendsto_id
  apply separation_of_leading_row_recovery s c α m q (leadingRowRecovery_of_distinct c hd ht)
  intro k
  exact hv.2 _ (hq k) ((le_max_right k 2).trans (hgt k).le)

end Secondgen.Foundations.A5
