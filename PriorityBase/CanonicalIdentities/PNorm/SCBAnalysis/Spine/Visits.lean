import PNorm.SCBAnalysis.Spine.Accounting

/-!
A strict witness for (241) replaces a supremum and does not require
attainment. The input to the cutoff transfer contains no selector
predicate. The proof transports exactly the image that failed the list.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open Filter
namespace PNorm.SCBAnalysis

def waveSq (k : Mode) : ℝ := ∑ j : Fin 3, (k j : ℝ) ^ 2

/-- Scalar readouts of one fixed restart and all its chart images.
The continuum coefficient is its magnitude at log-height t.
Energy is evaluated as a function of physical time. -/
structure Trace where
  allowed : ℕ → ℝ → ℕ → Prop
  magnitude : ℝ → Mode → ℝ
  budget : ℕ → ℕ
  half : ℕ → ℕ → ℝ
  retained : ℕ → ℕ → Mode → Prop
  energy : ℕ → ℕ → Mode → ℝ → ℝ
  frequencyLoss : ℕ → Mode → ℝ
  δ : ℝ
  cE : ℝ
  cD : ℝ
  δpos : 0 < δ
  cEpos : 0 < cE
  cDpos : 0 < cD

namespace Trace
variable (T : Trace)

def large (P : ℕ) (t : ℝ) (k : Mode) : Prop :=
  T.δ < (Real.log P) ^ 3 * waveSq k * T.magnitude t k

def productive (M n P : ℕ) (l : Mode) : Prop :=
  T.retained M n l ∧ 1 < P ∧ 0 < T.frequencyLoss M l ∧
  T.cE / (Real.log P) ^ 6 ≤ waveSq l * T.energy M n l (T.half M n) ∧
  T.cD / (T.frequencyLoss M l * (P : ℝ) * (Real.log P) ^ 7) ≤
    deriv (T.energy M n l) (T.half M n)

theorem slope_pos {M n P : ℕ} {l : Mode} (h : T.productive M n P l) :
    0 < deriv (T.energy M n l) (T.half M n) := by
  obtain ⟨_, hp, hb, _, hs⟩ := h
  have hp' : (1 : ℝ) < P := by exact_mod_cast hp
  have hlog := Real.log_pos hp'
  have hP : (0 : ℝ) < P := lt_trans zero_lt_one hp'
  exact lt_of_lt_of_le (div_pos T.cDpos (by positivity)) hs

/-- The selected support in the supremum of (241). -/
def hot (S : Spectrum) (d : ℕ) : Prop :=
  ∃ (t : ℝ) (P : ℕ), P ∈ S.shells d ∧ T.allowed d t P ∧
    ∃ a ∈ S.cones, ∃ k, S.selected a P d k ∧ T.large P t k

def quietCost (S : Spectrum) (d : ℕ) : ℝ := by
  classical
  exact if T.hot S d then 0 else S.cost d

def visit (S : Spectrum) (M d n : ℕ) : Prop :=
  T.budget n = d ∧ ∃ P ∈ S.shells d, ∃ a ∈ S.cones, M ∈ S.charts a ∧
    ∃ k ∈ S.modes a P, S.missed d (S.image M k) ∧ T.productive M n P (S.image M k)

def fixedVisits (S : Spectrum) : Prop :=
  ∃ M ∈ S.cones.biUnion S.charts, ∀ D N : ℕ,
    ∃ d ≥ D, ∃ n ≥ N, T.visit S M d n

end Trace

/-- Only this local estimate is used in the summation over quiet budgets. -/
def QuietEstimate (S : Spectrum) (T : Trace) (B : Accounting S) : Prop :=
  ∀ d ≥ B.onset, ¬ T.hot S d → B.cellEstimate d

/-- These inputs are required from the PDE side. They involve neither
summability of the exceptional budgets nor existence of a selected visit. -/
structure Transport (S : Spectrum) (T : Trace) (B : Accounting S) : Prop where
  signed211 : QuietEstimate S T B
  cutoff78 : ∀ d ≥ B.onset, ∀ (t : ℝ) (P : ℕ), P ∈ S.shells d →
    T.allowed d t P → ∀ a ∈ S.cones, ∀ k ∈ S.modes a P,
    T.large P t k → ∀ M ∈ S.charts a,
    ∃ n, T.budget n = d ∧ T.productive M n P (S.image M k)

namespace QuietEstimate
variable {S : Spectrum} {T : Trace} {B : Accounting S}

/-- Finite form of (242), with an explicit initial segment. -/
theorem finite242 (h : QuietEstimate S T B) (s : Finset ℕ) :
    ∑ d ∈ s, T.quietCost S d ≤
      B.factor * (B.L / (1 - B.w)) + ∑ d ∈ Finset.range B.onset, S.cost d := by
  classical
  have hpt (d : ℕ) : T.quietCost S d ≤ B.factor * B.payment d +
      (if d ∈ Finset.range B.onset then S.cost d else 0) := by
    have hpay := mul_nonneg B.factor_nonneg (B.payment_nonneg d)
    by_cases hhot : T.hot S d
    · simp only [Trace.quietCost, if_pos hhot]
      apply add_nonneg hpay
      split
      · exact S.cost_nonneg d
      · exact le_rfl
    simp only [Trace.quietCost, if_neg hhot]
    by_cases he : d ∈ Finset.range B.onset
    · rw [if_pos he]
      exact le_add_of_nonneg_left hpay
    rw [if_neg he, add_zero]
    have hd : B.onset ≤ d := le_of_not_gt (fun hl => he (Finset.mem_range.mpr hl))
    exact B.cost_bound d hd (h d hd hhot)
  calc
    _ ≤ ∑ d ∈ s, (B.factor * B.payment d +
          if d ∈ Finset.range B.onset then S.cost d else 0) :=
      Finset.sum_le_sum (fun d _ => hpt d)
    _ = B.factor * (∑ d ∈ s, B.payment d) +
          ∑ d ∈ s.filter (fun d => d ∈ Finset.range B.onset), S.cost d := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (B.payment_bound s) B.factor_nonneg)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hx => (Finset.mem_filter.mp hx).2) (fun d _ _ => S.cost_nonneg d))

/-- The exceptional-budget series in (242). No assumption (237). -/
theorem summable242 (h : QuietEstimate S T B) : Summable (T.quietCost S) := by
  refine summable_of_sum_le ?_ h.finite242
  intro d
  unfold Trace.quietCost
  split
  · exact le_rfl
  · exact S.cost_nonneg d

theorem lateHot (h : QuietEstimate S T B) {C : ℝ} (hc : 0 ≤ C) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, S.passes C d → T.hot S d := by
  classical
  have hε : 0 < 1 / (1 + C) := by positivity
  have he : ∀ᶠ d : ℕ in atTop, T.quietCost S d < 1 / (1 + C) :=
    h.summable242.tendsto_atTop_zero.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨N, ?_⟩
  intro d hd hp
  by_contra hn
  have ht := hN d hd
  rw [Trace.quietCost, if_neg hn] at ht
  exact (not_lt_of_ge (S.cost_of_pass hc hp)) ht

end QuietEstimate

namespace Transport
variable {S : Spectrum} {T : Trace} {B : Accounting S}

theorem summable242 (h : Transport S T B) : Summable (T.quietCost S) :=
  h.signed211.summable242

/-- A qualifying image has a productive visit at that very budget. -/
theorem visit_of_hot (h : Transport S T B) {d : ℕ} (hd : B.onset ≤ d)
    (hot : T.hot S d) : ∃ M ∈ S.cones.biUnion S.charts, ∃ n, T.visit S M d n := by
  obtain ⟨t, P, hp, ht, a, ha, k, ⟨hk, M, hM, hm⟩, hlarge⟩ := hot
  obtain ⟨n, hn, hv⟩ := h.cutoff78 d hd t P hp ht a ha k hk hlarge M hM
  exact ⟨M, Finset.mem_biUnion.mpr ⟨a, ha, hM⟩, n, hn, P, hp, a, ha, hM, k, hk, hm, hv⟩

/-- BX86 in the original order of quantifiers. -/
theorem late243 (h : Transport S T B) {C : ℝ} (hc : 0 ≤ C) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, S.passes C d →
      ∃ M ∈ S.cones.biUnion S.charts, ∃ n, T.visit S M d n := by
  obtain ⟨N, hN⟩ := h.signed211.lateHot hc
  refine ⟨max N B.onset, ?_⟩
  intro d hd hp
  exact h.visit_of_hot ((le_max_right _ _).trans hd) (hN d ((le_max_left _ _).trans hd) hp)

end Transport
end PNorm.SCBAnalysis
end
