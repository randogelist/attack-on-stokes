import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.KernelApprox
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.MomentTransfer
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Continuation

/-!
The forward implication already supplies inner limits via FromPrimePairs.
The rational case only has to determine their values on a cofinal tail.
The converse needs all inner limits only in the irrational case.
-/

noncomputable section
namespace BKQ
open Filter
open scoped Classical Topology ComplexConjugate

def MomentAt (k j : ℕ) (v : ℂ) : Prop :=
  ∀ l : ℤ, l ≠ 0 → Tendsto (fun X => momentSq k j X l) atTop (𝓝 v)

/-- Single-prime information sufficient for both implications. -/
structure MomentLaw : Prop where
  cancel : ∀ k, Irrational (oddValue k) → ∀ j, MomentAt k j 0
  concentrate : ∀ k, ¬ Irrational (oddValue k) → ∀ᶠ j in atTop, MomentAt k j 1

private def limitMode (k : ℕ) : ℂ :=
  if Irrational (oddValue k) then 0 else 1

private theorem target_error (k n : ℕ) (S : Finset ℤ) (a : ℤ → ℂ) {ε : ℝ}
    (he : 0 < ε)
    (ha : ∀ x : ℝ, ‖(pairKernel n x : ℂ) -
        (1 / ((n : ℂ) + 1) + ∑ l ∈ S, a l * phaseChar l x)‖ ≤ ε) :
    ‖(evaluatedRows k n : ℂ) -
        (1 / ((n : ℂ) + 1) + ∑ l ∈ S, a l * limitMode k)‖ ≤ ε := by
  by_cases hk : Irrational (oddValue k)
  · simpa [evaluatedRows, limitMode, hk] using he.le
  · simpa [evaluatedRows, limitMode, hk, pairKernel, phaseChar] using ha 0

/-- Approximation costs ε on the finite data and ε at the limiting law. -/
private theorem pair_of_moments (k n j : ℕ) (h : MomentAt k j (limitMode k)) :
    Tendsto (pairAverage k n j) atTop (𝓝 (evaluatedRows k n)) := by
  apply Filter.tendsto_ofReal_iff.mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  obtain ⟨S, a, hn, ha⟩ := kernel_approx n he
  let f (X : ℕ) : ℂ := 1 / ((n : ℂ) + 1) + ∑ l ∈ S, a l * momentSq k j X l
  let b : ℂ := 1 / ((n : ℂ) + 1) + ∑ l ∈ S, a l * limitMode k
  have hs : Tendsto (fun X => ∑ l ∈ S, a l * momentSq k j X l)
      atTop (𝓝 (∑ l ∈ S, a l * limitMode k)) := by
    refine tendsto_finsetSum (f := fun l X => a l * momentSq k j X l)
      (a := fun l => a l * limitMode k) S ?_
    intro l hl
    exact tendsto_const_nhds.mul (h l (hn l hl))
  have hf : Tendsto f atTop (𝓝 b) := tendsto_const_nhds.add hs
  have hb : dist b (evaluatedRows k n : ℂ) ≤ ε / 4 := by
    rw [dist_comm, dist_eq_norm]
    exact target_error k n S a he ha
  filter_upwards [pairMass_eventually_pos k j, Metric.tendsto_nhds.mp hf (ε / 4) he]
    with X hX hnear
  have hX' : dist (pairAverage k n j X : ℂ) (f X) ≤ ε / 4 := by
    rw [dist_eq_norm]
    exact transfer_error k n j X hX S a ha
  calc
    _ ≤ dist (pairAverage k n j X : ℂ) (f X) + dist (f X) (evaluatedRows k n : ℂ) :=
      dist_triangle _ _ _
    _ ≤ ε / 4 + (dist (f X) b + dist b (evaluatedRows k n : ℂ)) :=
      add_le_add hX' (dist_triangle _ _ _)
    _ < ε := by linarith

theorem pair_irrational (hm : MomentLaw) {k : ℕ} (hk : Irrational (oddValue k))
    (n j : ℕ) : Tendsto (pairAverage k n j) atTop (𝓝 (evaluatedRows k n)) := by
  apply pair_of_moments
  simpa only [limitMode, if_pos hk] using hm.cancel k hk j

theorem pair_eventual (hm : MomentLaw) (k n : ℕ) :
    ∀ᶠ j in atTop, Tendsto (pairAverage k n j) atTop (𝓝 (evaluatedRows k n)) := by
  by_cases hk : Irrational (oddValue k)
  · exact Eventually.of_forall (pair_irrational hm hk n)
  · filter_upwards [hm.concentrate k hk] with j hj
    apply pair_of_moments
    simpa only [limitMode, if_neg hk] using hj

theorem identify_pairLaw (hm : MomentLaw) {c : ℕ → ℕ → ℝ} (hc : PairLaw c) :
    c = evaluatedRows := by
  funext k n
  obtain ⟨row, hi, ho⟩ := hc.2 k n
  have he : row =ᶠ[atTop] fun _ => evaluatedRows k n := by
    filter_upwards [pair_eventual hm k n] with j hj
    exact tendsto_nhds_unique (hi j) hj
  exact tendsto_nhds_unique (ho.congr' he) tendsto_const_nhds

theorem evaluation_of_continuation (hm : MomentLaw) {B : ℂ → ℂ}
    (hb : FromPrimePairs B) : PrimeLimitEvaluation := by
  obtain ⟨c, hc, _⟩ := hb
  have he := identify_pairLaw hm hc
  rw [he] at hc
  exact fun k n => hc.2 k (n + 1)

theorem evaluation_of_all_odd (hm : MomentLaw) (ho : AllOddIrrational) :
    PrimeLimitEvaluation := by
  intro k n
  have hk := allOdd_iff_rows.mp ho k
  exact ⟨fun _ => evaluatedRows k (n + 1), pair_irrational hm hk (n + 1),
    tendsto_const_nhds⟩

end BKQ
end
