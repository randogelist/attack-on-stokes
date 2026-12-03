import RieszRoute

set_option maxHeartbeats 6000000

noncomputable section

namespace PNTPolar

open Filter MeasureTheory DirichletCharacter GRHReorg.SignedLandau
open scoped Topology BigOperators

/-- The right-hand side predicted by the Dirichlet series for the class of one.
The factor at one of the principal L-function is already removed in entireL. -/
def polarCandidate (M : ℕ) [NeZero M] (σ : ℝ) (z : ℂ) : ℂ :=
  (1 + ∑ χ : DirichletCharacter ℂ M, logDeriv (entireL χ) (z + (σ : ℂ))) /
    (Nat.totient M : ℂ) / (z + (σ : ℂ)) / z

/-- Identity restricted to an absolute-convergence half-plane. -/
def RightMellin (M : ℕ) [NeZero M] (σ : ℝ) : Prop :=
  ∀ z : ℂ, 2 < z.re → polarCandidate M σ z =
    ∫ v in Set.Ioi (0 : ℝ), ((Real.exp (-v) * primitive M σ v : ℝ) : ℂ) *
      Complex.exp ((1 - z) * (v : ℂ))

theorem candidate_meromorphic (M : ℕ) [NeZero M] (σ : ℝ) :
    Meromorphic (polarCandidate M σ) := by
  classical
  intro z
  have hc : MeromorphicAt
      (fun u : ℂ ↦ ∑ χ : DirichletCharacter ℂ M, logDeriv (entireL χ) (u + (σ : ℂ))) z := by
    apply MeromorphicAt.fun_sum
    intro χ _
    exact ((analyticAt_entireL χ (z + (σ : ℂ))).meromorphicAt.logDeriv).comp_analyticAt
      (g := fun u : ℂ ↦ u + (σ : ℂ)) (by fun_prop)
  exact ((((MeromorphicAt.const (1 : ℂ) z).add hc).div
      (MeromorphicAt.const (Nat.totient M : ℂ) z)).div
      ((MeromorphicAt.id z).add (MeromorphicAt.const (σ : ℂ) z))).div (MeromorphicAt.id z)

theorem candidate_analytic_right (M : ℕ) [NeZero M] {σ : ℝ} (hσ : 0 ≤ σ) :
    AnalyticOnNhd ℂ (fun z ↦ (z - 1) * polarCandidate M σ z) {z : ℂ | 1 ≤ z.re} := by
  classical
  intro z hz
  change 1 ≤ z.re at hz
  have hsh : 1 ≤ (z + (σ : ℂ)).re := by
    simpa only [Complex.add_re, Complex.ofReal_re] using (le_add_of_nonneg_right hσ).trans' hz
  have hshift0 : z + (σ : ℂ) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hsh
    linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    linarith
  have hφ : (Nat.totient M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (Nat.totient M)
  have hc : AnalyticAt ℂ
      (fun u : ℂ ↦ ∑ χ : DirichletCharacter ℂ M, logDeriv (entireL χ) (u + (σ : ℂ))) z := by
    apply Finset.analyticAt_fun_sum
    intro χ _
    have ha := analyticAt_entireL χ (z + (σ : ℂ))
    have hd : AnalyticAt ℂ (logDeriv (entireL χ)) (z + (σ : ℂ)) :=
      ha.deriv.div ha (entireL_ne_zero χ hsh)
    exact hd.comp (f := fun u : ℂ ↦ u + (σ : ℂ)) (by fun_prop)
  have one : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) z := analyticAt_const
  have denom : AnalyticAt ℂ (fun _ : ℂ ↦ (Nat.totient M : ℂ)) z := analyticAt_const
  have zplus : AnalyticAt ℂ (fun u : ℂ ↦ u + (σ : ℂ)) z := by fun_prop
  exact (analyticAt_id.sub one).mul
    ((((one.add hc).div denom hφ).div zplus hshift0).div analyticAt_id hz0)

/-- Shared zeros add with their orders in the class-one residue. -/
theorem candidate_residue (M : ℕ) [NeZero M] {σ : ℝ} (hσ : 0 ≤ σ)
    (w : ℂ) (hw : 0 < w.re) :
    Tendsto (fun z : ℂ ↦ (z - w) * polarCandidate M σ z) (𝓝[≠] w)
      (𝓝 (residue M σ w)) := by
  classical
  have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] w) (𝓝 w) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hshift : Tendsto (fun z : ℂ ↦ z + (σ : ℂ)) (𝓝[≠] w) (𝓝[≠] (w + (σ : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hid.add_const _, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ w at hz
    change z + (σ : ℂ) ≠ w + (σ : ℂ)
    exact fun e ↦ hz (add_right_cancel e)
  have hterm (χ : DirichletCharacter ℂ M) :
      Tendsto (fun z : ℂ ↦ (z - w) * logDeriv (entireL χ) (z + (σ : ℂ)))
        (𝓝[≠] w) (𝓝 (analyticOrderNatAt (entireL χ) (w + (σ : ℂ)) : ℂ)) := by
    simpa only [Function.comp_def, add_sub_add_right_eq_sub, add_zero] using
      ((tendsto_sub_mul_logDeriv_entireL (s := w + (σ : ℂ)) χ).2.comp hshift)
  have hsum := tendsto_finsetSum Finset.univ (fun χ _ ↦ hterm χ)
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hw
    exact lt_irrefl _ hw
  have hwp : w + (σ : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he
    linarith
  have ht := ((((hid.sub_const w).add hsum).div_const (Nat.totient M : ℂ)).div
    (hid.add_const (σ : ℂ)) hwp).div hid hw0
  have hpt := ht.congr' (f₂ := fun z : ℂ ↦ (z - w) * polarCandidate M σ z)
    (Filter.Eventually.of_forall (fun z => by
      simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, polarCandidate,
        ← mul_div_assoc, mul_add, mul_one, Finset.mul_sum]))
  simpa only [residue, mass, Nat.cast_sum, sub_self, zero_add] using hpt

end PNTPolar
end

#print axioms PNTPolar.candidate_meromorphic
#print axioms PNTPolar.candidate_analytic_right
#print axioms PNTPolar.candidate_residue
