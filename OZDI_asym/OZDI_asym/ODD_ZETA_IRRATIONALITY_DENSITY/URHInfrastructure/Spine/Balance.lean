import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandPrincipal
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHInfrastructure.Spine.Grand

/-!
# Principal AHVR moment statistics at odd anchors

The ordered comparison of the two xi statistics follows from the imported
primitive character theorem. The residual test itself uses only the full
principal response limit and keeps the order of the two cutoffs explicit.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.Infrastructure

open Filter MeasureTheory LanglandsAssembly TheEndOfRH
open LanglandsAssembly.PLSIAxiomatic GrandReadout
open scoped Topology

theorem principal_ordered :
    OrderedMatch principalMomentPNT.primeStatistic Xi.object.data.stat :=
  Xi.moment_match_iff.mpr (DIRICHLET_TO_RIEMANN literal_primitive)

theorem principal_arithmetic :
    arithmetic Xi.object.data.stat = principalReading := by
  have he := (orderedMatch_iff Xi.reads).mp principal_ordered
  exact he.eq.symm.trans (Xi.moment_reads.eq.trans Xi.slope_eq_principal)

variable {Z : ℂ → Prop}

/-- At fixed radius N both prime statistics use the same cutoff X.
The coefficient of the principal contribution may vary with j. -/
def balance (a : GrandReadout.Completed Z) (c : ℕ → ℝ) (j N X : ℕ) : ℝ :=
  oddAnchor j * ((a.finiteSlope j X - a.data.stat X (oddTest j N)) -
    c j * (Xi.object.finiteSlope j X - principalMomentPNT.primeStatistic X (oddTest j N)))

theorem balance_limits (a : GrandReadout.Completed Z) (ha : a.OrderBound)
    (c : ℕ → ℝ) (j : ℕ) :
    ∃ v : ℕ → ℝ, (∀ N, Tendsto (balance a c j N) atTop (𝓝 (v N))) ∧
      Tendsto v atTop (𝓝 (oddAnchor j * (a.slope j - arithmetic a.data.stat j))) := by
  have h : Reads a.data.stat (arithmetic a.data.stat) := by
    rw [(a.statistic_reads ha).eq]
    exact a.statistic_reads ha
  obtain ⟨u, hu, hlu⟩ := h j
  obtain ⟨w, hw, hlw⟩ := Xi.moment_reads j
  refine ⟨fun N => oddAnchor j * ((a.slope j - u N) -
    c j * (Xi.object.slope j - w N)), fun N => ?_, ?_⟩
  · exact (((a.slope_limit j).sub (hu N)).sub
      (((Xi.object.slope_limit j).sub (hw N)).const_mul (c j))).const_mul (oddAnchor j)
  · simpa only [sub_self, mul_zero, sub_zero] using
      ((hlu.const_sub (a.slope j)).sub
        ((hlw.const_sub (Xi.object.slope j)).const_mul (c j))).const_mul (oddAnchor j)

/-- Choose j, then N, then X. Each choice can be made arbitrarily far out. -/
def BalanceTest (a : GrandReadout.Completed Z) (c : ℕ → ℝ) : Prop :=
  ∃ᶠ j in atTop, ∃ᶠ N in atTop, ∃ᶠ X in atTop, balance a c j N X ≤ 1

private theorem upper {u : ℕ → ℝ} {x : ℝ} (h : Tendsto u atTop (𝓝 x))
    (hf : ∃ᶠ n in atTop, u n ≤ 1) : x ≤ 1 := by
  by_contra! hx
  obtain ⟨n, hn, hn'⟩ := (hf.and_eventually (h.eventually (Ioi_mem_nhds hx))).exists
  exact hn.not_gt hn'

theorem balance_iff (a : GrandReadout.Completed Z) (ha : a.OrderBound) (c : ℕ → ℝ) :
    BalanceTest a c ↔ ∀ s, Z s → s.re = (1:ℝ)/2 := by
  let W := a.model ha
  constructor
  · intro test
    apply W.iff_sparse.mpr
    unfold BalanceTest at test
    refine test.mono fun j hj => ?_
    obtain ⟨v, hv, hl⟩ := balance_limits a ha c j
    exact upper hl (hj.mono fun N hN => upper (hv N) hN)
  · intro line
    unfold BalanceTest
    refine (Eventually.of_forall ?_).frequently
    intro j
    obtain ⟨v, hv, hl⟩ := balance_limits a ha c j
    have hz : axisKernel (oddAnchor j) =ᵐ[W.divisor] (fun _ => 0) := by
      filter_upwards [W.support] with p hp
      obtain ⟨s, hs, he⟩ := hp
      simp [axisKernel, he, line s hs]
    have hlt : oddAnchor j * (a.slope j - arithmetic a.data.stat j) < 1 := by
      rw [W.gap, integral_congr_ae hz, integral_zero, mul_zero]
      exact zero_lt_one
    refine (hl.eventually (Iio_mem_nhds hlt)).frequently.mono fun N hN => ?_
    exact ((hv N).eventually (Iio_mem_nhds (show v N < 1 from hN))).frequently.mono
      fun X hX => (show balance a c j N X < 1 from hX).le

def Input (a : GrandReadout.Completed Z) : Prop :=
  ObjectTest a ∨ (a.OrderBound ∧ ∃ c, BalanceTest a c)

theorem Input.line {a : GrandReadout.Completed Z} (h : Input a) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  rcases h with t | ⟨ha, c, ht⟩
  · exact t.line
  · exact (balance_iff a ha c).mp ht

#print axioms principal_ordered
#print axioms principal_arithmetic
#print axioms balance_limits
#print axioms balance_iff
#print axioms Input.line

end Secondgen.Admission.OddURH.Infrastructure

end
