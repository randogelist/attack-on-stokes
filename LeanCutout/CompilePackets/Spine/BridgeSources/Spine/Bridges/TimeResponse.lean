
import Spine.M07.RegularRepresentation
import Spine.Bridges.TimeCuts

namespace AttackOnStokes.Bridges.TimeResponse

open MeasureTheory Set TimePartition TimeCuts
open scoped ENNReal

noncomputable section

private theorem gain (a : ℝ) (n : ℕ) : gghCellGain a n = ∑ j ∈ Finset.range n, a^j := by
  induction n with
  | zero => simp [gghCellGain]
  | succ n ih =>
    rw [gghCellGain,ih,Finset.sum_range_succ']
    simp only [pow_zero,pow_succ',← Finset.mul_sum,add_comm]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Preserve the actual number of blocks and bound the strictly lower
part by the known operator norm and the half-sized orthogonal diagonal. -/
theorem inverse_of_cuts (K : X →L[ℝ] X) (c : GGHOrthogonalCausalCuts K) {κ R : ℝ} (hK : ‖K‖ ≤ 2*κ*R) :
    ∃ B : X →L[ℝ] X, (∀ x, B x - K (B x) = x) ∧ (∀ x, B (x-K x) = x) ∧
      ‖B‖ ≤ 2*∑ j ∈ Finset.range c.count, (1+4*κ*R)^j := by
  let e := gghFiniteCellsOfOrthogonalCuts K c
  obtain ⟨B,hr,hl,hb⟩ := GGH_FINITE_CELL_INVERSE K e
  refine ⟨B,hr,hl,hb.trans ?_⟩
  let d := gghCutDiagonal c.cut K c.count
  have hd : ‖d‖ ≤ 1/2 := e.diagonal_small
  have h : 2*‖K-d‖ ≤ 1+4*κ*R := by linarith [norm_sub_le K d]
  change 2*gghCellGain (2*‖K-d‖) c.count ≤ _
  rw [gain]; gcongr with i hi


variable {A V : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The projections are the actual weighted trace/force cuts of a
strictly ordered physical mesh. Their nesting and energy identities
are consequences of Bochner L² orthogonality. -/
theorem inverseOnPhysicalCuts {T κ R : ℝ} (q : Mesh T (cells κ R)) (K : Data A V T →L[ℝ] Data A V T)
    (bound : ‖K‖ ≤ 2*κ*R)
    (causal : ∀ i ≤ cells κ R+1, ∀ x, prefixCut q i (K x) = prefixCut q i (K (prefixCut q i x)))
    (localBound : ∀ i < cells κ R+1, ∀ x,
      ‖gghCutBlock (prefixCut q) i (K (gghCutBlock (prefixCut q) i x))‖ ≤ (1/2:ℝ)*‖gghCutBlock (prefixCut q) i x‖) :
    ∃ B : Data A V T →L[ℝ] Data A V T, (∀ x, B x - K (B x) = x) ∧ (∀ x, B (x-K x) = x) ∧
      ‖B‖ ≤ 2*∑ j ∈ Finset.range (cells κ R+1), (1+4*κ*R)^j := by
  let c : GGHOrthogonalCausalCuts K := {
    count := cells κ R+1
    cut := prefixCut q
    zero_cut := prefix_zero q
    full_cut := prefix_full q
    nested := fun i j _ _ x => prefix_nested q i j x
    energy_split := fun i _ x => prefix_split q i x
    causal := causal
    local_small := localBound }
  exact inverse_of_cuts K c bound

#print axioms inverseOnPhysicalCuts

#print axioms inverse_of_cuts

end
end AttackOnStokes.Bridges.TimeResponse
