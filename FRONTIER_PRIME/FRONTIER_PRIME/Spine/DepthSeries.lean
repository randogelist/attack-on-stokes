import FRONTIER_PRIME.Spine.ThreeForms

/-! No family hypothesis enters this file. An injective reindexing carries
the series on integers over to every pair of a root and a depth ≥ 2. -/
noncomputable section
namespace FrontierPrime
open PrimeSeedAdmissibility
open scoped Classical

def mass (q : ℕ) : ℝ := Real.log (q : ℝ) / (q : ℝ)
def deepMass (q : ℕ) : ℝ := if deep q then mass q else 0

def DepthStatement : Prop :=
  Summable (fun z : PrimeRoot × ℕ =>
    Real.log (primeChain z.1.val (z.2+2) : ℝ) / (primeChain z.1.val (z.2+2) : ℝ))

theorem mass_nonneg (q : ℕ) : 0 ≤ mass q := by
  by_cases h : q = 0
  · simp [mass, h]
  · have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
    exact div_nonneg (Real.log_nonneg hq) (Nat.cast_nonneg _)

theorem deep_nonneg (q : ℕ) : 0 ≤ deepMass q := by
  unfold deepMass
  split
  · exact mass_nonneg q
  · exact le_rfl

theorem mass_on_block {n q : ℕ} (hn : 1 ≤ n) (hl : 4 ≤ Real.log (n : ℝ))
    (hq : q ∈ Finset.Ioc n (2*n)) :
    mass q ≤ 2 * Real.log (n : ℝ) / (n : ℝ) := by
  obtain ⟨hlow,hhigh⟩ := Finset.mem_Ioc.mp hq
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnq : (n : ℝ) ≤ q := by exact_mod_cast hlow.le
  have hq0 := hn0.trans_le hnq
  have hq2 : (q : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hhigh
  have hlog := Real.log_le_log hq0 hq2
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne'] at hlog
  unfold mass
  calc
    _ ≤ 2 * Real.log (n : ℝ) / (q : ℝ) := by
      apply div_le_div_of_nonneg_right _ hq0.le
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hn0 hnq

theorem depth_block (h : TripleWeights) : BlockBound deepMass 2 := by
  obtain ⟨C,hC,N,hc⟩ := triple_block_rows h
  obtain ⟨A,hA⟩ := large_log
  refine ⟨2*C,by positivity,max N A,?_⟩
  intro n hn
  obtain ⟨hx,hl⟩ := hA n ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hx
  have hl0 : 0 < Real.log (n : ℝ) := by linarith
  refine (window_le deep mass n (2 * Real.log (n : ℝ) / (n : ℝ))
    (fun _ hi _ => mass_on_block hx hl hi)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (hc n ((le_max_left _ _).trans hn) hx hl) (by positivity : 0 ≤ 2 * Real.log (n : ℝ) / (n : ℝ))).trans_eq ?_
  unfold unitCost rate
  field_simp <;> ring

theorem depth_series_of_tail (h : TailBound deepMass 2) : DepthStatement := by
  have hz : (fun z : PrimeRoot × ℕ => mass (node z)) = deepMass ∘ node := by
    funext z
    simp only [Function.comp_apply, deepMass, if_pos (node_deep z)]
  change Summable (fun z : PrimeRoot × ℕ => mass (node z))
  rw [hz]
  exact h.1.comp_injective node_injective

theorem depth_tail_of_weights (hs : TripleWeights) : TailBound deepMass 2 :=
  tail_of_block deepMass deep_nonneg 2 (Or.inr rfl) (depth_block hs)

end FrontierPrime
end
