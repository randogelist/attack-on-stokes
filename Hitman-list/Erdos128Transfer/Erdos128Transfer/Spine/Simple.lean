import Erdos128Transfer.Spine.Bisection

/-! Adapter from simple graphs, and the sharpness witness for (29). -/
noncomputable section
open scoped Classical
namespace Erdos128Transfer
variable {ι : Type*}

def NoTriangle (H : SimpleGraph ι) : Prop :=
  ∀ i j k, H.Adj i j → H.Adj i k → ¬ H.Adj j k

def ofSimple (H : SimpleGraph ι) (ht : NoTriangle H) : Graph ι where
  adj i j := if H.Adj i j then 1 else 0
  bit i j := by by_cases h : H.Adj i j <;> simp [h]
  symm i j := by
    have hh : H.Adj i j ↔ H.Adj j i := ⟨fun h => h.symm, fun h => h.symm⟩
    simp only [hh]
  triangle i j k := by
    by_cases h : H.Adj i j
    · by_cases h' : H.Adj i k
      · simp [ht i j k h h']
      · simp [h']
    · simp [h]

theorem simple_bisection [Fintype ι] (H : SimpleGraph ι) (ht : NoTriangle H)
    (w : ι → ℝ) (hw : 0 ≤ w) :
    ∃ z, 0 ≤ z ∧ z ≤ w ∧ mass z = mass w / 2 ∧
      (ofSimple H ht).cost z + (ofSimple H ht).cost (w-z) ≤ (mass w)^2 / 16 :=
  (ofSimple H ht).bisection hw

def edge : Graph Bool where
  adj i j := if i = j then 0 else 1
  bit i j := by cases i <;> cases j <;> simp
  symm i j := by cases i <;> cases j <;> simp
  triangle i j k := by cases i <;> cases j <;> cases k <;> simp

def splitWeights (i : Bool) : ℝ := if i then 3/4 else 1/4

theorem edge_cost (x : Bool → ℝ) : edge.cost x = x false * x true := by
  simp [Graph.cost, Graph.pair, Graph.degree, edge, Fintype.sum_bool]
  <;> ring

theorem sharp16 : mass splitWeights = 1 ∧
    (0 : Bool → ℝ) ≤ splitWeights ∧
    ∀ z : Bool → ℝ, (0 ≤ z ∧ z ≤ splitWeights ∧ mass z = 1/2) →
      1/16 ≤ edge.cost z + edge.cost (splitWeights-z) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [mass, splitWeights, Fintype.sum_bool]
  · intro j
    change 0 ≤ splitWeights j
    cases j <;> norm_num [splitWeights]
  · rintro z ⟨hz, hu, hm⟩
    have hl : 0 ≤ z false := hz false
    have hh : z false ≤ 1/4 := hu false
    simp only [mass, Fintype.sum_bool] at hm
    have he : z true = 1/2-z false := by linarith
    rw [edge_cost, edge_cost, Pi.sub_apply, Pi.sub_apply, he]
    change 1/16 ≤ z false * (1/2-z false) + (1/4-z false)*(3/4-(1/2-z false))
    nlinarith only [mul_nonneg hl (sub_nonneg.mpr hh)]

end Erdos128Transfer
