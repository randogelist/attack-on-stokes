import Spine.BondExpectation

open scoped BigOperators
namespace IsingMatching

theorem BERNOULLI_EXPECTATION_INSERT {E : Type*} [DecidableEq E]
    (S : Finset E) (e : E) (he : e ∉ S)
    (f : Finset E → ℝ) (p : ℝ) :
    bernoulliExpectation (insert e S) f p =
      (1-p)*bernoulliExpectation S f p +
      p*bernoulliExpectation S (fun A => f (insert e A)) p := by
  classical
  unfold bernoulliExpectation
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro A hA
        have hc := Finset.card_le_card (Finset.mem_powerset.mp hA)
        rw [Finset.card_insert_of_notMem he]
        have hd : S.card + 1 - A.card = S.card - A.card + 1 := by omega
        rw [hd, pow_succ]
        ring
      · apply Finset.sum_congr rfl
        intro A hA
        have hn : e ∉ A := fun h => he (Finset.mem_powerset.mp hA h)
        rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem hn]
        have hd : S.card + 1 - (A.card + 1) = S.card - A.card := by omega
        rw [hd, pow_succ]
        ring
    · intro A hA B hB hab
      have ha : e ∉ A := fun h => he (Finset.mem_powerset.mp hA h)
      have hb : e ∉ B := fun h => he (Finset.mem_powerset.mp hB h)
      have hh := congrArg (fun T : Finset E => T.erase e) hab
      simpa [ha,hb] using hh
  · apply Finset.disjoint_left.mpr
    intro A hA hB
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hB
    exact he (Finset.mem_powerset.mp hA (Finset.mem_insert_self _ _))

end IsingMatching
