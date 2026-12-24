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


namespace IsingMatching
open scoped BigOperators

theorem PC31_EXPECTATION_CONGR {E : Type*} [DecidableEq E]
    (S : Finset E) (f g : Finset E → ℝ) (p : ℝ)
    (h : ∀ A ⊆ S, f A = g A) :
    bernoulliExpectation S f p = bernoulliExpectation S g p := by
  unfold bernoulliExpectation
  apply Finset.sum_congr rfl
  intro A hA
  rw [h A (Finset.mem_powerset.mp hA)]

theorem PC31_EXPECTATION_CONST_MUL {E : Type*} [DecidableEq E]
    (S : Finset E) (f : Finset E → ℝ) (p c : ℝ) :
    bernoulliExpectation S (fun A => c * f A) p =
      c * bernoulliExpectation S f p := by
  unfold bernoulliExpectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  ring

theorem PC31_BERNOULLI_FACTORIZATION {E : Type*} [DecidableEq E]
    (U V : Finset E) (h : Disjoint U V)
    (f g : Finset E → ℝ) (p : ℝ) :
    bernoulliExpectation (U ∪ V)
      (fun A => f (A ∩ U) * g (A ∩ V)) p =
    bernoulliExpectation U f p * bernoulliExpectation V g p := by
  classical
  induction U using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.empty_union, Finset.inter_empty, BERNOULLI_EXPECTATION_EMPTY]
    rw [← PC31_EXPECTATION_CONST_MUL]
    apply PC31_EXPECTATION_CONGR
    intro A hA
    rw [Finset.inter_eq_left.mpr hA]
  | @insert e U he ih =>
    have hUV : Disjoint U V := Finset.disjoint_left.mpr (by
      intro a ha hv
      exact (Finset.disjoint_left.mp h) (Finset.mem_insert_of_mem ha) hv)
    have hev : e ∉ V := fun hv =>
      (Finset.disjoint_left.mp h) (Finset.mem_insert_self _ _) hv
    have heu : e ∉ U ∪ V := by simp [he, hev]
    rw [Finset.insert_union, BERNOULLI_EXPECTATION_INSERT _ e heu,
      BERNOULLI_EXPECTATION_INSERT U e he]
    have hleft : bernoulliExpectation (U ∪ V)
        (fun A => f (A ∩ insert e U) * g (A ∩ V)) p =
        bernoulliExpectation (U ∪ V)
          (fun A => f (A ∩ U) * g (A ∩ V)) p := by
      apply PC31_EXPECTATION_CONGR
      intro A hA
      have hna : e ∉ A := fun ha => heu (hA ha)
      have hi : A ∩ insert e U = A ∩ U := by
        ext a
        by_cases hae : a = e
        · subst a
          simp [hna]
        · simp [hae]
      rw [hi]
    have hright : bernoulliExpectation (U ∪ V)
        (fun A => f (insert e A ∩ insert e U) * g (insert e A ∩ V)) p =
        bernoulliExpectation (U ∪ V)
          (fun A => f (insert e (A ∩ U)) * g (A ∩ V)) p := by
      apply PC31_EXPECTATION_CONGR
      intro A hA
      have hi : insert e A ∩ insert e U = insert e (A ∩ U) := by
        ext a
        by_cases hae : a = e <;> simp [hae]
      have hj : insert e A ∩ V = A ∩ V := by
        ext a
        by_cases hae : a = e
        · subst a
          simp [hev]
        · simp [hae]
      rw [hi, hj]
    rw [hleft, hright, ih hUV f, ih hUV (fun A => f (insert e A))]
    ring

end IsingMatching


namespace IsingMatching
theorem PC31_BERNOULLI_TRIPLE_FACTORIZATION
    {E : Type*} [DecidableEq E] (U V T : Finset E)
    (hUV : Disjoint U V) (hUT : Disjoint U T) (hVT : Disjoint V T)
    (f g h : Finset E → ℝ) (p : ℝ) :
    bernoulliExpectation (U ∪ V ∪ T)
      (fun A => f (A ∩ U) * g (A ∩ V) * h (A ∩ T)) p =
    bernoulliExpectation U f p * bernoulliExpectation V g p *
      bernoulliExpectation T h p := by
  classical
  have hd : Disjoint (U ∪ V) T := Finset.disjoint_left.mpr (by
    intro e he ht
    rcases Finset.mem_union.mp he with hu | hv
    · exact Finset.disjoint_left.mp hUT hu ht
    · exact Finset.disjoint_left.mp hVT hv ht)
  calc
    _ = bernoulliExpectation (U ∪ V ∪ T)
        (fun A => (f ((A ∩ (U ∪ V)) ∩ U) *
          g ((A ∩ (U ∪ V)) ∩ V)) * h (A ∩ T)) p := by
      apply PC31_EXPECTATION_CONGR
      intro A hA
      have hU : (A ∩ (U ∪ V)) ∩ U = A ∩ U := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      have hV : (A ∩ (U ∪ V)) ∩ V = A ∩ V := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      rw [hU, hV]
    _ = bernoulliExpectation (U ∪ V)
        (fun A => f (A ∩ U) * g (A ∩ V)) p *
        bernoulliExpectation T h p :=
      PC31_BERNOULLI_FACTORIZATION (U ∪ V) T hd
        (fun A => f (A ∩ U) * g (A ∩ V)) h p
    _ = _ := by rw [PC31_BERNOULLI_FACTORIZATION U V hUV]
end IsingMatching


namespace IsingMatching
theorem PC31_EXPECTATION_ONE {E : Type*} [DecidableEq E]
    (S : Finset E) (p : ℝ) :
    bernoulliExpectation S (fun _ => 1) p = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [BERNOULLI_EXPECTATION_EMPTY]
  | @insert e S he ih =>
    rw [BERNOULLI_EXPECTATION_INSERT S e he]
    change (1-p)*bernoulliExpectation S (fun _ => 1) p +
      p*bernoulliExpectation S (fun _ => 1) p = 1
    rw [ih]
    ring

theorem PC31_EXPECTATION_MARGINAL {E : Type*} [DecidableEq E]
    (U S : Finset E) (hU : U ⊆ S) (f : Finset E → ℝ) (p : ℝ) :
    bernoulliExpectation S (fun A => f (A ∩ U)) p =
      bernoulliExpectation U f p := by
  classical
  have hd : Disjoint U (S \ U) := Finset.disjoint_left.mpr (by
    intro e he hf
    exact (Finset.mem_sdiff.mp hf).2 he)
  have heq : U ∪ (S \ U) = S := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (he | he)
      · exact hU he
      · exact he.1
    · intro he
      by_cases hh : e ∈ U
      · exact Or.inl hh
      · exact Or.inr ⟨he, hh⟩
  calc
    _ = bernoulliExpectation (U ∪ (S \ U))
        (fun A => f (A ∩ U) * (fun _ : Finset E => (1 : ℝ)) (A ∩ (S \ U))) p := by
      rw [heq]
      simp
    _ = bernoulliExpectation U f p * bernoulliExpectation (S \ U) (fun _ => 1) p :=
      PC31_BERNOULLI_FACTORIZATION U (S \ U) hd f (fun _ => 1) p
    _ = _ := by rw [PC31_EXPECTATION_ONE, mul_one]
end IsingMatching


namespace IsingMatching
theorem PC31_AMBIENT_TRIPLE_FACTORIZATION {E : Type*} [DecidableEq E]
    (S U V T : Finset E) (hu : U ⊆ S) (hv : V ⊆ S) (ht : T ⊆ S)
    (hUV : Disjoint U V) (hUT : Disjoint U T) (hVT : Disjoint V T)
    (f g h : Finset E → ℝ) (p : ℝ) :
    bernoulliExpectation S (fun A => f (A ∩ U) * g (A ∩ V) * h (A ∩ T)) p =
      bernoulliExpectation U f p * bernoulliExpectation V g p *
        bernoulliExpectation T h p := by
  classical
  let Q := U ∪ V ∪ T
  have hQ : Q ⊆ S := Finset.union_subset (Finset.union_subset hu hv) ht
  calc
    _ = bernoulliExpectation S
        (fun A => f ((A ∩ Q) ∩ U) * g ((A ∩ Q) ∩ V) * h ((A ∩ Q) ∩ T)) p := by
      apply PC31_EXPECTATION_CONGR
      intro A hA
      have hU : (A ∩ Q) ∩ U = A ∩ U := by
        ext e
        simp only [Q, Finset.mem_inter, Finset.mem_union]
        tauto
      have hV : (A ∩ Q) ∩ V = A ∩ V := by
        ext e
        simp only [Q, Finset.mem_inter, Finset.mem_union]
        tauto
      have hT : (A ∩ Q) ∩ T = A ∩ T := by
        ext e
        simp only [Q, Finset.mem_inter, Finset.mem_union]
        tauto
      rw [hU, hV, hT]
    _ = bernoulliExpectation Q
        (fun A => f (A ∩ U) * g (A ∩ V) * h (A ∩ T)) p :=
      PC31_EXPECTATION_MARGINAL Q S hQ
        (fun A => f (A ∩ U) * g (A ∩ V) * h (A ∩ T)) p
    _ = _ := PC31_BERNOULLI_TRIPLE_FACTORIZATION U V T hUV hUT hVT f g h p
end IsingMatching
