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


namespace IsingMatching
open scoped BigOperators
theorem PC31_SINGLETON_OPEN {E : Type*} [DecidableEq E] (e : E) (p : ℝ) :
    bernoulliExpectation {e} (fun A => if e ∈ A then 1 else 0) p = p := by
  classical
  have he : e ∉ (∅ : Finset E) := by simp
  rw [show ({e} : Finset E) = insert e ∅ from rfl, BERNOULLI_EXPECTATION_INSERT _ e he]
  simp [BERNOULLI_EXPECTATION_EMPTY]

theorem PC31_EXIT_EVENT_FACTOR {E : Type*} [DecidableEq E]
    (S U T : Finset E) (e : E) (hu : U ⊆ S) (he : e ∈ S) (ht : T ⊆ S)
    (hue : Disjoint U {e}) (hut : Disjoint U T) (het : Disjoint {e} T)
    (f h : Finset E → ℝ) (p : ℝ) :
    bernoulliExpectation S (fun A => f (A ∩ U) *
      (if e ∈ A ∩ {e} then 1 else 0) * h (A ∩ T)) p =
      bernoulliExpectation U f p * p * bernoulliExpectation T h p := by
  rw [PC31_AMBIENT_TRIPLE_FACTORIZATION S U {e} T hu
    (Finset.singleton_subset_iff.mpr he) ht hue hut het
    f (fun A => if e ∈ A then (1 : ℝ) else 0) h p]
  rw [PC31_SINGLETON_OPEN]

theorem PC31_EXIT_SUM_BOUND {I : Type*} [DecidableEq I]
    (J : Finset I) (a b : I → ℝ) (p w : ℝ)
    (hp : 0 ≤ p) (ha : ∀ i ∈ J, 0 ≤ a i) (hb : ∀ i ∈ J, b i ≤ w) :
    (∑ i ∈ J, a i * p * b i) ≤ (∑ i ∈ J, a i * p) * w := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (hb i hi) (mul_nonneg (ha i hi) hp)

theorem PC31_CLUSTER_SUM_EXCHANGE {C E : Type*} [DecidableEq C] [DecidableEq E]
    (clusters : Finset C) (edges : Finset E) (a : C → ℝ)
    (incident : C → E → Prop) [DecidableRel incident] :
    (∑ K ∈ clusters, a K * ∑ e ∈ edges, (if incident K e then 1 else 0)) =
    ∑ e ∈ edges, ∑ K ∈ clusters, (if incident K e then a K else 0) := by
  calc
    _ = ∑ K ∈ clusters, ∑ e ∈ edges, a K * (if incident K e then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro K hK
      rw [Finset.mul_sum]
    _ = ∑ e ∈ edges, ∑ K ∈ clusters, a K * (if incident K e then 1 else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro K hK
      by_cases h : incident K e <;> simp [h]

theorem PC31_CLUSTER_PARTITION_INDICATOR {C : Type*} [DecidableEq C]
    (clusters : Finset C) (K₀ : C) (hK : K₀ ∈ clusters)
    (P : C → Prop) [DecidablePred P] :
    (∑ K ∈ clusters, (if K = K₀ ∧ P K then (1 : ℝ) else 0)) =
      (if P K₀ then 1 else 0) := by
  classical
  calc
    _ = (if K₀ = K₀ ∧ P K₀ then (1 : ℝ) else 0) := by
      apply Finset.sum_eq_single K₀
      · intro K hmem hne
        simp [hne]
      · intro hn
        exact (hn hK).elim
    _ = _ := by simp

theorem PC31_EXPECTATION_SUM {E I : Type*} [DecidableEq E]
    (S : Finset E) (J : Finset I) (f : I → Finset E → ℝ) (p : ℝ) :
    bernoulliExpectation S (fun A => ∑ i ∈ J, f i A) p =
      ∑ i ∈ J, bernoulliExpectation S (f i) p := by
  classical
  unfold bernoulliExpectation
  calc
    _ = ∑ A ∈ S.powerset, ∑ i ∈ J, f i A * p^A.card * (1-p)^(S.card-A.card) := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [Finset.sum_mul, Finset.sum_mul]
    _ = _ := Finset.sum_comm

theorem PC31_CLUSTER_MARGINAL {E C : Type*} [DecidableEq E] [DecidableEq C]
    (S : Finset E) (clusters : Finset C) (cluster : Finset E → C)
    (P : C → Prop) [DecidablePred P] (p : ℝ)
    (hcover : ∀ A ⊆ S, cluster A ∈ clusters) :
    (∑ K ∈ clusters, bernoulliExpectation S
      (fun A => if K = cluster A ∧ P K then 1 else 0) p) =
    bernoulliExpectation S (fun A => if P (cluster A) then 1 else 0) p := by
  rw [← PC31_EXPECTATION_SUM]
  apply PC31_EXPECTATION_CONGR
  intro A hA
  exact PC31_CLUSTER_PARTITION_INDICATOR clusters (cluster A) (hcover A hA) P
end IsingMatching

namespace IsingMatching

theorem PC31_BERNOULLI_LOCAL_FACTOR
    {E : Type*} [DecidableEq E] (S U V : Finset E)
    (hd : Disjoint U V) (hunion : U ∪ V = S)
    (f g : Finset E → ℝ) (p : ℝ)
    (hf : ∀ A ⊆ S, f A = f (A ∩ U))
    (hg : ∀ A ⊆ S, g A = g (A ∩ V)) :
    bernoulliExpectation S (fun A => f A * g A) p =
      bernoulliExpectation U f p * bernoulliExpectation V g p := by
  calc
    _ = bernoulliExpectation S
        (fun A => f (A ∩ U) * g (A ∩ V)) p := by
      apply PC31_EXPECTATION_CONGR
      intro A hA
      rw [← hf A hA, ← hg A hA]
    _ = _ := by
      rw [← hunion]
      exact PC31_BERNOULLI_FACTORIZATION U V hd f g p

end IsingMatching

namespace IsingMatching

theorem PC31_CLUSTER_EVENT_FACTOR (R : ℕ)
    (K : Set (BondVertex R)) (x y : BondVertex R) (p : ℝ) :
    bernoulliExpectation (bondEdges R)
      (fun A => pc31ClusterIndicator R K A *
        pc31RestrictedConnection R K x y A) p =
    bernoulliExpectation (bondEdges R \ pc31InternalEdges R K)
      (pc31ClusterIndicator R K) p *
    bernoulliExpectation (pc31InternalEdges R K)
      (pc31RestrictedConnection R K x y) p := by
  classical
  obtain ⟨hd, hu⟩ := PC31_INTERNAL_EXTERNAL_PARTITION R K
  apply PC31_BERNOULLI_LOCAL_FACTOR
  · exact hd.symm
  · rw [Finset.union_comm]
    exact hu
  · exact fun A hA => PC31_CLUSTER_INDICATOR_LOCAL R K A hA
  · exact fun A _ => PC31_RESTRICTED_CONNECTION_LOCAL R K x y A

end IsingMatching

namespace IsingMatching

theorem PC31_CLUSTER_FULL_MARGINAL (R : ℕ)
    (K : Set (BondVertex R)) (p : ℝ) :
    bernoulliExpectation (bondEdges R) (pc31ClusterIndicator R K) p =
    bernoulliExpectation (bondEdges R \ pc31InternalEdges R K)
      (pc31ClusterIndicator R K) p := by
  classical
  obtain ⟨hd, hu⟩ := PC31_INTERNAL_EXTERNAL_PARTITION R K
  have hh := PC31_BERNOULLI_LOCAL_FACTOR
    (bondEdges R) (bondEdges R \ pc31InternalEdges R K)
    (pc31InternalEdges R K) hd.symm
    (by rw [Finset.union_comm]; exact hu)
    (pc31ClusterIndicator R K) (fun _ => 1) p
    (fun A hA => PC31_CLUSTER_INDICATOR_LOCAL R K A hA)
    (fun _ _ => rfl)
  simpa only [mul_one, PC31_EXPECTATION_ONE] using hh

theorem PC31_CLUSTER_EVENT_FACTOR_FULL (R : ℕ)
    (K : Set (BondVertex R)) (x y : BondVertex R) (p : ℝ) :
    bernoulliExpectation (bondEdges R)
      (fun A => pc31ClusterIndicator R K A *
        pc31RestrictedConnection R K x y A) p =
    bernoulliExpectation (bondEdges R) (pc31ClusterIndicator R K) p *
    bernoulliExpectation (pc31InternalEdges R K)
      (pc31RestrictedConnection R K x y) p := by
  rw [PC31_CLUSTER_EVENT_FACTOR, ← PC31_CLUSTER_FULL_MARGINAL]

end IsingMatching

namespace IsingMatching

open scoped BigOperators

theorem PC31_EXPECTED_CROSSING_DOMINATION (R : ℕ)
    (J : Finset (Set (BondVertex R))) (x y : BondVertex R)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hJ : ∀ K ∈ J, IsingCriticality.boxCenter 3 R ∈ K ∧ x ∈ K ∧ y ∉ K) :
    (∑ K ∈ J, bernoulliExpectation (bondEdges R) (pc31ClusterIndicator R K) p *
      bernoulliExpectation (pc31InternalEdges R K)
        (pc31RestrictedConnection R K (IsingCriticality.boxCenter 3 R) x) p)
      ≤ bernoulliExpectation (bondEdges R)
        (fun A => bondEdgeDifference R A (x,y)) p := by
  classical
  calc
    _ = ∑ K ∈ J, bernoulliExpectation (bondEdges R)
        (fun A => pc31ClusterIndicator R K A *
          pc31RestrictedConnection R K (IsingCriticality.boxCenter 3 R) x A) p := by
      apply Finset.sum_congr rfl
      intro K hK
      exact (PC31_CLUSTER_EVENT_FACTOR_FULL R K (IsingCriticality.boxCenter 3 R) x p).symm
    _ = bernoulliExpectation (bondEdges R)
        (fun A => ∑ K ∈ J, pc31ClusterIndicator R K A *
          pc31RestrictedConnection R K (IsingCriticality.boxCenter 3 R) x A) p :=
      (PC31_EXPECTATION_SUM _ _ _ _).symm
    _ ≤ _ := BERNOULLI_EXPECTATION_MONO _ _ _ p hp
      (fun A _ => PC31_CROSSING_SUM_DOMINATION R A J x y hJ)

end IsingMatching

namespace IsingMatching
open scoped BigOperators

theorem PC31_COMBINED_EVENT_FACTOR (R : ℕ)
    (K : Set (BondVertex R)) (x y : BondVertex R) (p : ℝ) :
    bernoulliExpectation (bondEdges R)
      (fun A => pc31ClusterIndicator R K A * pc31CrossingConnection R K x y A) p =
    bernoulliExpectation (bondEdges R) (pc31ClusterIndicator R K) p *
    bernoulliExpectation (pc31InternalEdges R K) (pc31CrossingConnection R K x y) p := by
  classical
  obtain ⟨hd, hu⟩ := PC31_INTERNAL_EXTERNAL_PARTITION R K
  rw [PC31_CLUSTER_FULL_MARGINAL]
  apply PC31_BERNOULLI_LOCAL_FACTOR
  · exact hd.symm
  · rw [Finset.union_comm]
    exact hu
  · exact fun A hA => PC31_CLUSTER_INDICATOR_LOCAL R K A hA
  · exact fun A _ => PC31_COMBINED_CROSSING_LOCAL R K x y A

theorem PC31_EXPECTED_COMBINED_DOMINATION (R : ℕ)
    (J : Finset (Set (BondVertex R))) (x y : BondVertex R)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hJ : ∀ K ∈ J, IsingCriticality.boxCenter 3 R ∈ K) :
    (∑ K ∈ J, bernoulliExpectation (bondEdges R) (pc31ClusterIndicator R K) p *
      bernoulliExpectation (pc31InternalEdges R K) (pc31CrossingConnection R K x y) p)
      ≤ bernoulliExpectation (bondEdges R) (fun A => bondEdgeDifference R A (x,y)) p := by
  classical
  calc
    _ = ∑ K ∈ J, bernoulliExpectation (bondEdges R)
        (fun A => pc31ClusterIndicator R K A * pc31CrossingConnection R K x y A) p := by
      apply Finset.sum_congr rfl
      intro K _
      exact (PC31_COMBINED_EVENT_FACTOR R K x y p).symm
    _ = bernoulliExpectation (bondEdges R)
        (fun A => ∑ K ∈ J, pc31ClusterIndicator R K A * pc31CrossingConnection R K x y A) p :=
      (PC31_EXPECTATION_SUM _ _ _ _).symm
    _ ≤ _ := BERNOULLI_EXPECTATION_MONO _ _ _ p hp
      (fun A _ => PC31_COMBINED_CROSSING_SUM_DOMINATION R A J x y hJ)

end IsingMatching

namespace IsingMatching
open scoped BigOperators

noncomputable def pc31FiniteFlux (R : ℕ)
    (K : Set (BondVertex R)) (p : ℝ) : ℝ :=
  p * ∑ e ∈ bondEdges R,
    bernoulliExpectation (pc31InternalEdges R K)
      (pc31CrossingConnection R K e.1 e.2) p

theorem PC31_FINITE_FLUX_AGGREGATION (R : ℕ)
    (J : Finset (Set (BondVertex R))) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1)
    (hJ : ∀ K ∈ J, IsingCriticality.boxCenter 3 R ∈ K) :
    (∑ K ∈ J, bernoulliExpectation (bondEdges R)
      (pc31ClusterIndicator R K) p * pc31FiniteFlux R K p)
      ≤ p * ∑ e ∈ bondEdges R,
        bernoulliExpectation (bondEdges R) (fun A => bondEdgeDifference R A e) p := by
  classical
  calc
    _ = p * ∑ K ∈ J, ∑ e ∈ bondEdges R,
        bernoulliExpectation (bondEdges R) (pc31ClusterIndicator R K) p *
        bernoulliExpectation (pc31InternalEdges R K)
          (pc31CrossingConnection R K e.1 e.2) p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K _
      unfold pc31FiniteFlux
      rw [← Finset.mul_sum]
      ring
    _ = p * ∑ e ∈ bondEdges R, ∑ K ∈ J,
        bernoulliExpectation (bondEdges R) (pc31ClusterIndicator R K) p *
        bernoulliExpectation (pc31InternalEdges R K)
          (pc31CrossingConnection R K e.1 e.2) p := by
      rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun e _ =>
        PC31_EXPECTED_COMBINED_DOMINATION R J e.1 e.2 p hp hJ)) hp.1

end IsingMatching
