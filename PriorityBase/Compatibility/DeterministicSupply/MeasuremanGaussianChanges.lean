import MeasuremanGaussianSeries
import MeasuremanGaussian

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Measureman

private theorem measurable_update_coordinate (i : ℕ) :
    Measurable (fun p : ℝ × (ℕ → ℝ) => Function.update p.2 i p.1) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · subst j; simpa using (measurable_fst : Measurable (Prod.fst : ℝ × (ℕ → ℝ) → ℝ))
  · simpa [Function.update_of_ne h, Function.comp_def] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × (ℕ → ℝ) → (ℕ → ℝ)))

private theorem update_normal_product (v : ℕ → ℝ≥0) (i : ℕ) (w : ℝ≥0) :
    ((gaussianReal 0 w).prod (Measure.infinitePi (fun j => gaussianReal 0 (v j)))).map
        (fun p : ℝ × (ℕ → ℝ) => Function.update p.2 i p.1) =
      Measure.infinitePi (fun j => gaussianReal 0 (Function.update v i w j)) := by
  let update (p : ℝ × (ℕ → ℝ)) := Function.update p.2 i p.1
  have hm : Measurable update := measurable_update_coordinate i
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun j _ => ht j))]
  change ((gaussianReal 0 w).prod (Measure.infinitePi (fun j => gaussianReal 0 (v j)))) (update ⁻¹' Set.pi (s : Set ℕ) t) = _
  have he : update ⁻¹' (Set.pi (s : Set ℕ) t) =
      (if i ∈ s then t i else Set.univ) ×ˢ Set.pi (↑(s.erase i) : Set ℕ) t := by
    ext p
    change (∀ j ∈ s, Function.update p.2 i p.1 j ∈ t j) ↔ _
    by_cases hi : i ∈ s
    · simp only [hi, if_true, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h
        exact ⟨by simpa using h i hi, fun j hj => by simpa [Function.update_of_ne hj.1] using h j hj.2⟩
      · rintro ⟨hp, hrest⟩ j hj
        by_cases hji : j = i
        · subst j; simpa using hp
        · simpa [Function.update_of_ne hji] using hrest j ⟨hji, hj⟩
    · simp only [hi, if_false, Set.mem_prod, Set.mem_univ, true_and, Set.mem_pi, Finset.mem_coe,
        Finset.mem_erase]
      constructor
      · intro h j hj
        simpa [Function.update_of_ne hj.1] using h j hj.2
      · intro h j hj
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simpa [Function.update_of_ne hji] using h j ⟨hji,hj⟩
  rw [he, Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht j)]
  by_cases hi : i ∈ s
  · rw [if_pos hi, ← Finset.mul_prod_erase s (fun j => gaussianReal 0 (Function.update v i w j) (t j)) hi]
    simp only [Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · rw [if_neg hi, measure_univ, one_mul, Finset.erase_eq_of_notMem hi]
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

/-- Replacing finitely many strictly positive coordinate variances in the
countable Gaussian product preserves all null sets. -/
theorem finite_normal_product_change (s : Finset ℕ) (v w : ℕ → ℝ≥0)
    (hv : ∀ j, v j ≠ 0) (hw : ∀ j, w j ≠ 0) (he : ∀ j ∉ s, v j = w j) :
    Measure.infinitePi (fun j => gaussianReal 0 (v j)) ≪ Measure.infinitePi (fun j => gaussianReal 0 (w j)) := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have : v = w := funext fun j => he j (Finset.notMem_empty j)
    rw [this]
  | @insert i s hi ih =>
    let u := Function.update v i (w i)
    have hu (j : ℕ) : u j ≠ 0 := by
      by_cases hj : j = i
      · subst j; simpa [u] using hw i
      · simpa [u, Function.update_of_ne hj] using hv j
    have hut (j : ℕ) (hj : j ∉ s) : u j = w j := by
      by_cases h : j = i
      · simp [u, h]
      · simpa [u, Function.update_of_ne h] using he j (by simp [h, hj])
    apply Measure.AbsolutelyContinuous.trans _ (ih u hu hut)
    let tail := Measure.infinitePi (fun j => gaussianReal 0 (v j))
    let insertCoord (p : ℝ × (ℕ → ℝ)) := Function.update p.2 i p.1
    have hm : Measurable insertCoord := measurable_update_coordinate i
    have hh := (gaussianCoordinateChange tail hm (hv i) (hw i)).1
    change ((gaussianReal 0 (v i)).prod tail).map insertCoord ≪
        ((gaussianReal 0 (w i)).prod tail).map insertCoord at hh
    simpa only [insertCoord, tail, update_normal_product, Function.update_eq_self, u] using hh

/-- Scaling finitely many independent standard coordinates by strictly positive
numbers yields an equivalent law after any measurable synthesis map. -/
theorem finite_rescaled_synthesis_equivalent {X : Type*} [MeasurableSpace X]
    (S : (ℕ → ℝ) → X) (hS : Measurable S) (s : Finset ℕ) (r : ℕ → ℝ)
    (hr : ∀ j, 0 < r j) (hone : ∀ j ∉ s, r j = 1) :
    let μ := standardCoordinateLaw.map (fun ω => S (fun j => r j * ω j))
    μ ≪ standardCoordinateLaw.map S ∧ standardCoordinateLaw.map S ≪ μ := by
  let scale (ω : ℕ → ℝ) (j : ℕ) := r j * ω j
  let v (j : ℕ) : ℝ≥0 := ⟨(r j)^2, sq_nonneg _⟩
  have hm : Measurable scale := measurable_pi_lambda _ fun j => measurable_const.mul (measurable_pi_apply j)
  have he : standardCoordinateLaw.map scale = Measure.infinitePi (fun j => gaussianReal 0 (v j)) := by
    unfold standardCoordinateLaw scale
    rw [Measure.infinitePi_map_pi _ (f := fun j x => r j * x) (fun _ => by fun_prop)]
    simp only [gaussianReal_map_const_mul, mul_zero, mul_one, v]
    rfl
  have hv (j : ℕ) : v j ≠ 0 := by
    apply ne_of_gt
    exact (show 0 < (r j)^2 from sq_pos_of_pos (hr j))
  have h1 (j : ℕ) (hj : j ∉ s) : v j = 1 := by
    apply Subtype.ext
    change (r j)^2 = (1 : ℝ)
    rw [hone j hj, one_pow]
  have hpush {P Q : Measure (ℕ → ℝ)} (h : P ≪ Q) : P.map S ≪ Q.map S :=
    Measure.AbsolutelyContinuous.mk fun U hU hnull => by
      rw [Measure.map_apply hS hU] at hnull ⊢
      exact h hnull
  change standardCoordinateLaw.map (S ∘ scale) ≪ standardCoordinateLaw.map S ∧
    standardCoordinateLaw.map S ≪ standardCoordinateLaw.map (S ∘ scale)
  rw [← Measure.map_map hS hm, he]
  exact ⟨hpush (finite_normal_product_change s v (fun _ => 1) hv (by simp) h1),
    hpush (finite_normal_product_change s (fun _ => 1) v (by simp) hv (fun j hj => (h1 j hj).symm))⟩


/-- Keep one coordinate at the chosen scale, shrink the rest of the prefix
and preserve every variance beyond the finite set of changed coordinates. -/
noncomputable def packetCoordinateScale (k : ℕ) (τ : ℝ) (n j : ℕ) : ℝ :=
  if j = k then τ else if j < n then 1 / ((n : ℝ)+1) else 1

private theorem abs_packetCoordinateScale_le (k : ℕ) (τ : ℝ) (n j : ℕ) :
    |packetCoordinateScale k τ n j| ≤ max |τ| 1 := by
  unfold packetCoordinateScale
  split_ifs
  · exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  · simp

private theorem prefix_change_identity {X : Type*} [AddCommGroup X] [Module ℝ X]
    (z : ℕ → X) (k n m : ℕ) (τ : ℝ) (hk : k < n) (hn : n ≤ m) :
    ∑ j ∈ Finset.range m, packetCoordinateScale k τ n j • z j =
      (∑ j ∈ Finset.range m, z j) + (1/((n:ℝ)+1)-1) • (∑ j ∈ Finset.range n, z j) +
      (τ-1/((n:ℝ)+1)) • z k := by
  let δ : ℝ := 1/((n:ℝ)+1)
  have he (j : ℕ) : packetCoordinateScale k τ n j • z j = z j +
      (δ-1) • (if j < n then z j else 0) + (if j = k then (τ-δ) • z k else 0) := by
    by_cases hj : j = k
    · subst j
      simp only [packetCoordinateScale, if_true, hk]
      rw [sub_smul, sub_smul, one_smul]
      abel
    · by_cases h : j < n
      · simp [packetCoordinateScale, hj, h, δ, sub_smul]
      · simp [packetCoordinateScale, hj, h]
  have hfilter : (Finset.range m).filter (· < n) = Finset.range n := by ext; simp; omega
  simp_rw [he, Finset.sum_add_distrib]
  rw [← Finset.smul_sum, ← Finset.sum_filter, hfilter, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (hk.trans_le hn), δ]

theorem tendsto_packetCoordinate_synthesis {X : Type*} [TopologicalSpace X] [T2Space X]
    [AddCommGroup X] [IsTopologicalAddGroup X] [Module ℝ X] [ContinuousSMul ℝ X]
    (v : ℕ → X) (b : ℕ → ℝ) (S : (ℕ → ℝ) → X)
    (hs : ∀ ω ∈ summableCoordinates, Tendsto (fun m => ∑ j ∈ Finset.range m,
      (b j * ω j) • v j) atTop (𝓝 (S ω))) (k : ℕ) (τ : ℝ)
    (ω : ℕ → ℝ) (hω : ω ∈ summableCoordinates) :
    Tendsto (fun n => S (fun j => packetCoordinateScale k τ n j * ω j)) atTop
      (𝓝 ((τ * (b k * ω k)) • v k)) := by
  let δ (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let z (j : ℕ) := (b j * ω j) • v j
  let A (m : ℕ) := ∑ j ∈ Finset.range m, z j
  have ha : Tendsto A atTop (𝓝 (S ω)) := hs ω hω
  have he (n : ℕ) (hk : k < n) :
      S (fun j => packetCoordinateScale k τ n j * ω j) =
        S ω + (δ n - 1) • A n + (τ - δ n) • z k := by
    have ht := hs _ (summableCoordinates_mul (abs_packetCoordinateScale_le k τ n) hω)
    apply tendsto_nhds_unique ht
    have hlim := (ha.add_const ((δ n-1) • A n)).add_const ((τ-δ n) • z k)
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [← prefix_change_identity z k n m τ hk hm]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [z]
    rw [smul_smul]
    congr 1
    ring
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ((tendsto_const_nhds (x := S ω)).add ((hd.sub_const 1).smul ha)).add
    (((tendsto_const_nhds (x := τ)).sub hd).smul (tendsto_const_nhds (x := z k)))
  simp only [zero_sub, neg_one_smul, add_neg_cancel, sub_zero, zero_add] at ht
  apply (show Tendsto _ _ (𝓝 ((τ * (b k * ω k)) • v k)) from by simpa [z, smul_smul] using ht).congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  simpa only [z, smul_smul] using (he n hn).symm

/-- For an open target, every strict lower bound on its one-coordinate
Gaussian probability is attained by an equivalent finite variance change. -/
theorem exists_equivalent_gaussian_above_packet_probability
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [AddCommGroup X] [IsTopologicalAddGroup X] [Module ℝ X] [ContinuousSMul ℝ X]
    (v : ℕ → X) (b : ℕ → ℝ) (S : (ℕ → ℝ) → X) (hS : Measurable S)
    (hs : ∀ ω ∈ summableCoordinates, Tendsto (fun m => ∑ j ∈ Finset.range m,
      (b j * ω j) • v j) atTop (𝓝 (S ω))) (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {U : Set X} (hU : IsOpen U) {q : ℝ≥0∞}
    (hq : q < gaussianReal 0 1 ((fun t : ℝ => (τ * (b k * t)) • v k) ⁻¹' U)) :
    ∃ (s : Finset ℕ) (r : ℕ → ℝ), (∀ j, 0 < r j) ∧ (∀ j ∉ s, r j = 1) ∧
      let μ := standardCoordinateLaw.map (fun ω => S (fun j => r j * ω j))
      IsGaussian μ ∧ (∀ L : X →L[ℝ] ℝ, ∃ V, μ.map L = gaussianReal 0 V) ∧
        μ ≪ standardCoordinateLaw.map S ∧ standardCoordinateLaw.map S ≪ μ ∧ q < μ U := by
  let Y (n : ℕ) (ω : ℕ → ℝ) := S (fun j => packetCoordinateScale k τ n j * ω j)
  let Z (ω : ℕ → ℝ) := (τ * (b k * ω k)) • v k
  have hm (n) : Measurable (Y n) := hS.comp (measurable_pi_lambda _ fun j => measurable_const.mul (measurable_pi_apply j))
  have hz : Measurable Z := by
    have hc : Continuous (fun t : ℝ => (τ * (b k * t)) • v k) := by fun_prop
    exact hc.measurable.comp (measurable_pi_apply k)
  have he : (standardCoordinateLaw.map Z) U =
      gaussianReal 0 1 ((fun t : ℝ => (τ * (b k * t)) • v k) ⁻¹' U) := by
    rw [Measure.map_apply hz hU.measurableSet]
    let f (t : ℝ) := (τ * (b k * t)) • v k
    have hc : Continuous f := by dsimp [f]; fun_prop
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) k).measure_preimage
      (hc.measurable hU.measurableSet).nullMeasurableSet)
  have ht := tendstoInDistribution_of_ae_tendsto
    (fun n => (hm n).aemeasurable) hz.aemeasurable (ae_summableCoordinates.mono
      (tendsto_packetCoordinate_synthesis v b S hs k τ))
  have hprob := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht.tendsto hU
  change (standardCoordinateLaw.map Z) U ≤ atTop.liminf (fun n => (standardCoordinateLaw.map (Y n)) U) at hprob
  obtain ⟨n, hn⟩ := (eventually_lt_of_lt_liminf ((he ▸ hq).trans_le hprob)).exists
  let r := packetCoordinateScale k τ n
  have hpos (j : ℕ) : 0 < r j := by dsimp [r, packetCoordinateScale]; split_ifs <;> positivity
  have hone (j : ℕ) (hj : j ∉ insert k (Finset.range n)) : r j = 1 := by
    simp only [Finset.mem_insert, Finset.mem_range, not_or] at hj
    simp [r, packetCoordinateScale, hj.1, hj.2]
  obtain ⟨hac, hca⟩ := finite_rescaled_synthesis_equivalent S hS _ r hpos hone
  obtain ⟨hg, hproj⟩ := gaussian_rescaled_synthesis_law v b S hS hs r (abs_packetCoordinateScale_le k τ n)
  exact ⟨_, r, hpos, hone, hg, fun L => (hproj L).imp (fun _ h => h.1), hac, hca, hn⟩

/-- Dense directions give full support to the fixed reference law. -/
theorem full_support_of_dense_synthesis
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [AddCommGroup X] [IsTopologicalAddGroup X] [Module ℝ X] [ContinuousSMul ℝ X]
    (v : ℕ → X) (hv : DenseRange v) (b : ℕ → ℝ) (hb : ∀ j, 0 < b j) (S : (ℕ → ℝ) → X) (hS : Measurable S)
    (hs : ∀ ω ∈ summableCoordinates, Tendsto (fun m => ∑ j ∈ Finset.range m,
      (b j * ω j) • v j) atTop (𝓝 (S ω))) :
    ∀ U : Set X, IsOpen U → U.Nonempty → 0 < (standardCoordinateLaw.map S) U := by
  intro U hU hne
  obtain ⟨k, hk⟩ := hv.exists_mem_open hU hne
  let f (t : ℝ) := (1 * (b k * t)) • v k
  have hc : Continuous f := by dsimp [f]; fun_prop
  have ht : (f ⁻¹' U).Nonempty := ⟨(b k)⁻¹, by simpa [f, (hb k).ne'] using hk⟩
  have hpos : 0 < gaussianReal 0 1 (f ⁻¹' U) := by
    apply pos_iff_ne_zero.mpr
    intro hn
    have hz := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) hn
    exact (hU.preimage hc).measure_pos volume ht |>.ne' hz
  obtain ⟨s,r,_,_,_,_,hac,_,hmass⟩ := exists_equivalent_gaussian_above_packet_probability
    v b S hS hs k (by norm_num : 0 < (1:ℝ)) hU hpos
  exact pos_iff_ne_zero.mpr fun hzero => hmass.ne' (hac hzero)

end Measureman

#print axioms Measureman.finite_normal_product_change
#print axioms Measureman.finite_rescaled_synthesis_equivalent
#print axioms Measureman.exists_equivalent_gaussian_above_packet_probability
#print axioms Measureman.full_support_of_dense_synthesis
