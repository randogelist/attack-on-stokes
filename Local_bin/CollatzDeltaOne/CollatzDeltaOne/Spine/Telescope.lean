import CollatzDeltaOne.Spine.Inverse

/-!
The signed discrepancy at n is the sum of the reciprocal weights of its
immediate shortcut predecessors minus 1/n. A finite tree and a finite
initial interval are compared before any limiting operation.
-/

namespace CollatzDeltaOne.Inverse

open CollatzAP Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable def d (n : ℕ) : ℝ :=
  (if n % 3 = 2 then 3 / (2 * (n : ℝ) - 1) else 0) - 1 / (2 * (n : ℝ))

noncomputable def hits (b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 b).filter (CollatzDensity.Predecessor 1)

noncomputable def signed (b : ℕ) : ℝ := ∑ n ∈ hits b, d n

def treePrefix : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 => layer t ∪ treePrefix t

def UniformTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b : ℕ, B ≤ b → ∀ t : ℕ,
    |∑ n ∈ (treePrefix t).filter (fun n => b < n), d n| < ε

def children (y : ℕ) : Finset ℕ :=
  if y % 3 = 2 then {(2 * y - 1) / 3, 2 * y} else {2 * y}

theorem mem_children_iff (y n : ℕ) : n ∈ children y ↔ H n = y := by
  unfold children H
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega

theorem layer_succ (t : ℕ) :
    layer (t + 1) = (layer t).biUnion children := by
  ext n
  rw [mem_layer_iff, orbit_succ_first, Finset.mem_biUnion]
  constructor
  · intro hn
    exact ⟨H n, (mem_layer_iff _ _).mpr hn, (mem_children_iff _ _).mpr rfl⟩
  · rintro ⟨y, hy, hn⟩
    rw [(mem_children_iff _ _).mp hn]
    exact (mem_layer_iff _ _).mp hy

theorem children_reciprocal (y : ℕ) :
    (∑ n ∈ children y, (n : ℝ)⁻¹) = (y : ℝ)⁻¹ + d y := by
  have he : (((2 * y : ℕ) : ℝ))⁻¹ = (y : ℝ)⁻¹ / 2 := by
    push_cast
    rw [mul_inv_rev, div_eq_mul_inv]
  have he' : 1 / (2 * (y : ℝ)) = (y : ℝ)⁻¹ / 2 := by
    rw [one_div, mul_inv_rev, div_eq_mul_inv]
  by_cases h : y % 3 = 2
  · have hne : (2 * y - 1) / 3 ∉ ({2 * y} : Finset ℕ) := by
      rw [Finset.mem_singleton]
      omega
    have hc : 3 * ((2 * y - 1) / 3) + 1 = 2 * y := by omega
    have hc' : 3 * (↑((2 * y - 1) / 3 : ℕ) : ℝ) + 1 = 2 * (y : ℝ) := by
      exact_mod_cast hc
    have ho : 3 / (2 * (y : ℝ) - 1) = (↑((2 * y - 1) / 3 : ℕ) : ℝ)⁻¹ := by
      have hq : (↑((2 * y - 1) / 3 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show (2 * y - 1) / 3 ≠ 0 by omega)
      rw [show 2 * (y : ℝ) - 1 = 3 * (↑((2 * y - 1) / 3 : ℕ) : ℝ) by linarith]
      apply (div_eq_iff (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) hq)).mpr
      rw [mul_comm _ (3 * _), mul_assoc, mul_inv_cancel₀ hq, mul_one]
    rw [children, if_pos h, Finset.sum_insert hne, Finset.sum_singleton, he,
      d, if_pos h, he', ho]
    ring
  · rw [children, if_neg h, Finset.sum_singleton, he, d, if_neg h, he']
    ring

theorem mass_step (t : ℕ) :
    mass (t + 1) = mass t + ∑ n ∈ layer t, d n := by
  have hdis : Set.PairwiseDisjoint (↑(layer t) : Set ℕ) children := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro n hx hy
    exact hxy (((mem_children_iff _ _).mp hx).symm.trans ((mem_children_iff _ _).mp hy))
  unfold mass
  rw [layer_succ, Finset.sum_biUnion hdis]
  simp only [children_reciprocal, Finset.sum_add_distrib]

theorem mem_prefix_iff (t n : ℕ) : n ∈ treePrefix t ↔ ∃ j < t, n ∈ layer j := by
  induction t with
  | zero => simp [treePrefix]
  | succ t ih =>
    rw [treePrefix, Finset.mem_union, ih]
    constructor
    · rintro (hn | ⟨j, hj, hn⟩)
      · exact ⟨t, by omega, hn⟩
      · exact ⟨j, by omega, hn⟩
    · rintro ⟨j, hj, hn⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact Or.inr ⟨j, h, hn⟩
      · exact Or.inl hn

theorem prefix_gt_two {n t : ℕ} (h : n ∈ treePrefix t) : 2 < n := by
  obtain ⟨j, _, hj⟩ := (mem_prefix_iff _ _).mp h
  have hp := layer_positive hj
  have ha := (mem_layer_iff _ _).mp hj
  by_contra hn
  have hor : n = 1 ∨ n = 2 := by omega
  rcases hor with rfl | rfl
  · rcases orbit_one_cycle j with h1 | h2 <;> omega
  · have h12 := orbit_one_cycle (j + 1)
    rw [orbit_succ_first, show H 1 = 2 by decide] at h12
    omega

theorem telescope (t : ℕ) : mass t = 1 / 4 + ∑ n ∈ treePrefix t, d n := by
  induction t with
  | zero =>
    have hz : layer 0 = {4} := by ext n; simp [mem_layer_iff]
    norm_num [mass, hz, treePrefix]
  | succ t ih =>
    have hd : Disjoint (layer t) (treePrefix t) := by
      apply Finset.disjoint_left.mpr
      intro n hn hp
      obtain ⟨j, hj, hn'⟩ := (mem_prefix_iff _ _).mp hp
      exact (Finset.disjoint_left.mp (layer_disjoint hj)) hn' hn
    rw [mass_step, ih, treePrefix, Finset.sum_union hd]
    ring

/-- All hits below a fixed cutoff eventually occur in the finite tree,
    apart from the two cycle vertices. -/
theorem hits_decomposition (b : ℕ) (hb : 2 ≤ b) :
    ∃ T : ℕ, ∀ t ≥ T,
      hits b = insert 1 (insert 2 ((treePrefix t).filter (fun n => n ≤ b))) := by
  classical
  have ha : ∀ n : ℕ, ∃ T : ℕ, ∀ t ≥ T, CollatzDensity.Predecessor 1 n →
      n = 1 ∨ n = 2 ∨ n ∈ treePrefix t := by
    intro n
    by_cases hn : CollatzDensity.Predecessor 1 n
    · rcases (mem_success_iff n).mp hn with h | h | ⟨j, hj⟩
      · exact ⟨0, fun _ _ _ => Or.inl h⟩
      · exact ⟨0, fun _ _ _ => Or.inr (Or.inl h)⟩
      · exact ⟨j+1, fun t ht _ => Or.inr (Or.inr
          ((mem_prefix_iff t n).mpr ⟨j, by omega, hj⟩))⟩
    · exact ⟨0, fun _ _ hn' => (hn hn').elim⟩
  choose T hT using ha
  refine ⟨(Finset.Icc 1 b).sup T, ?_⟩
  intro t ht
  ext n
  simp only [hits, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hn, hs⟩
    have hnt : T n ≤ t := (Finset.le_sup (f := T) hn).trans ht
    rcases hT n t hnt hs with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, (Finset.mem_Icc.mp hn).2⟩)
  · rintro (rfl | rfl | ⟨h, hnb⟩)
    · exact ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩,
        (mem_success_iff 1).mpr (Or.inl rfl)⟩
    · exact ⟨Finset.mem_Icc.mpr ⟨by decide, hb⟩,
        (mem_success_iff 2).mpr (Or.inr (Or.inl rfl))⟩
    · obtain ⟨j, _, hj⟩ := (mem_prefix_iff _ _).mp h
      have hp := layer_positive hj
      exact ⟨Finset.mem_Icc.mpr ⟨hp, hnb⟩, (mem_success_iff n).mpr
        (Or.inr (Or.inr ⟨j, hj⟩))⟩

theorem mass_split (b : ℕ) (hb : 2 ≤ b) :
    ∃ T : ℕ, ∀ t ≥ T,
      mass t = signed b + ∑ n ∈ (treePrefix t).filter (fun n => b < n), d n := by
  obtain ⟨T, hT⟩ := hits_decomposition b hb
  refine ⟨T, ?_⟩
  intro t ht
  let lo := (treePrefix t).filter (fun n => n ≤ b)
  let hi := (treePrefix t).filter (fun n => b < n)
  have he : treePrefix t = lo ∪ hi := by
    ext n
    simp only [lo, hi, Finset.mem_union, Finset.mem_filter]
    by_cases hn : n ≤ b
    · simp [hn, not_lt.mpr hn]
    · simp [hn, lt_of_not_ge hn]
  have hd : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    simp only [lo, hi, Finset.mem_filter] at hn hn'
    exact (not_lt_of_ge hn.2) hn'.2
  have hnot : ∀ n ∈ lo, 2 < n := by
    intro n hn
    simp only [lo, Finset.mem_filter] at hn
    exact prefix_gt_two hn.1
  have h1 : 1 ∉ insert 2 lo := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · omega
    · exact (by decide : ¬ (2 < (1 : ℕ))) (hnot _ h)
  have h2 : 2 ∉ lo := fun hn => (lt_irrefl _) (hnot _ hn)
  have hs : signed b = 1 / 4 + ∑ n ∈ lo, d n := by
    rw [signed, hT t ht, Finset.sum_insert h1, Finset.sum_insert h2]
    have hc : d 1 + d 2 = 1 / 4 := by norm_num [d]
    rw [← add_assoc, hc]
  have hsum : (∑ n ∈ treePrefix t, d n) =
      (∑ n ∈ lo, d n) + ∑ n ∈ hi, d n := by
    rw [he, Finset.sum_union hd]
  rw [telescope, hsum, hs, add_assoc]

/-- Passing between the layer and size truncations needs a tail bound
    uniform in the depth. Pointwise convergence alone would not suffice. -/
theorem mass_of_signed {A : ℝ} (hA : Tendsto signed atTop (𝓝 A))
    (h : UniformTail) : Tendsto mass atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B, hB⟩ := h (ε/2) (by positivity)
  obtain ⟨b, hb, h2, hA'⟩ := ((eventually_ge_atTop B).and
    ((eventually_ge_atTop (2 : ℕ)).and
      ((Metric.tendsto_nhds.mp hA) (ε/2) (by positivity)))).exists
  obtain ⟨T, hT⟩ := mass_split b h2
  filter_upwards [eventually_ge_atTop T] with t ht
  have he : dist (mass t) (signed b) < ε/2 := by
    rw [Real.dist_eq, hT t ht, add_sub_cancel_left]
    exact hB b hb t
  exact lt_of_le_of_lt (dist_triangle (mass t) (signed b) A)
    ((add_lt_add he hA').trans_eq (add_halves ε))

/-- At any two large size cutoffs one can use the same sufficiently
    deep finite tree, so uniformity in depth proves convergence as well. -/
theorem common_limit (h : UniformTail) :
    ∃ A : ℝ, Tendsto signed atTop (𝓝 A) ∧ Tendsto mass atTop (𝓝 A) := by
  have hc : CauchySeq signed := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨B,hB⟩ := h (ε/2) (half_pos hε)
    refine ⟨max B 2, ?_⟩
    intro b hb c hc
    obtain ⟨Tb,hTb⟩ := mass_split b ((le_max_right B 2).trans hb)
    obtain ⟨Tc,hTc⟩ := mass_split c ((le_max_right B 2).trans hc)
    let t := max Tb Tc
    have hb' : dist (signed b) (mass t) < ε/2 := by
      rw [dist_comm, Real.dist_eq, hTb t (le_max_left _ _), add_sub_cancel_left]
      exact hB b ((le_max_left B 2).trans hb) t
    have hc' : dist (mass t) (signed c) < ε/2 := by
      rw [Real.dist_eq, hTc t (le_max_right _ _), add_sub_cancel_left]
      exact hB c ((le_max_left B 2).trans hc) t
    exact lt_of_le_of_lt (dist_triangle (signed b) (mass t) (signed c))
      ((add_lt_add hb' hc').trans_eq (add_halves ε))
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨A,hA,mass_of_signed hA h⟩

end CollatzDeltaOne.Inverse
