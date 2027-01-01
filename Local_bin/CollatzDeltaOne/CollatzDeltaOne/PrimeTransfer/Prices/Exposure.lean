import CollatzDeltaOne.PrimeTransfer.Prices.Endpoint

/-! A finite layer calculation for several simultaneous systems of source
weights. At a fixed rejection level only one of the source estimates
is needed. The index of that estimate may change with the level. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

abbrev Band := Fin 34

def edge (w : Band → ℝ) (i : Band) : ℝ :=
  ∑ j ∈ univ.filter (fun j => j ≤ i), w j

def rest (w b : Band → ℝ) (i : Band) : ℝ :=
  ∑ j ∈ univ.filter (fun j => i < j), b j * w j

/-- Length of the part of band i strictly above rejection level p. -/
def exposed (w : Band → ℝ) (p : ℝ) (i : Band) : ℝ :=
  min (w i) (max 0 (edge w i - p))

theorem exposed_nonneg {w : Band → ℝ} (hw : ∀ i, 0 ≤ w i) (p : ℝ) (i : Band) :
    0 ≤ exposed w p i := le_min (hw i) (le_max_left _ _)

theorem exposed_anti (w : Band → ℝ) {p q : ℝ} (h : p ≤ q) (i : Band) :
    exposed w q i ≤ exposed w p i :=
  min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_left h _))

private theorem edge_split (w : Band → ℝ) (i : Band) :
    edge w i = (∑ j ∈ univ.filter (fun j => j < i), w j) + w i := by
  have he : univ.filter (fun j => j ≤ i) = insert i (univ.filter (fun j => j < i)) := by
    ext j
    simp [le_iff_eq_or_lt]
  unfold edge
  rw [he, sum_insert (by simp), add_comm]

private theorem edge_suffix (w : Band → ℝ) (i : Band) :
    edge w i + rest w (fun _ => 1) i = ∑ j, w j := by
  unfold edge rest
  simpa only [one_mul, not_le] using
    (sum_filter_add_sum_filter_not univ (fun j => j ≤ i) w)

theorem exposed_top {w : Band → ℝ} (hw : ∀ i, 0 ≤ w i)
    {p : ℝ} (hp : ∑ i, w i ≤ p) (i : Band) : exposed w p i = 0 := by
  have he : edge w i ≤ p :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hw j)).trans hp
  unfold exposed
  rw [max_eq_left (sub_nonpos.mpr he), min_eq_right (hw i)]

theorem exposed_zero {w : Band → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Band) :
    exposed w 0 i = w i := by
  unfold exposed
  rw [sub_zero, edge_split]
  exact min_eq_left ((le_add_of_nonneg_left (sum_nonneg fun j _ => hw j)).trans
    (le_max_right _ _))

private theorem choose_band {w : Band → ℝ} (hw : ∀ i, 0 ≤ w i)
    {p : ℝ} (hp : 0 ≤ p) (ht : p ≤ ∑ j, w j) :
    ∃ i : Band, ∀ b : Band → ℝ,
      ∑ j, b j * exposed w p j = b i * (edge w i - p) + rest w b i := by
  let S := univ.filter (fun i => p ≤ edge w i)
  have he : edge w 33 = ∑ j, w j := by
    have hu : univ.filter (fun j : Band => j ≤ 33) = univ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, iff_true]
      change j.val ≤ 33
      have hj := j.isLt
      omega
    unfold edge
    rw [hu]
  have hS : S.Nonempty := ⟨33, mem_filter.mpr ⟨mem_univ _, ht.trans_eq he.symm⟩⟩
  let i := S.min' hS
  have hi : p ≤ edge w i := (mem_filter.mp (S.min'_mem hS)).2
  have hlt (j : Band) (hj : j < i) : edge w j < p := by
    by_contra! h
    exact (not_le_of_gt hj) (S.min'_le j (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hl : ∑ j ∈ univ.filter (fun j => j < i), w j ≤ p := by
    by_cases hz : i.val = 0
    · have h : univ.filter (fun j => j < i) = ∅ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        change ¬ j.val < i.val
        omega
      rwa [h, sum_empty]
    · let j : Band := ⟨i.val-1, by omega⟩
      have hj : j < i := by change i.val-1 < i.val; omega
      have h : univ.filter (fun a => a < i) = univ.filter (fun a => a ≤ j) := by
        ext a
        simp only [mem_filter, mem_univ, true_and]
        change a.val < i.val ↔ a.val ≤ i.val-1
        omega
      rw [h]
      exact (hlt j hj).le
  refine ⟨i, ?_⟩
  intro b
  calc
    _ = ∑ j : Band, ((if j = i then b i * (edge w i - p) else 0) +
        (if i < j then b j * w j else 0)) := by
      refine sum_congr rfl ?_
      intro j _
      rcases lt_trichotomy j i with hj | hj | hj
      · have hx : exposed w p j = 0 := by
          unfold exposed
          rw [max_eq_left (sub_nonpos.mpr (hlt j hj).le), min_eq_right (hw j)]
        simp [hx, hj.ne, not_lt.mpr hj.le]
      · subst j
        have hx : exposed w p i = edge w i - p := by
          unfold exposed
          rw [max_eq_right (sub_nonneg.mpr hi), min_eq_right]
          rw [edge_split]
          linarith only [hl]
        simp [hx]
      · have he' : edge w i ≤ ∑ a ∈ univ.filter (fun a => a < j), w a := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hw a)
          intro a ha
          exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp ha).2 hj⟩
        have hx : exposed w p j = w j := by
          apply min_eq_left
          apply le_trans _ (le_max_right _ _)
          rw [edge_split]
          linarith only [hi,he']
        simp [hx, hj, hj.ne']
    _ = _ := by
      rw [sum_add_distrib]
      simp [rest, sum_filter]

/-- At each level use the line corresponding to the band containing p. -/
theorem cut_bounds {w b C D : Band → ℝ} {T p Z : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 < C i)
    (hb : ∀ i, b i = D i / (768 * C i))
    (hl : ∀ i, T / C i = b i * edge w i + rest w b i)
    (hp : 0 ≤ p) (hz : 0 ≤ Z)
    (hs : ∀ i, T ≤ C i * Z + D i * p / 768) :
    (∑ j, w j) - p ≤ ∑ j, exposed w p j ∧
      ∑ j, b j * exposed w p j ≤ Z := by
  rcases le_total (∑ j, w j) p with h | h
  · simp only [exposed_top hw h, mul_zero, sum_const_zero]
    exact ⟨sub_nonpos.mpr h, hz⟩
  obtain ⟨i,hi⟩ := choose_band hw hp h
  constructor
  · have h₁ := hi (fun _ => 1)
    simp only [one_mul] at h₁
    linarith only [h₁,edge_suffix w i]
  · rw [hi]
    have he : D i * p / 768 / C i = b i * p := by rw [hb]; ring
    have h₁ := div_le_div_of_nonneg_right (hs i) (hc i).le
    rw [add_div, mul_div_cancel_left₀ _ (hc i).ne', he, hl] at h₁
    linarith only [h₁]

#print axioms cut_bounds

end CollatzDeltaOne.PrimeTransfer.Prices
end
