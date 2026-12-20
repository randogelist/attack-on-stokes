import FRONTIER_PRIME.TripleWeights.Support

/-! Inclusion-exclusion on each interval of the truncated Boolean lattice.
Dividing by the total mass gives the normalized Selberg coefficients. -/
noncomputable section
namespace FrontierPrime.TW
open scoped Classical
set_option autoImplicit false

def paritySign (s : Finset ℕ) : ℝ := (-1:ℝ) ^ s.card
def above (m J : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ family m J, if s ⊆ t then beta t else 0
def coef (m J : ℕ) (s : Finset ℕ) : ℝ :=
  (paritySign s * above m J s / total m J) / g s
def entry (l s : Finset ℕ) : ℝ := if l ⊆ s then g s else 0

variable {m J : ℕ} {l s t : Finset ℕ}

private theorem parity_abs (s : Finset ℕ) : |paritySign s| = 1 := by
  simp [paritySign, abs_pow]

private theorem parity_sq (s : Finset ℕ) : (paritySign s)^2 = 1 := by
  rw [← sq_abs, parity_abs, one_pow]

private theorem interval_parity (ht : t ∈ family m J) (hlt : l ⊆ t) :
    (∑ s ∈ (family m J).filter (fun s => l ⊆ s ∧ s ⊆ t), paritySign s) =
      if t = l then paritySign l else 0 := by
  have split : (∑ s ∈ (family m J).filter (fun s => l ⊆ s ∧ s ⊆ t), paritySign s) =
      paritySign l * ∏ _p ∈ t \ l, (1 + (-1 : ℝ)) := by
    rw [Finset.prod_one_add (f := fun _ : ℕ => (-1:ℝ)), Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun u _ => l ∪ u) ?_ ?_ ?_ ?_
    · intro u hu
      have sub : u ⊆ t \ l := Finset.mem_powerset.mp hu
      have h : l ∪ u ⊆ t :=
        Finset.union_subset hlt (fun _ hx => (Finset.mem_sdiff.mp (sub hx)).1)
      exact Finset.mem_filter.mpr ⟨down ht h, Finset.subset_union_left, h⟩
    · intro u hu v hv he
      have hu' := Finset.mem_powerset.mp hu
      have hv' := Finset.mem_powerset.mp hv
      ext p
      constructor
      · intro hp
        have hpu : p ∈ l ∪ u := Finset.mem_union.mpr (Or.inr hp)
        rw [he] at hpu
        exact (Finset.mem_union.mp hpu).resolve_left (Finset.mem_sdiff.mp (hu' hp)).2
      · intro hp
        have hpv : p ∈ l ∪ v := Finset.mem_union.mpr (Or.inr hp)
        rw [← he] at hpv
        exact (Finset.mem_union.mp hpv).resolve_left (Finset.mem_sdiff.mp (hv' hp)).2
    · intro s hs
      obtain ⟨_,hls,hst⟩ := Finset.mem_filter.mp hs
      refine ⟨s \ l, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        obtain ⟨hps,hpl⟩ := Finset.mem_sdiff.mp hp
        exact Finset.mem_sdiff.mpr ⟨hst hps,hpl⟩
      · ext p
        simp only [Finset.mem_union, Finset.mem_sdiff]
        by_cases hp : p ∈ l
        · simp [hp, hls hp]
        · simp [hp]
    · intro u hu
      have hdis : Disjoint l u := Finset.disjoint_left.mpr fun _ hp hpu =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hu hpu)).2 hp
      simp only [paritySign, Finset.prod_const, Finset.card_union_of_disjoint hdis, pow_add]
  rw [split]
  by_cases he : t = l
  · subst t
    simp
  · have hn : (t \ l).Nonempty := by
      by_contra h
      apply he
      refine Finset.Subset.antisymm ?_ hlt
      intro p hp
      by_contra hp'
      exact h ⟨p, Finset.mem_sdiff.mpr ⟨hp,hp'⟩⟩
    rw [if_neg he, Finset.prod_const, show (1:ℝ) + -1 = 0 by norm_num,
      zero_pow (Finset.card_pos.mpr hn).ne', mul_zero]

private theorem inner_cancel (ht : t ∈ family m J) (l : Finset ℕ) :
    (∑ s ∈ family m J, if l ⊆ s ∧ s ⊆ t then paritySign s else 0) =
      if t = l then paritySign l else 0 := by
  by_cases hlt : l ⊆ t
  · rw [← Finset.sum_filter]
    exact interval_parity ht hlt
  · have hne : t ≠ l := by
      intro he
      subst t
      exact hlt (fun _ h => h)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun _ _ => if_neg ?_
    exact fun h => hlt (fun _ hp => h.2 (h.1 hp))

theorem transform (hl : l ∈ family m J) :
    (∑ s ∈ family m J, coef m J s * entry l s) =
      paritySign l * beta l / total m J := by
  calc
    _ = ∑ s ∈ family m J, (∑ t ∈ family m J,
        (if l ⊆ s ∧ s ⊆ t then paritySign s else 0) * beta t) / total m J := by
      refine Finset.sum_congr rfl fun s hs => ?_
      by_cases hls : l ⊆ s
      · rw [entry, if_pos hls, coef, div_mul_cancel₀ _ (mem_family.mp hs).1.g_pos.ne',
          above, Finset.mul_sum]
        apply congrArg (fun x : ℝ => x / total m J)
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hst : s ⊆ t <;> simp [hls, hst]
      · simp [entry, hls]
    _ = paritySign l * beta l / total m J := by
      rw [← Finset.sum_div, Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      rw [Finset.sum_eq_single_of_mem l hl]
      · rw [inner_cancel hl, if_pos rfl]
      · intro t ht hne
        rw [inner_cancel ht, if_neg hne, zero_mul]

theorem transform_sq (hl : l ∈ family m J) :
    (∑ s ∈ family m J, coef m J s * entry l s)^2 =
      (beta l / total m J)^2 := by
  rw [transform hl, div_pow, mul_pow, parity_sq, one_mul, div_pow]

theorem coef_unit (hm : 6 ∣ m) (hJ : 1 ≤ J) : coef m J ∅ = 1 := by
  have ha : above m J ∅ = total m J := by simp [above, total]
  rw [coef, ha, show paritySign ∅ = 1 by simp [paritySign],
    show g ∅ = 1 by simp [g], one_mul, div_self (total_pos hm hJ).ne', div_one]

theorem coef_bound (hm : 6 ∣ m) (hJ : 1 ≤ J) (hs : s ∈ family m J) :
    |coef m J s| ≤ (num s : ℝ) := by
  have hgood := (mem_family.mp hs).1
  have hpos := total_pos hm hJ
  have hnon : 0 ≤ above m J s := by
    unfold above
    refine Finset.sum_nonneg fun t ht => ?_
    have hb := (mem_family.mp ht).1.beta_pos hm
    split <;> first | exact hb.le | exact le_rfl
  have hle : above m J s ≤ total m J := by
    unfold above total
    refine Finset.sum_le_sum fun t ht => ?_
    have hb := (mem_family.mp ht).1.beta_pos hm
    split <;> first | exact hb.le | exact le_rfl
  rw [coef, abs_div, abs_div, abs_mul, parity_abs, one_mul, abs_of_nonneg hnon,
    abs_of_pos hpos, abs_of_pos hgood.g_pos]
  apply (div_le_iff₀ hgood.g_pos).mpr
  refine le_trans ?_ hgood.g_cost
  rwa [div_le_iff₀ hpos, one_mul]

end FrontierPrime.TW
end
