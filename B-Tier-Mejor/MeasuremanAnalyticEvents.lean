import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Map

open Filter MeasureTheory Set Topology
open scoped Topology ENNReal

namespace Measureman

/-- Under a finite measure a measurable envelope of a set lies almost
everywhere inside any measurable superset. -/
private theorem hull_ae_subset {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A B : Set X} (hB : MeasurableSet B) (hAB : A ⊆ B) :
    ∀ᵐ x ∂μ, x ∈ toMeasurable μ A → x ∈ B := by
  have he : A ∩ Bᶜ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hx.2 (hAB hx.1)
  have hn : μ (toMeasurable μ A ∩ Bᶜ) = 0 := by
    rw [Measure.measure_toMeasurable_inter hB.compl (measure_ne_top _ _), he, measure_empty]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with x hx hA
  exact not_not.mp (fun h => hx ⟨hA,h⟩)

/-- The most recent coordinate is at the head of the list. -/
private def MatchesPrefix (u : ℕ → ℕ) : List ℕ → Prop
  | [] => True
  | j :: l => MatchesPrefix u l ∧ u l.length = j

/-- Some finite initial segment of a Baire-space point forces membership in
each of its open neighborhoods. Otherwise a sequence of counterexamples
converges coordinatewise to that point. -/
private theorem open_contains_prefix {U : Set (ℕ → ℕ)} {u : ℕ → ℕ}
    (hU : IsOpen U) (hu : u ∈ U) :
    ∃ n : ℕ, ∀ v : ℕ → ℕ, (∀ k < n, v k = u k) → v ∈ U := by
  by_contra! h
  choose v hagree hout using h
  have hconv : Tendsto v atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    exact (eventually_gt_atTop k).mono fun n hn => (hagree n k hn).symm
  have eventually_mem : ∀ᶠ n in atTop, v n ∈ U := hconv (hU.mem_nhds hu)
  obtain ⟨n, hn⟩ := eventually_mem.exists
  exact hout n hn

/-- An analytic set in a Hausdorff space is measurable for the completion
of each finite Borel measure. -/
theorem analytic_nullMeasurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {A : Set X} (hA : AnalyticSet A)
    (μ : Measure X) [IsFiniteMeasure μ] : NullMeasurableSet A μ := by
  classical
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  let C (l : List ℕ) := f '' {u : ℕ → ℕ | MatchesPrefix u l}
  let H (l : List ℕ) := toMeasurable μ (C l)
  have hroot : C [] = range f := by simp [C, MatchesPrefix]
  have hchildren (l : List ℕ) : C l ⊆ ⋃ j : ℕ, H (j :: l) := by
    rintro _ ⟨u, hu, rfl⟩
    exact mem_iUnion.mpr ⟨u l.length, subset_toMeasurable μ _ ⟨u, ⟨hu, rfl⟩, rfl⟩⟩
  have hstep : ∀ᵐ x ∂μ, ∀ l, x ∈ H l → ∃ j, x ∈ H (j :: l) := by
    apply ae_all_iff.mpr
    intro l
    simpa only [mem_iUnion] using hull_ae_subset μ
      (MeasurableSet.iUnion (fun j => measurableSet_toMeasurable μ (C (j :: l)))) (hchildren l)
  have hclose : ∀ᵐ x ∂μ, ∀ l, x ∈ H l → x ∈ closure (C l) :=
    ae_all_iff.mpr fun _ => hull_ae_subset μ isClosed_closure.measurableSet subset_closure
  refine ⟨H [], measurableSet_toMeasurable μ _, ?_⟩
  filter_upwards [hstep, hclose] with x hstep hclose
  apply propext
  constructor
  · rw [← hroot]
    exact fun hx => subset_toMeasurable μ _ hx
  · intro hx
    let next (l : List ℕ) := if h : x ∈ H l then (hstep l h).choose else 0
    let path : ℕ → List ℕ := Nat.rec [] (fun _ l => next l :: l)
    have hpath (n) : x ∈ H (path n) := by
      induction n with
      | zero => exact hx
      | succ n ih =>
        change x ∈ H (next (path n) :: path n)
        simpa [next, ih] using (hstep (path n) ih).choose_spec
    let u (n : ℕ) := next (path n)
    have hlen (n) : (path n).length = n := by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg Nat.succ ih
    have hagree (n) : ∀ v, MatchesPrefix v (path n) → ∀ k < n, v k = u k := by
      induction n with
      | zero => intro v hv k hk; exact (Nat.not_lt_zero k hk).elim
      | succ n ih =>
        intro v hv k hk
        change MatchesPrefix v (path n) ∧ v (path n).length = next (path n) at hv
        obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)
        · exact ih v hv.1 k hlt
        · simpa only [hlen] using hv.2
    refine ⟨u, ?_⟩
    by_contra hne
    obtain ⟨U,W,hU,hW,hu,hw,hd⟩ := t2_separation hne
    obtain ⟨n, hsub⟩ := open_contains_prefix (hU.preimage hf)
      (show u ∈ f ⁻¹' U from hu)
    have hcyl : C (path n) ⊆ U := by
      rintro _ ⟨v, hv, rfl⟩
      exact hsub v (hagree n v hv)
    have huW : U ⊆ Wᶜ := fun _ hU => disjoint_left.mp hd hU
    have mem := closure_minimal (hcyl.trans huW) hW.isClosed_compl (hclose _ (hpath n))
    exact mem hw

end Measureman

#print axioms Measureman.analytic_nullMeasurableSet
