import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.MetricSpace.PiNat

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

/-- An analytic set in a Hausdorff space is measurable for the completion
of each finite Borel measure. -/
theorem analytic_nullMeasurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {A : Set X} (hA : AnalyticSet A)
    (μ : Measure X) [IsFiniteMeasure μ] : NullMeasurableSet A μ := by
  classical
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  let C (l : List ℕ) := f '' {u : ℕ → ℕ | PiNat.res u l.length = l}
  let H (l : List ℕ) := toMeasurable μ (C l)
  have hroot : C [] = range f := by simp [C]
  have hchildren (l : List ℕ) : C l ⊆ ⋃ j : ℕ, H (j :: l) := by
    rintro _ ⟨u, hu, rfl⟩
    exact mem_iUnion.mpr ⟨u l.length, subset_toMeasurable μ _ ⟨u, by simpa [C] using hu, rfl⟩⟩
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
    have hres (n) : PiNat.res u n = path n := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [PiNat.res_succ, ih]; rfl
    refine ⟨u, ?_⟩
    by_contra hne
    obtain ⟨U,W,hU,hW,hu,hw,hd⟩ := t2_separation hne
    obtain ⟨_, ⟨a,n,rfl⟩, hun, hsub⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show u ∈ f ⁻¹' U from hu) (hU.preimage hf)
    have hcyl : C (path n) ⊆ U := by
      rintro _ ⟨v,hv,rfl⟩
      apply hsub
      rw [PiNat.cylinder_eq_res] at hun ⊢
      change PiNat.res v n = PiNat.res a n
      change PiNat.res u n = PiNat.res a n at hun
      rw [← hun]
      rw [← hres, PiNat.res_length] at hv
      exact hv
    have huW : U ⊆ Wᶜ := fun _ hU => disjoint_left.mp hd hU
    have mem := closure_minimal (hcyl.trans huW) hW.isClosed_compl (hclose _ (hpath n))
    exact mem hw

end Measureman

#print axioms Measureman.analytic_nullMeasurableSet
