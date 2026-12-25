import Mo152672.Spine.S10_CommonScaleDiagonal
import Mo152672.Spine.S01_CompactExhaustion

/-! Compact exhaustion and diagonal selection against the frozen proposition.
Only the local compact approximation lemma is left as a premise here.
No new axiom or change to the public statement. -/
namespace OMA.S_mo_152672.Spine
open OMA.S_mo_152672
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

variable {d : ℕ}

theorem compactExhaustion_of_open {Ω : Set (EucS10 d)} (hΩ : IsOpen Ω) :
    Nonempty (CompactExhaustion Ω) := by
  letI : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K := _root_.CompactExhaustion.choice Ω
  refine ⟨{
    carrier := fun n => (Subtype.val : Ω → EucS10 d) '' K n
    compact_carrier := fun n => (K.isCompact n).image continuous_subtype_val
    inside := ?_
    monotone := ?_
    cofinal := ?_ }⟩
  · intro n x hx
    rcases hx with ⟨y,hy,rfl⟩
    exact y.property
  · intro m n h
    exact Set.image_mono (K.subset h)
  · intro V hV hinside
    have himage : (Subtype.val : Ω → EucS10 d) ''
        ((Subtype.val : Ω → EucS10 d) ⁻¹' V) = V := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x,hinside hx⟩,hx,rfl⟩
    have hVC : IsCompact ((Subtype.val : Ω → EucS10 d) ⁻¹' V) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himage]
      exact hV
    obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hVC
    refine ⟨n, ?_⟩
    intro x hx
    exact ⟨⟨x,hinside hx⟩, hn hx, rfl⟩

theorem mem_derivativeIndices (d k : ℕ) (α : Fin d → ℕ)
    (hα : (∑ i : Fin d, α i) ≤ k) : α ∈ DerivativeIndices d k := by
  classical
  have hb (i : Fin d) : α i ≤ k :=
    (Finset.single_le_sum (f := α) (fun j _ => Nat.zero_le (α j))
      (Finset.mem_univ i)).trans hα
  let f : Fin d → Fin (k+1) := fun i => ⟨α i, Nat.lt_succ_of_le (hb i)⟩
  unfold DerivativeIndices
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨f,Finset.mem_univ _,rfl⟩,hα⟩

theorem finite_common_scale {I : Type*} (S : Finset I)
    (F : I → ℕ → ℝ≥0∞)
    (hF : ∀ i ∈ S, Tendsto (F i) atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ i ∈ S, F i n < ε := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨N,hN⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have ev := (hF a (Finset.mem_insert_self _ _)).eventually (Iio_mem_nhds hε)
    obtain ⟨M,hM⟩ := eventually_atTop.1 ev
    refine ⟨max N M, ?_⟩
    intro n hn i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hM n ((le_max_right _ _).trans hn)
    · exact hN n ((le_max_left _ _).trans hn) i hi

/-- Exact local approximation for one compact, simultaneously in every
prescribed multi-index. Prove this by direct buffered convolution;
globalizing all weak derivatives of a cutoff product is not required. -/
def LocalCompactApproximation (Ω : Set (EucS10 d)) (k : ℕ) (p : ℝ≥0∞)
    (D : (Fin d → ℕ) → EucS10 d → ℝ) : Prop :=
  ∀ V, IsCompact V → V ⊆ Ω → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ f : EucS10 d → ℝ, ContDiff ℝ ∞ f ∧
      ∀ α : Fin d → ℕ, (∑ i, α i) ≤ k →
        eLpNorm (fun x => partialIter α f x - D α x) p (volume.restrict V) ≤ ε

theorem MO152672_DIAGONAL_FROM_LOCAL
    {Ω : Set (EucS10 d)} {k : ℕ} {p : ℝ≥0∞}
    {D : (Fin d → ℕ) → EucS10 d → ℝ}
    (hΩ : IsOpen Ω) (hlocal : LocalCompactApproximation Ω k p D) :
    ∃ f : ℕ → EucS10 d → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
      ∀ V, IsCompact V → V ⊆ Ω →
        ∀ α : Fin d → ℕ, (∑ i, α i) ≤ k →
          Tendsto (fun n => eLpNorm
            (fun x => partialIter α (f n) x - D α x) p
            (volume.restrict V)) atTop (𝓝 0) := by
  classical
  obtain ⟨K⟩ := compactExhaustion_of_open hΩ
  let ε (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n:ℝ)+1))
  have hε (n : ℕ) : 0 < ε n := by
    exact ENNReal.ofReal_pos.mpr (by positivity)
  choose f hf using fun n => hlocal (K.carrier n) (K.compact_carrier n)
    (K.inside n) (ε n) (hε n)
  refine ⟨f,fun n => (hf n).1,?_⟩
  intro V hV hVΩ α hα
  obtain ⟨N,hN⟩ := K.cofinal V hV hVΩ
  have he : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds he (Eventually.of_forall (fun n => bot_le)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono
    (hN.trans (K.monotone hn)) le_rfl)).trans ((hf n).2 α hα)

#print axioms compactExhaustion_of_open
#print axioms finite_common_scale
#print axioms MO152672_DIAGONAL_FROM_LOCAL
end OMA.S_mo_152672.Spine
