import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Witness
import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Moments

/-! BX06. The optimization domain includes arbitrary probability spaces.
The linear extension is used only as a tool to show integrability.
No positivity of an extension outside its initial domain is assumed. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement
open MeasureTheory Filter
open scoped ENNReal Topology Classical

theorem Moment.constant {ι : Type*} {E : (ι → ℝ) →ₗ[ℝ] ℝ}
    {f : ι → ℝ} {a : ℝ} (h : Moment (fun _ => E) f a) : E f = a :=
  tendsto_nhds_unique
    (show Tendsto (fun _ : ℝ => E f) atTop (𝓝 (E f)) from tendsto_const_nhds) h

namespace Probability
variable {ι : Type} [MeasurableSpace ι]

def integrableSpace (μ : Measure ι) : Submodule ℝ (ι → ℝ) where
  carrier := {f | Integrable f μ}
  zero_mem' := integrable_zero ι ℝ μ
  add_mem' := fun {f g} hf hg => Integrable.add hf hg
  smul_mem' := fun c {f} hf => Integrable.smul c hf

def expectation (μ : Measure ι) : integrableSpace μ →ₗ[ℝ] ℝ where
  toFun := fun f => ∫ a, f.val a ∂μ
  map_add' f g := by
    change (∫ a, f.val a + g.val a ∂μ) = _
    exact integral_add (show Integrable f.val μ from f.property)
      (show Integrable g.val μ from g.property)
  map_smul' c f := by
    change (∫ a, c • f.val a ∂μ) = c • ∫ a, f.val a ∂μ
    exact integral_smul c f.val

structure Realizes (μ : Measure ι) (x y : ι → ℝ) (r : ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  xMeasurable : Measurable x
  yMeasurable : Measurable y
  nonnegative : ∀ᵐ a ∂μ, 0 ≤ x a ∧ 0 ≤ y a
  moments : ∀ i j, Integrable (fun a => row x y i a * row x y j a) μ ∧
    (∫ a, row x y i a * row x y j a ∂μ) = target False i j
  finite : Integrable (fun a => mismatch (x a) (y a)) μ
  mass : (∫ a, mismatch (x a) (y a) ∂μ) = r

def attainable : Set ℝ := {r | ∃ (Ω : Type) (m : MeasurableSpace Ω)
  (μ : @Measure Ω m) (x y : Ω → ℝ), @Realizes Ω m μ x y r}

variable {μ : Measure ι} {x y : ι → ℝ} {r : ℝ}

theorem agrees {E : (ι → ℝ) →ₗ[ℝ] ℝ} (e : E.comp (integrableSpace μ).subtype =
    expectation μ) {f : ι → ℝ} (hf : Integrable f μ) :
    E f = ∫ a, f a ∂μ :=
  DFunLike.congr_fun e (⟨f, hf⟩ : integrableSpace μ)

theorem forced_mean (H : Realizes μ x y r) {E : (ι → ℝ) →ₗ[ℝ] ℝ}
    (e : E.comp (integrableSpace μ).subtype = expectation μ) :
    E (fun a => sharpPoly (x a) (y a)) = sharpMean := by
  have g : GramAt (fun _ => E) x y False := by
    intro i j
    have hij := (agrees e (H.moments i j).1).trans (H.moments i j).2
    simp only [hij]
    exact tendsto_const_nhds
  exact (BX04_table g).sharpAverage.constant

theorem lower (H : Realizes μ x y r) : bound ≤ r := by
  let f := fun a => sharpPoly (x a) (y a)
  have hf : Integrable f μ := by
    by_contra hn
    obtain ⟨E,e,ez⟩ := LinearMap.exists_extend_of_notMem (expectation μ)
      (show f ∉ integrableSpace μ from hn) 0
    exact sharpMean_pos.ne' ((forced_mean H e).symm.trans ez)
  obtain ⟨E,e⟩ := LinearMap.exists_extend (expectation μ)
  have eq : (∫ a, f a ∂μ) = sharpMean := (agrees e hf).symm.trans (forced_mean H e)
  have le : (∫ a, f a ∂μ) ≤
      ∫ a, (sharpMean / bound) * mismatch (x a) (y a) ∂μ := by
    apply integral_mono_ae hf (H.finite.const_mul _)
    filter_upwards [H.nonnegative] with a ha
    exact sharp_le (x a) (y a) ha.1 ha.2
  rw [eq, integral_const_mul, H.mass] at le
  by_contra! h
  have contra := mul_lt_mul_of_pos_left h (div_pos sharpMean_pos bound_pos)
  rw [div_mul_cancel₀ _ bound_pos.ne'] at contra
  exact (not_lt_of_ge le) contra

end Probability

namespace Probability

set_option maxHeartbeats 1000000 in
/-- Convert a positive functional on a finite sample space into an actual
probability law on the discrete sigma-algebra. -/
theorem finite_law {ι : Type} [Fintype ι] (x y : ι → ℝ)
    (E : (ι → ℝ) →ₗ[ℝ] ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hp : ∀ f, (∀ i, 0 ≤ f i) → 0 ≤ E f)
    (G : GramAt (fun _ => E) x y False) :
    E (fun i => mismatch (x i) (y i)) ∈ attainable := by
  classical
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let e (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0
  have hw (i : ι) : 0 ≤ E (e i) := by
    refine hp _ fun j => ?_
    dsimp [e]
    split <;> norm_num
  let ν (i : ι) : Measure ι := ENNReal.ofReal (E (e i)) • Measure.dirac i
  let μ : Measure ι := ∑ i, ν i
  have hi (f : ι → ℝ) (i : ι) : Integrable f (ν i) := by
    have hd : Integrable f (Measure.dirac i) := integrable_dirac (by simp)
    exact hd.smul_measure (c := ENNReal.ofReal (E (e i))) ENNReal.ofReal_ne_top
  have hall (f : ι → ℝ) : Integrable f μ :=
    (integrable_finsetSum_measure (μ := ν) (s := Finset.univ) (f := f)).mpr
      (fun i _ => hi f i)
  have hE (f : ι → ℝ) : (∫ i, f i ∂μ) = E f := by
    have hsum : ∑ i, f i • e i = f := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, e, smul_eq_mul, mul_ite]
    calc
      _ = ∑ i, ∫ j, f j ∂(ν i) :=
        integral_finsetSum_measure (μ := ν) (s := Finset.univ) (f := f)
          (fun i _ => hi f i)
      _ = ∑ i, f i * E (e i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [ν, integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul, mul_comm]
      _ = E (∑ i, f i • e i) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = E f := congrArg E hsum
  have hprob : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    simpa only [integral_const, smul_eq_mul, mul_one] using
      (hE (fun _ => 1)).trans G.unitMass.constant
  refine ⟨ι, ⊤, μ, x, y, hprob, measurable_from_top, measurable_from_top,
    Eventually.of_forall (fun i => ⟨hx i, hy i⟩), ?_, hall _, hE _⟩
  intro i j
  exact ⟨hall _, (hE _).trans (G.entry i j).constant⟩

/-- This infimum is over the Gram constraints, with no automorphic assertion. -/
def rho : ℝ := sInf attainable

theorem BX06 : bound ≤ rho ∧ rho < 272159131095802 / 1000000000000000 := by
  obtain ⟨ι,inst,x,y,E,hx,hy,hpos,g,hsmall⟩ := upperWitness
  letI : Fintype ι := inst
  have hmem := finite_law x y E hx hy hpos g
  have hl : ∀ t ∈ attainable, bound ≤ t := by
    rintro t ⟨Ω,m,μ,x',y',h⟩
    letI : MeasurableSpace Ω := m
    exact lower h
  have hb : BddBelow attainable := ⟨bound, fun t ht => hl t ht⟩
  exact ⟨le_csInf ⟨_,hmem⟩ hl, lt_of_le_of_lt (csInf_le hb hmem) hsmall⟩

end Probability
end GL2Improvement
end
