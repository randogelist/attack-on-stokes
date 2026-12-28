import FractalCandidates.Spine.Basic

/-!
BX09. Each draw is a uniform column of three independent bits. The two
real random variables below use the very same infinite product measure.
We first prove singularity on digit space and then transport it to ℝ.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace FractalCandidates

def lawCode (a : ℕ → Fin 4) : ℝ := ∑' n, w n * (a n : ℝ)

namespace Laws

abbrev Col := Fin 2 × Fin 2 × Fin 2
abbrev Words := ℕ → Fin 4

def pairD (b : Col) : Fin 4 := ⟨b.1.val + 2 * b.2.1.val, by omega⟩
def tripleD (b : Col) : Fin 4 := ⟨b.1.val + b.2.1.val + b.2.2.val, by omega⟩

def colLaw : Measure Col := (PMF.uniformOfFintype Col).toMeasure
instance : IsProbabilityMeasure colLaw := by unfold colLaw; infer_instance

def draw : Measure (ℕ → Col) := Measure.infinitePi (fun _ : ℕ => colLaw)

def pairValue (b : ℕ → Col) : ℝ :=
  k (fun n => (b n).1) + 2 * k (fun n => (b n).2.1)

def tripleValue (b : ℕ → Col) : ℝ :=
  k (fun n => (b n).1) + k (fun n => (b n).2.1) + k (fun n => (b n).2.2)

def digitLaw (f : Col → Fin 4) : Measure (Fin 4) := colLaw.map f
instance (f : Col → Fin 4) : IsProbabilityMeasure (digitLaw f) :=
  Measure.isProbabilityMeasure_map (measurable_of_finite f).aemeasurable

def wordLaw (f : Col → Fin 4) : Measure Words :=
  Measure.infinitePi (fun _ : ℕ => digitLaw f)

instance (f : Col → Fin 4) : IsProbabilityMeasure (wordLaw f) := by
  unfold wordLaw
  infer_instance

def readWord (f : Col → Fin 4) (b : ℕ → Col) : Words := fun n => f (b n)

theorem readWord_law (f : Col → Fin 4) : draw.map (readWord f) = wordLaw f :=
  Measure.infinitePi_map_pi (fun _ : ℕ => colLaw)
    (f := fun _ => f) (fun _ => measurable_of_finite f)

theorem readWord_meas (f : Col → Fin 4) : Measurable (readWord f) :=
  measurable_pi_iff.mpr fun i => (measurable_of_finite f).comp (measurable_pi_apply i)

private lemma sum_bit (h : ScaleSpec) (a : Bits) :
    HasSum (fun n => w n * (a n : ℝ)) (k a) := by
  have hw : Summable w := by simpa using (h.tail 0).summable
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (h.wpos n).le (by positivity)) ?_ hw
  intro n
  exact mul_le_of_le_one_right (h.wpos n).le (by
    have hbit : (a n).val ≤ 1 := by omega
    exact_mod_cast hbit)

theorem pair_formula (h : ScaleSpec) :
    pairValue = lawCode ∘ readWord pairD := by
  funext b
  have hs := (sum_bit h (fun n => (b n).1)).add
    ((sum_bit h (fun n => (b n).2.1)).mul_left 2)
  change pairValue b = ∑' n, w n * ((pairD (b n)).val : ℝ)
  refine Eq.trans hs.tsum_eq.symm (tsum_congr ?_)
  intro n
  simp only [pairD, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem triple_formula (h : ScaleSpec) :
    tripleValue = lawCode ∘ readWord tripleD := by
  funext b
  have hs := ((sum_bit h (fun n => (b n).1)).add
    (sum_bit h (fun n => (b n).2.1))).add (sum_bit h (fun n => (b n).2.2))
  change tripleValue b = ∑' n, w n * ((tripleD (b n)).val : ℝ)
  refine Eq.trans hs.tsum_eq.symm (tsum_congr ?_)
  intro n
  simp only [tripleD, Nat.cast_add]
  ring

private def count (f : Col → Fin 4) (i : Fin 4) : ℕ :=
  (Finset.univ.filter (fun b : Col => f b = i)).card

private theorem mass (f : Col → Fin 4) (i : Fin 4) :
    digitLaw f {i} = (count f i : ℝ≥0∞) / 8 := by
  unfold digitLaw colLaw
  rw [Measure.map_apply (measurable_of_finite f) (measurableSet_singleton i)]
  change (PMF.uniformOfFintype Col).toMeasure {b | f b = i} = _
  rw [PMF.toMeasure_uniformOfFintype_apply {b : Col | f b = i}
    (Set.toFinite {b : Col | f b = i}).measurableSet]
  simp [Col, Fintype.card_subtype, count]
  <;> norm_num

theorem pair_mass (i : Fin 4) : digitLaw pairD {i} = 2 / 8 := by
  have h : ∀ j, count pairD j = 2 := by decide
  rw [mass, h]
  norm_num

theorem triple_mass (i : Fin 4) :
    digitLaw tripleD {i} = (if i = 0 ∨ i = 3 then 1 else 3) / 8 := by
  have h : ∀ j, count tripleD j = if j = 0 ∨ j = 3 then 1 else 3 := by decide
  rw [mass, h]
  split <;> norm_num

/- Every nonempty neighborhood of a code contains a positive cylinder. -/
private theorem full_support (f : Col → Fin 4)
    (hp : ∀ i, 0 < digitLaw f {i}) (hc : Continuous lawCode) :
    ((wordLaw f).map lawCode).support = range lawCode := by
  apply Set.Subset.antisymm
  · have hcl := (isCompact_range hc).isClosed
    apply Measure.support_subset_of_isClosed hcl
    rw [mem_ae_iff, Measure.map_apply hc.measurable hcl.measurableSet.compl]
    have he : lawCode ⁻¹' (range lawCode)ᶜ = ∅ := by
      ext a
      simp [Set.mem_range_self]
    rw [he, measure_empty]
  · rintro _ ⟨a, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro V hV
    have hm : lawCode ⁻¹' V ∈ 𝓝 a := hc.continuousAt hV
    rw [nhds_pi, Filter.mem_pi'] at hm
    obtain ⟨I, t, ht, hsub⟩ := hm
    refine lt_of_lt_of_le ?_ (Measure.le_map_apply hc.measurable.aemeasurable V)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    unfold wordLaw
    rw [Measure.infinitePi_pi _ (fun i _ => (Set.toFinite (t i)).measurableSet)]
    apply pos_of_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (lt_of_lt_of_le (hp (a i))
      (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds (ht i))))).ne'

private def zeroBit : Fin 4 → ℝ := ({0} : Set (Fin 4)).indicator 1

def zeroFrequency (a : Words) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, zeroBit (a i)) / n

theorem frequency (f : Col → Fin 4) :
    ∀ᵐ a ∂wordLaw f, Tendsto (zeroFrequency a) atTop (𝓝 ((digitLaw f {0}).toReal)) := by
  let X : ℕ → Words → ℝ := fun i a => zeroBit (a i)
  have hm : Measurable zeroBit := measurable_of_finite _
  have hev (i : ℕ) : (wordLaw f).map (fun a => a i) = digitLaw f :=
    Measure.infinitePi_map_eval (fun _ : ℕ => digitLaw f) i
  have hmap (i : ℕ) : (wordLaw f).map (X i) = (digitLaw f).map zeroBit := by
    exact (Measure.map_map (μ := wordLaw f) hm
      (measurable_pi_apply (X := fun _ : ℕ => Fin 4) i)).symm.trans
      (congrArg (fun μ : Measure (Fin 4) => μ.map zeroBit) (hev i))
  have hind : iIndepFun X (wordLaw f) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => digitLaw f)
      (X := fun _ => zeroBit) (fun _ => hm)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) (wordLaw f) (wordLaw f) :=
    ⟨(hm.comp (measurable_pi_apply i)).aemeasurable,
     (hm.comp (measurable_pi_apply 0)).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  let B : Set Words := (fun a : Words => a 0) ⁻¹' {0}
  have hB : MeasurableSet B := measurable_pi_apply 0 (measurableSet_singleton _)
  have hX : X 0 = B.indicator 1 := by
    funext a
    simp [X, B, zeroBit, Set.indicator]
  have hi : Integrable (X 0) (wordLaw f) := by
    rw [hX]
    exact (integrable_const (1 : ℝ)).indicator hB
  have he : (∫ a, X 0 a ∂wordLaw f) = (digitLaw f {0}).toReal := by
    rw [hX, integral_indicator_one hB, measureReal_def]
    have h := congrArg (fun μ : Measure (Fin 4) => μ {0}) (hev 0)
    change ((wordLaw f).map (fun a => a 0)) {0} = digitLaw f {0} at h
    rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _)] at h
    exact congrArg ENNReal.toReal h
  have hs := strong_law_ae_real X hi (fun _ _ hij => hind.indepFun hij) hid
  rw [he] at hs
  exact hs

private theorem singular :
    wordLaw tripleD ⟂ₘ wordLaw pairD := by
  have hne : (digitLaw tripleD {0}).toReal ≠ (digitLaw pairD {0}).toReal := by
    rw [triple_mass, pair_mass]
    norm_num [ENNReal.toReal_div]
  rw [Measure.mutuallySingular_iff_disjoint_ae, Filter.disjoint_iff]
  refine ⟨{a | Tendsto (zeroFrequency a) atTop (𝓝 ((digitLaw tripleD {0}).toReal))},
    frequency tripleD, {a | Tendsto (zeroFrequency a) atTop (𝓝 ((digitLaw pairD {0}).toReal))},
    frequency pairD, Set.disjoint_left.mpr ?_⟩
  intro a ha hb
  exact hne (tendsto_nhds_unique ha hb)

/- Equal volumes for cylinder images. A finite set of coordinates
   need not be an initial segment. -/
private def fill (I : Finset ℕ) (x : I → Fin 4) (a : Words) : Words :=
  fun i => if hi : i ∈ I then x ⟨i,hi⟩ else a i

private lemma sum_word (h : ScaleSpec) (a : Words) :
    HasSum (fun n => w n * (a n : ℝ)) (lawCode a) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (h.wpos n).le (by positivity))
    ?_ (h.total.summable.mul_right 3)
  intro n
  apply mul_le_mul_of_nonneg_left _ (h.wpos n).le
  have hn : (a n).val ≤ 3 := by omega
  exact_mod_cast hn

private lemma split_fill (h : ScaleSpec) (I : Finset ℕ) (x : I → Fin 4) (a : Words) :
    lawCode (fill I x a) = lawCode (fill I x 0) + lawCode (fill I 0 a) := by
  have hs := (sum_word h (fill I x 0)).add (sum_word h (fill I 0 a))
  refine Eq.trans (tsum_congr ?_) hs.tsum_eq
  intro i
  by_cases hi : i ∈ I <;> simp [fill, hi]

private def fiber (I : Finset ℕ) (x : I → Fin 4) : Set Words :=
  (fun a : Words => I.restrict a) ⁻¹' {x}

private lemma image_fiber (h : ScaleSpec) (I : Finset ℕ) (x : I → Fin 4) :
    lawCode '' fiber I x =
      (fun z => -lawCode (fill I x 0) + z) ⁻¹' range (fun a => lawCode (fill I 0 a)) := by
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    change I.restrict a = x at ha
    have same : fill I x a = a := by
      subst x
      funext i
      by_cases hi : i ∈ I <;> simp [fill, hi]
    refine ⟨a, ?_⟩
    have e := split_fill h I x a
    rw [same] at e
    change lawCode (fill I 0 a) = -lawCode (fill I x 0) + lawCode a
    linarith
  · rintro ⟨a, ha⟩
    change lawCode (fill I 0 a) = -lawCode (fill I x 0) + z at ha
    refine ⟨fill I x a, ?_, ?_⟩
    · change I.restrict (fill I x a) = x
      funext i
      change fill I x a i.val = x i
      simp [fill, i.property]
    · rw [split_fill h I x a, ha]
      ring

private lemma uniform_mass {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (he : ∀ a b, μ {a} = μ {b}) (a : α) : μ {a} = 1 / (Fintype.card α : ℝ≥0∞) := by
  have hn : Fintype.card α ≠ 0 := (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
  apply (ENNReal.eq_div_iff (by exact_mod_cast hn) (by simp)).mpr
  calc
    (Fintype.card α : ℝ≥0∞) * μ {a} = ∑ _b : α, μ {a} := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ b : α, μ {b} := Finset.sum_congr rfl fun b _ => he a b
    _ = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]

/-- Pulling length back to words makes every finite marginal uniform.
The proof uses translations of the cylinders and uniqueness of the
projective limit, with no regularity assumption on a decoder. -/
private theorem flat (h : ScaleSpec) (he : MeasurableEmbedding lawCode)
    (hr : range lawCode = sumset 3) (hv : volume (sumset 3) = (3 : ℝ≥0∞) / 32) :
    (wordLaw pairD).map lawCode =
      ((3 : ℝ≥0∞) / 32)⁻¹ • (volume.restrict (sumset 3)) := by
  let c := (3 : ℝ≥0∞) / 32
  let μ : Measure Words := c⁻¹ • (volume.comap lawCode)
  have hc : c ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, ENNReal.ofNat_ne_top⟩
  have hf : c ≠ ∞ := by unfold c; finiteness
  haveI : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.comap_apply _ he.injective he.measurableSet_image' _ MeasurableSet.univ,
      image_univ, hr, hv]
    exact ENNReal.inv_mul_cancel hc hf
  have hμ : wordLaw pairD = μ := by
    apply (Measure.isProjectiveLimit_infinitePi (fun _ : ℕ => digitLaw pairD)).unique
    intro I
    let r : Words → (I → Fin 4) := fun a => I.restrict a
    have hm : Measurable r := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
    haveI : IsProbabilityMeasure (μ.map r) := Measure.isProbabilityMeasure_map hm.aemeasurable
    have equal (x y : I → Fin 4) : μ.map r {x} = μ.map r {y} := by
      have mass_fiber (z : I → Fin 4) : μ.map r {z} =
          c⁻¹ * volume (range (fun a => lawCode (fill I 0 a))) := by
        rw [Measure.map_apply hm (measurableSet_singleton _)]
        have hfib : MeasurableSet (fiber I z) := hm (measurableSet_singleton z)
        change (c⁻¹ • (volume.comap lawCode) : Measure Words) (fiber I z) = _
        rw [Measure.smul_apply, smul_eq_mul,
          Measure.comap_apply _ he.injective he.measurableSet_image' _ hfib,
          image_fiber h, measure_preimage_add]
      exact (mass_fiber x).trans (mass_fiber y).symm
    let ν : Measure (I → Fin 4) := Measure.pi (fun _ : I => digitLaw pairD)
    have equal' (x y : I → Fin 4) : ν {x} = ν {y} := by
      unfold ν
      rw [Measure.pi_singleton, Measure.pi_singleton]
      exact Finset.prod_congr rfl fun i _ => (pair_mass _).trans (pair_mass _).symm
    change μ.map r = ν
    exact Measure.ext_of_singleton fun x =>
      (uniform_mass _ equal x).trans (uniform_mass _ equal' x).symm
  rw [hμ]
  unfold μ
  rw [Measure.map_smul, he.map_comap, hr]

end Laws

open Laws

/-- BX09 on the canonical space of three fair bits per column. -/
structure LawSpec : Prop where
  pairDigits : ∀ i, digitLaw pairD {i} = 2 / 8
  tripleDigits : ∀ i, digitLaw tripleD {i} = (if i = 0 ∨ i = 3 then 1 else 3) / 8
  pairSupport : (draw.map pairValue).support = sumset 3
  tripleSupport : (draw.map tripleValue).support = sumset 3
  uniform : draw.map pairValue = ((3 : ℝ≥0∞) / 32)⁻¹ • volume.restrict (sumset 3)
  singular : draw.map tripleValue ⟂ₘ draw.map pairValue

theorem laws (h : ScaleSpec) (hc : Continuous lawCode) (hi : Function.Injective lawCode)
    (hr : range lawCode = sumset 3) (hv : volume (sumset 3) = (3 : ℝ≥0∞) / 32) :
    LawSpec := by
  have he := (hc.isClosedEmbedding hi).measurableEmbedding
  have hp : draw.map pairValue = (wordLaw pairD).map lawCode := by
    rw [pair_formula h, ← Measure.map_map hc.measurable (readWord_meas pairD), readWord_law]
  have ht : draw.map tripleValue = (wordLaw tripleD).map lawCode := by
    rw [triple_formula h, ← Measure.map_map hc.measurable (readWord_meas tripleD), readWord_law]
  refine ⟨pair_mass, triple_mass, ?_, ?_, hp.trans (Laws.flat h he hr hv), ?_⟩
  · rw [hp]
    refine (Laws.full_support pairD ?_ hc).trans hr
    intro i
    rw [pair_mass]
    exact ENNReal.div_pos two_ne_zero ENNReal.ofNat_ne_top
  · rw [ht]
    refine (Laws.full_support tripleD ?_ hc).trans hr
    intro i
    rw [triple_mass]
    split
    · exact ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top
    · exact ENNReal.div_pos three_ne_zero ENNReal.ofNat_ne_top
  · rw [ht, hp]
    exact he.mutuallySingular_map Laws.singular

/-- The singular law is singular even with respect to unrestricted
Lebesgue measure on the line. -/
theorem LawSpec.singular_volume (h : LawSpec) : draw.map tripleValue ⟂ₘ volume := by
  have hr : volume.restrict (sumset 3) ⟂ₘ draw.map tripleValue := by
    have hs := h.singular.symm.smul ((3 : ℝ≥0∞) / 32)
    have hn : (3 : ℝ≥0∞) / 32 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num, ENNReal.ofNat_ne_top⟩
    have hf : (3 : ℝ≥0∞) / 32 ≠ ∞ := by finiteness
    rwa [h.uniform, smul_smul, ENNReal.mul_inv_cancel hn hf, one_smul] at hs
  have hv : volume (hr.nullSet ∩ sumset 3) = 0 := by
    rw [← Measure.restrict_apply hr.measurableSet_nullSet]
    exact hr.measure_nullSet
  have hc : draw.map tripleValue (sumset 3)ᶜ = 0 := by
    rw [← h.tripleSupport]
    exact Measure.measure_compl_support
  have hn : draw.map tripleValue (hr.nullSetᶜ ∪ (sumset 3)ᶜ) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply le_trans (measure_union_le _ _)
    rw [hr.measure_compl_nullSet, hc, zero_add]
  apply Measure.MutuallySingular.symm
  apply Measure.MutuallySingular.mk hv hn
  intro x _
  by_cases hx : x ∈ hr.nullSet
  · by_cases hy : x ∈ sumset 3
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr (Or.inr hy)
  · exact Or.inr (Or.inl hx)

end FractalCandidates

end
