import Mathlib.Tactic.Positivity
import Spine.Bridges.M6_5
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # M6.6 · GGH_FINITE_SECTION_NULL_FRONTIER

Scope. Fix a finite-dimensional real linear section V of dimension d≥1 with Lebesgue measure μ.
Let F⊂V∖{0} be the Borel accessible endpoint set from M6.5, which is countable along each
positive ray by M6.4.

Registered identity. 0=∫₁² Leb_V({x:rx∈F}) dr≥2^(−dim V)Leb_V(F), so Leb_V(F)=0.

Proof status in the dossier. Derived on the registered inputs. This uses finite-dimensional
Lebesgue measure, joint Borel measurability and Tonelli. The cited Haar lemma supplies the
change-of-measure form, and the determinant evaluation and ray-null fibres are additional steps.
The full boundary can be larger.

Dossier: endpoints/subspines/M6.6.md
-/

namespace AttackOnStokes.Bridges.M6_6

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (V : Type*) [MeasurableSpace V] where
  accessible : Set V
  dilate : ℝ → V → V
  leb : MeasureTheory.Measure V
  dim : ℕ

variable {V : Type*} [MeasurableSpace V] (ctx : Context V)

def Context.slabMass : ℝ≥0∞ :=
  ∫⁻ r in Set.Icc (1 : ℝ) 2, ctx.leb {x | ctx.dilate r x ∈ ctx.accessible}

/-- The dilation relation has product measure zero. Inputs: IsOpen.preimage_of_continuous. -/
def step1 : Prop :=
  ctx.slabMass = 0

/-- The change of variables under dilation gives the lower bound used in the nullity proof. Inputs: S1,
map_smul_eq_inv_distribHaarChar_smul. -/
def step2 : Prop :=
  (2 : ℝ≥0∞)⁻¹ ^ ctx.dim * ctx.leb ctx.accessible ≤ ctx.slabMass

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∫⁻ r in Set.Icc (1 : ℝ) 2, ctx.leb {x | ctx.dilate r x ∈ ctx.accessible}) = 0 ∧ ctx.leb
    ctx.accessible = 0

theorem null_of_dilation (hzero : step1 ctx) (scale : step2 ctx) : conclusion ctx := by
  have productZero : (2 : ℝ≥0∞)⁻¹ ^ ctx.dim * ctx.leb ctx.accessible = 0 :=
    le_antisymm (le_trans scale (show ctx.slabMass ≤ 0 from hzero.le)) (bot_le)
  exact ⟨hzero, (mul_eq_zero.mp productZero).resolve_left (pow_ne_zero _ (by norm_num))⟩

open Set MeasureTheory in
/-- Tonelli on the dilation slab and the Haar determinant bound. The ray
hypothesis is the countability delivered by the accessible-endpoint construction. -/
theorem ofCountableRadialSections {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (F : Set E) (hF : MeasurableSet F)
    (fibres : ∀ x : E, {r ∈ Icc (1 : ℝ) 2 | r • x ∈ F}.Countable) :
    let ctx : Context E := ⟨F, (· • ·), μ, Module.finrank ℝ E⟩
    step1 ctx ∧ step2 ctx ∧ conclusion ctx := by
  let I := Icc (1 : ℝ) 2
  let m := volume.restrict I
  let B : Set (E × ℝ) := {p | p.2 • p.1 ∈ F}
  have hB : MeasurableSet B := hF.preimage (continuous_snd.smul continuous_fst).measurable
  have hnull : (μ.prod m) B = 0 := by
    apply Measure.measure_prod_null_of_ae_null hB
    apply Filter.Eventually.of_forall
    intro x
    change volume.restrict I {r : ℝ | r • x ∈ F} = 0
    rw [Measure.restrict_apply' measurableSet_Icc]
    rw [Set.inter_comm]
    exact (fibres x).measure_zero volume
  have total : (∫⁻ r, μ {x | r • x ∈ F} ∂m) = 0 := by
    rw [Measure.prod_apply_symm hB] at hnull
    exact hnull
  let d := Module.finrank ℝ E
  let w := (2 : ℝ≥0∞)⁻¹ ^ d
  have lower : w * μ F ≤ ∫⁻ r, μ {x | r • x ∈ F} ∂m := by
    have mass : m univ = 1 := by norm_num [m, I, Real.volume_Icc]
    calc
      w * μ F = ∫⁻ _ : ℝ, w * μ F ∂m := by simp [mass]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with r hr
        have hpos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
        change w * μ F ≤ μ ((r • ·) ⁻¹' F)
        rw [μ.addHaar_preimage_smul hpos.ne']
        apply mul_le_mul_left
        have hbound : ((2 : ℝ) ^ d)⁻¹ ≤ (r ^ d)⁻¹ :=
          inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hr.2 d)
        simpa [w, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hpos.le _)),
          ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow, ENNReal.inv_pow, d] using ENNReal.ofReal_le_ofReal hbound
  exact ⟨total, lower, null_of_dilation _ total lower⟩

end

end AttackOnStokes.Bridges.M6_6
