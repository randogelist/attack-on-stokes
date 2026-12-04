import Spine.Bridges.O5_TranslationRegularisation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular

/-! # O5: native torus and Euclidean regularization

The original Space.translate and Space.μ determine the operators.
The periodic quotient is coordinatewise reduction modulo one; the
whole-space quotient is the identity. Both use the same normalized
even Euclidean bump and retain the original physical measures.

Translation of compact smooth tests commutes with the actual dx in
DimensionalEnergyPath. Weak derivative and divergence pairings are
preserved by averaging, using the adjoint of the physical translation.

The weak derivative pair relation below explicitly restricts to
tests with L² test and derivative. Completeness of these tests and
the identification with the Fourier gradient charge are separate
analytic obligations. Mollification does not give compact support
for arbitrary whole-space fields; admissible cross-testing still
requires a solenoidal approximation at spatial infinity.

Source candidate only: no native build or admission is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators ContDiff
open D3_QFB.EnergyPath

noncomputable section

def torusCover (d : ℕ) : Vec d →+ UnitAddTorus (Fin d) where
  toFun y i := (y i : AddCircle (1:ℝ))
  map_zero' := by
    ext i
    exact AddCircle.coe_zero 1
  map_add' x y := by
    ext i
    exact AddCircle.coe_add 1 (x i) (y i)

theorem torusCover_continuous (d : ℕ) : Continuous (torusCover d) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1:ℝ)).comp
    (EuclideanSpace.proj i : Vec d →L[ℝ] ℝ).continuous

def euclideanCover (d : ℕ) : Vec d →+ Vec d := AddMonoidHom.id _

theorem euclideanCover_continuous (d : ℕ) : Continuous (euclideanCover d) :=
  continuous_id

/-- The quotient acts by precisely the translations of the native
physical model, not an isomorphic replacement of its fields. -/
theorem torusCover_translate (d : ℕ) (x : UnitAddTorus (Fin d)) (y : Vec d) :
    (periodic d).translate x y = torusCover d y + x := by
  ext i
  exact add_comm _ _

theorem euclideanCover_translate (d : ℕ) (x y : Vec d) :
    (euclidean d).translate x y = euclideanCover d y + x := add_comm _ _

local instance periodicPhysicalHaar (d : ℕ) :
    Measure.IsAddHaarMeasure (periodic d).μ := by
  change Measure.IsAddHaarMeasure (Measure.pi (fun _ : Fin d =>
    (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))))
  infer_instance

local instance euclideanPhysicalHaar (d : ℕ) :
    Measure.IsAddHaarMeasure (euclidean d).μ := by
  change Measure.IsAddHaarMeasure (volume : Measure (Vec d))
  infer_instance

section Regularizer

variable {G E : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [R1Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    (μ : Measure G) [IsAddLeftInvariant μ]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {d : ℕ} (q : Vec d →+ G) (hq : Continuous q)

/-- Same normalized bump on the Euclidean cover of either domain. -/
def nativeMollifier (N : ℕ) : Lp E p μ →L[ℝ] Lp E p μ :=
  bumpAverageL (volume : Measure (Vec d)) (physicalTranslation μ p q)
    (physicalTranslation_continuous μ p q hq hp)
    (physicalTranslation_norm μ p q) N

theorem nativeMollifier_norm_le (N : ℕ) :
    ‖nativeMollifier (E:=E) μ p hp q hq N‖ ≤ 1 :=
  bumpAverageL_norm_le _ _ _ _ _

theorem nativeMollifier_strong_tendsto (u : Lp E p μ) :
    Tendsto (fun N => nativeMollifier μ p hp q hq N u) atTop (𝓝 u) :=
  bumpAverage_strong_tendsto _ _ _ _ (physicalTranslation_zero μ p q) u

theorem nativeMollifier_squared_tendsto (u : Lp E p μ) :
    Tendsto (fun N => nativeMollifier μ p hp q hq N
      (nativeMollifier μ p hp q hq N u)) atTop (𝓝 u) :=
  square_strong_tendsto (nativeMollifier μ p hp q hq) 1 zero_le_one
    (nativeMollifier_norm_le μ p hp q hq)
    (nativeMollifier_strong_tendsto μ p hp q hq) u

theorem nativeMollifier_time_tendsto {A : Type*} [MeasurableSpace A]
    (τ : Measure A) (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (u : Lp (Lp E p μ) r τ) :
    Tendsto (fun N => (nativeMollifier μ p hp q hq N).compLpL r τ u)
      atTop (𝓝 u) :=
  strong_tendsto_compLpL τ r hr (nativeMollifier μ p hp q hq) 1 zero_le_one
    (nativeMollifier_norm_le μ p hp q hq)
    (nativeMollifier_strong_tendsto μ p hp q hq) u

end Regularizer

/-- Actual periodic physical measure, not an arbitrary Haar scaling. -/
def torusMollifier (d : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (N : ℕ) :
    Lp E p (periodic d).μ →L[ℝ] Lp E p (periodic d).μ :=
  nativeMollifier (periodic d).μ p hp (torusCover d) (torusCover_continuous d) N

/-- Actual full-volume Euclidean physical measure. -/
def euclideanMollifier (d : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (N : ℕ) :
    Lp E p (euclidean d).μ →L[ℝ] Lp E p (euclidean d).μ :=
  nativeMollifier (euclidean d).μ p hp (euclideanCover d)
    (euclideanCover_continuous d) N

theorem torusMollifier_approx (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : Lp E p (periodic d).μ) :
    (∀ N, ‖torusMollifier d E p hp N‖ ≤ 1) ∧
      Tendsto (fun N => torusMollifier d E p hp N u) atTop (𝓝 u) :=
  ⟨nativeMollifier_norm_le _ _ _ _ _,
    nativeMollifier_strong_tendsto _ _ _ _ _ u⟩

theorem euclideanMollifier_approx (d : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : Lp E p (euclidean d).μ) :
    (∀ N, ‖euclideanMollifier d E p hp N‖ ≤ 1) ∧
      Tendsto (fun N => euclideanMollifier d E p hp N u) atTop (𝓝 u) :=
  ⟨nativeMollifier_norm_le _ _ _ _ _,
    nativeMollifier_strong_tendsto _ _ _ _ _ u⟩

section TestTranslation

variable {d : ℕ} {G : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (M : Space d G)
    (q : Vec d →+ G) (htrans : ∀ x y, M.translate x y = q y + x)

def shiftTest {F : Type*} (y : Vec d) (φ : G → F) : G → F :=
  fun x => φ (q y + x)

/-- Translation preserves the native compact smooth test condition. -/
theorem shiftTest_admissible {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y : Vec d) (φ : G → F) (hφ : test M φ) :
    test M (shiftTest q y φ) := by
  refine ⟨?_,?_⟩
  · exact hφ.1.comp_homeomorph (Homeomorph.addLeft (q y))
  · intro x
    have H := hφ.2 (q y+x)
    have he : (fun z => shiftTest q y φ (M.translate x z)) =
        (fun z => φ (M.translate (q y+x) z)) := by
      funext z
      simp only [shiftTest,htrans]
      congr 1
      abel
    rw [he]
    exact H

/-- Exact commutation for the native directional derivative, without
a smoothness assumption (deriv is applied to equal functions). -/
theorem dx_shiftTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y : Vec d) (φ : G → F) (i : Fin d) :
    dx M (shiftTest q y φ) i = shiftTest q y (dx M φ i) := by
  funext x
  unfold dx shiftTest
  have he : (fun s : ℝ => φ (q y + M.translate x
        (s • EuclideanSpace.single i 1))) =
      (fun s : ℝ => φ (M.translate (q y+x)
        (s • EuclideanSpace.single i 1))) := by
    funext s
    simp only [htrans]
    congr 1
    abel
  rw [he]

theorem testGradient_shiftTest (y : Vec d) (φ : G → ℝ) :
    testGradient M (shiftTest q y φ) =
      shiftTest q y (testGradient M φ) := by
  funext x
  simp only [testGradient,dx_shiftTest M q htrans,shiftTest]

theorem testLaplacian_shiftTest (y : Vec d) (φ : G → Vec d) :
    testLaplacian M (shiftTest q y φ) =
      shiftTest q y (testLaplacian M φ) := by
  funext x
  simp only [testLaplacian,dx_shiftTest M q htrans,shiftTest]

theorem shiftTest_solenoidal (y : Vec d) (φ : G → Vec d)
    (hφ : ∀ x, ∑ i : Fin d,dx M φ i x i = 0) :
    ∀ x, ∑ i : Fin d,dx M (shiftTest q y φ) i x i = 0 := by
  intro x
  simpa only [dx_shiftTest M q htrans,shiftTest] using hφ (q y+x)

variable [IsAddLeftInvariant M.μ]
    [R1Space G] [BorelSpace G] [MeasurableAdd₂ G]
    [M.μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure M.μ]

theorem shiftTest_memLp {F : Type*} [NormedAddCommGroup F]
    (p : ℝ≥0∞) (y : Vec d) (φ : G → F) (hφ : MemLp φ p M.μ) :
    MemLp (shiftTest q y φ) p M.μ :=
  hφ.comp_measurePreserving (measurePreserving_add_left M.μ (q y))

theorem shiftTest_toLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (y : Vec d) (φ : G → F) (hφ : MemLp φ 2 M.μ) :
    physicalTranslation M.μ 2 q y (hφ.toLp φ) =
      (shiftTest_memLp M q 2 y φ hφ).toLp (shiftTest q y φ) :=
  Lp.toLp_compMeasurePreserving hφ (measurePreserving_add_left M.μ (q y))

/-- Distributional derivative relation on L² classes using the actual
native test family. No unbounded derivative on all of L² is defined. -/
def weakDerivativePair (i : Fin d) (u g : Field M) : Prop :=
  ∀ (φ : G → Vec d), test M φ →
    ∀ (hφ : MemLp φ 2 M.μ) (hD : MemLp (dx M φ i) 2 M.μ),
      ⟪g,hφ.toLp φ⟫_ℝ = -⟪u,hD.toLp (dx M φ i)⟫_ℝ

/-- Derivatives commute distributionally with the physical translation. -/
theorem weakDerivativePair_translate (i : Fin d) (u g : Field M)
    (h : weakDerivativePair M i u g) (y : Vec d) :
    weakDerivativePair M i (physicalTranslation M.μ 2 q y u)
      (physicalTranslation M.μ 2 q y g) := by
  intro φ ht hφ hD
  have hφ' := shiftTest_memLp M q 2 (-y) φ hφ
  have hD' : MemLp (dx M (shiftTest q (-y) φ) i) 2 M.μ := by
    rw [dx_shiftTest M q htrans]
    exact shiftTest_memLp M q 2 (-y) (dx M φ i) hD
  have H := h (shiftTest q (-y) φ)
    (shiftTest_admissible M q htrans (-y) φ ht) hφ' hD'
  have he : physicalTranslation M.μ 2 q (-y) (hD.toLp (dx M φ i)) =
      hD'.toLp (dx M (shiftTest q (-y) φ) i) := by
    rw [shiftTest_toLp M q]
    congr 1
    exact (dx_shiftTest M q htrans (-y) φ i).symm
  rw [physicalTranslation_inner,physicalTranslation_inner,
    shiftTest_toLp M q,he]
  exact H

/-- Each weak derivative pair is a closed constraint in the product
energy space, independent of the chosen L² representatives. -/
theorem weakDerivativePair_closed (i : Fin d) :
    IsClosed {z : Field M × Field M | weakDerivativePair M i z.1 z.2} := by
  let I := {φ : G → Vec d // test M φ}
  have he : {z : Field M × Field M | weakDerivativePair M i z.1 z.2} =
      ⋂ φ : I, ⋂ hφ : MemLp φ.1 2 M.μ, ⋂ hD : MemLp (dx M φ.1 i) 2 M.μ,
        {z | ⟪z.2,hφ.toLp φ.1⟫_ℝ = -⟪z.1,hD.toLp (dx M φ.1 i)⟫_ℝ} := by
    ext z
    simp only [mem_setOf_eq,mem_iInter,weakDerivativePair]
    constructor
    · intro h φ
      exact h φ.1 φ.2
    · intro h φ ht
      exact h ⟨φ,ht⟩
  rw [he]
  exact isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hD =>
    isClosed_eq (continuous_snd.inner continuous_const)
      (continuous_fst.inner continuous_const).neg

/-- Translate the actual weak divergence test, as used in the
physical prefix graph. -/
def weakDivergencePair (u : Field M) : Prop :=
  ∀ φ : G → ℝ, test M φ →
    ∀ hφ : MemLp (testGradient M φ) 2 M.μ,
      ⟪u,hφ.toLp (testGradient M φ)⟫_ℝ = 0

theorem weakDivergencePair_translate (u : Field M)
    (h : weakDivergencePair M u) (y : Vec d) :
    weakDivergencePair M (physicalTranslation M.μ 2 q y u) := by
  intro φ ht hφ
  have hφ' : MemLp (testGradient M (shiftTest q (-y) φ)) 2 M.μ := by
    rw [testGradient_shiftTest M q htrans]
    exact shiftTest_memLp M q 2 (-y) _ hφ
  have he : physicalTranslation M.μ 2 q (-y) (hφ.toLp (testGradient M φ)) =
      hφ'.toLp (testGradient M (shiftTest q (-y) φ)) := by
    rw [shiftTest_toLp M q]
    congr 1
    exact (testGradient_shiftTest M q htrans (-y) φ).symm
  rw [physicalTranslation_inner,he]
  exact h _ (shiftTest_admissible M q htrans (-y) φ ht) hφ'

variable (hq : Continuous q)

/-- The regularizer's action on each L² test pairing is its actual
Bochner average. This avoids applying an unbounded derivative to
the Bochner integral itself. -/
theorem nativeMollifier_inner (N : ℕ) (u z : Field M) :
    ⟪nativeMollifier M.μ 2 (by norm_num) q hq N u,z⟫_ℝ =
      ∫ y : Vec d, (shrinkingBump (Vec d) N).normed volume y *
        ⟪physicalTranslation M.μ 2 q y u,z⟫_ℝ := by
  let T := physicalTranslation (E:=Vec d) M.μ 2 q
  let ρ := (shrinkingBump (Vec d) N).normed volume
  have hi : Integrable (fun y : Vec d => ρ y • T y u) volume :=
    bumpAverage_integrand volume T
      (physicalTranslation_continuous M.μ 2 q hq (by norm_num))
      (physicalTranslation_norm M.μ 2 q) N u
  change ⟪bumpAverageL volume T _ _ N u,z⟫_ℝ = _
  rw [bumpAverageL_apply]
  calc
    _ = ⟪z,∫ y : Vec d,ρ y • T y u⟫_ℝ := real_inner_comm _ _
    _ = ∫ y : Vec d,⟪z,ρ y • T y u⟫_ℝ := (integral_inner hi z).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        rw [real_inner_smul_right,real_inner_comm z]
        rfl

/-- Weak differentiation survives the actual symmetric regularization. -/
theorem weakDerivativePair_mollify (N : ℕ) (i : Fin d) (u g : Field M)
    (h : weakDerivativePair M i u g) :
    weakDerivativePair M i
      (nativeMollifier M.μ 2 (by norm_num) q hq N u)
      (nativeMollifier M.μ 2 (by norm_num) q hq N g) := by
  intro φ ht hφ hD
  rw [nativeMollifier_inner M q hq,nativeMollifier_inner M q hq,
    ← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have H := weakDerivativePair_translate M q htrans i u g h y φ ht hφ hD
  rw [H,mul_neg]

/-- Solenoidality in the actual native weak test pair relation survives
the same regularization, on every dimension and both domains. -/
theorem weakDivergencePair_mollify (N : ℕ) (u : Field M)
    (h : weakDivergencePair M u) :
    weakDivergencePair M (nativeMollifier M.μ 2 (by norm_num) q hq N u) := by
  intro φ ht hφ
  rw [nativeMollifier_inner M q hq]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun y => by
    rw [weakDivergencePair_translate M q htrans u h y φ ht hφ,mul_zero]

end TestTranslation

/-- Native periodic divergence and weak derivative pair preservation. -/
theorem torusMollifier_preserves_pairs (d N : ℕ) (i : Fin d)
    (u g : Field (periodic d))
    (h : weakDerivativePair (periodic d) i u g)
    (hs : weakDivergencePair (periodic d) u) :
    weakDerivativePair (periodic d) i
      (torusMollifier d (Vec d) 2 (by norm_num) N u)
      (torusMollifier d (Vec d) 2 (by norm_num) N g) ∧
    weakDivergencePair (periodic d)
      (torusMollifier d (Vec d) 2 (by norm_num) N u) :=
  ⟨weakDerivativePair_mollify (periodic d) (torusCover d)
    (torusCover_translate d) (torusCover_continuous d) N i u g h,
    weakDivergencePair_mollify (periodic d) (torusCover d)
    (torusCover_translate d) (torusCover_continuous d) N u hs⟩

/-- Native whole-space divergence and weak derivative pair preservation. -/
theorem euclideanMollifier_preserves_pairs (d N : ℕ) (i : Fin d)
    (u g : Field (euclidean d))
    (h : weakDerivativePair (euclidean d) i u g)
    (hs : weakDivergencePair (euclidean d) u) :
    weakDerivativePair (euclidean d) i
      (euclideanMollifier d (Vec d) 2 (by norm_num) N u)
      (euclideanMollifier d (Vec d) 2 (by norm_num) N g) ∧
    weakDivergencePair (euclidean d)
      (euclideanMollifier d (Vec d) 2 (by norm_num) N u) :=
  ⟨weakDerivativePair_mollify (euclidean d) (euclideanCover d)
    (euclideanCover_translate d) (euclideanCover_continuous d) N i u g h,
    weakDivergencePair_mollify (euclidean d) (euclideanCover d)
    (euclideanCover_translate d) (euclideanCover_continuous d) N u hs⟩

#check @torusMollifier_preserves_pairs
#check @euclideanMollifier_preserves_pairs
#check @torusMollifier_approx
#check @euclideanMollifier_approx
#check @nativeMollifier_time_tendsto
#check @dx_shiftTest
#check @weakDerivativePair_translate
#check @weakDerivativePair_closed
#check @weakDivergencePair_translate

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
