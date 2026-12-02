import Mathlib.Tactic.Positivity
import Spine.Bridges.M6_5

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
    le_antisymm (le_trans scale (show ctx.slabMass ≤ 0 from hzero.le)) (zero_le _)
  exact ⟨hzero, (mul_eq_zero.mp productZero).resolve_left (by positivity)⟩

end

end AttackOnStokes.Bridges.M6_6
