import Spine.Bridges.PhysicalGraph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FunProp

namespace AttackOnStokes.Bridges.SobolevChart

open Set Filter
open scoped Topology ContDiff Classical
noncomputable section

/-- Each Hilbert level is a native Stokes graph and its symmetric
projected bilinear source. The inverse is the admitted causal response. -/
structure Level (A F X : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X] where
  S : X ≃L[ℝ] A × F
  B : X →L[ℝ] X →L[ℝ] F
  L : X → X ≃L[ℝ] X
  differential : ∀ u v, L u v = M4_2.differential (M4_2.signedDuhamel S B) u v

namespace Level
variable {A F X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : Level A F X)

def graph (u : X) := u-M4_2.signedDuhamel p.S p.B u u
def heat := PhysicalGraph.heat p.S
def trace : X →L[ℝ] A := (ContinuousLinearMap.fst ℝ A F).comp p.S.toContinuousLinearMap
def admitted := {a : A | ∃ u, p.graph u = p.heat a}
def sectionMap (a : A) : X := if h : a ∈ p.admitted then Classical.choose h else 0
def response (a : A) : A →L[ℝ] X := (p.L (p.sectionMap a)).symm.toContinuousLinearMap.comp p.heat

omit [CompleteSpace X] in
theorem hit {a : A} (ha : a ∈ p.admitted) : p.graph (p.sectionMap a) = p.heat a := by
  simpa [sectionMap,ha] using Classical.choose_spec ha

omit [CompleteSpace X] in
theorem injective : Function.Injective p.graph :=
  PhysicalGraph.graphInjective _ (fun u x y h => (p.L u).injective ((p.differential u x).trans (h.trans (p.differential u y).symm)))

omit [CompleteSpace X] in
theorem trace_response (a h : A) : p.trace (p.response a h) = h := by
  let u := p.sectionMap a
  let v := p.response a h
  have inv : p.L u v = p.heat h := (p.L u).apply_symm_apply _
  rw [p.differential] at inv
  have tr := congrArg p.S inv
  change p.S (v-(M4_2.signedDuhamel p.S p.B u v + M4_2.signedDuhamel p.S p.B v u)) = p.S (p.S.symm (h,0)) at tr
  rw [map_sub,map_add,M4_2.signedDuhamel_forcing,M4_2.signedDuhamel_forcing,p.S.apply_symm_apply] at tr
  simpa [v,trace] using congrArg Prod.fst tr

omit [CompleteSpace X] in
theorem derivGraph (u : X) : HasFDerivAt p.graph (p.L u : X →L[ℝ] X) u := by
  let Q := M4_2.signedDuhamel p.S p.B
  have d := hasFDerivAt_id (𝕜 := ℝ) u
  convert d.sub (Q.hasFDerivAt_of_bilinear d d) using 1 <;> first | rfl | (ext v; exact p.differential u v)

/-- The selected section is the actual Banach local inverse on a data
neighborhood. Pointwise graph injectivity identifies branches on overlaps. -/
theorem localSection {a : A} (ha : a ∈ p.admitted) :
    p.admitted ∈ 𝓝 a ∧ ContDiffAt ℝ ∞ p.sectionMap a ∧ HasFDerivAt p.sectionMap (p.response a) a := by
  let u := p.sectionMap a
  let Q := M4_2.signedDuhamel p.S p.B
  have hg : ContDiffAt ℝ ∞ p.graph u := by change ContDiffAt ℝ ∞ (fun x => x-Q x x) u; fun_prop
  have der := p.derivGraph u
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let g := hg.localInverse der hn
  have hg' := hg.hasStrictFDerivAt' der hn
  have target : p.graph u = p.heat a := p.hit ha
  have eq : ∀ᶠ b in 𝓝 a, p.graph (g (p.heat b)) = p.heat b := by
    have ok : ∀ᶠ y in 𝓝 (p.heat a), p.graph (g y) = y := target ▸ hg'.eventually_right_inverse
    exact (p.heat.continuous.tendsto a).eventually ok
  have ok : p.admitted ∈ 𝓝 a := eq.mono (fun b hb => ⟨_,hb⟩)
  have agree : p.sectionMap =ᶠ[𝓝 a] g ∘ p.heat := by
    filter_upwards [ok,eq] with b hb he
    exact p.injective ((p.hit hb).trans he.symm)
  have sg : ContDiffAt ℝ ∞ g (p.heat a) := target ▸ hg.to_localInverse der hn
  have dg : HasFDerivAt g ((p.L u).symm : X →L[ℝ] X) (p.heat a) := target ▸ hg'.to_localInverse.hasFDerivAt
  exact ⟨ok,(sg.comp a p.heat.contDiff.contDiffAt).congr_of_eventuallyEq agree,
    (dg.comp a p.heat.hasFDerivAt).congr_of_eventuallyEq agree⟩

theorem openAdmitted : IsOpen p.admitted := isOpen_iff_mem_nhds.mpr (fun _ ha => (p.localSection ha).1)

end Level
end
end AttackOnStokes.Bridges.SobolevChart
