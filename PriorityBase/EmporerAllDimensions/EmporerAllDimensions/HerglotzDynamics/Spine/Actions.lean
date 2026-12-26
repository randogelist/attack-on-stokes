import EmporerAllDimensions.HerglotzDynamics.main
import Mathlib.Logic.Denumerable

/-! A fixed representation of every countable discrete monoid action.
The right shift of the row index represents a left action on states.
The monoid need not be commutative or cancellative. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open Topology

namespace Rows

variable {M : Type*} [Monoid M] (p : M × ℕ ≃ ℕ)

def translate (g : M) (a : Cube) : Cube :=
  fun k => a (p ((p.symm k).1 * g, (p.symm k).2))

theorem translate_continuous (g : M) : Continuous (translate p g) :=
  continuous_pi fun k => continuous_apply (p ((p.symm k).1 * g, (p.symm k).2))

theorem translate_one (a : Cube) : translate p 1 a = a := by
  funext k
  simp [translate]

theorem translate_mul (g h : M) (a : Cube) :
    translate p (g * h) a = translate p g (translate p h a) := by
  funext k
  simp [translate, mul_assoc]

def act (g : M) (F : Model) : Model :=
  chart (translate p g (chart.symm F))

theorem act_chart (g : M) (a : Cube) : act p g (chart a) = chart (translate p g a) := by
  rw [act, chart.symm_apply_apply]

theorem act_one (F : Model) : act p 1 F = F := by
  rw [act, translate_one, chart.apply_symm_apply]

theorem act_mul (g h : M) (F : Model) : act p (g*h) F = act p g (act p h F) := by
  simp only [act, chart.symm_apply_apply, translate_mul]

theorem act_continuous (g : M) : Continuous (act p g) :=
  chart.continuous.comp ((translate_continuous p g).comp chart.symm.continuous)

def identityRow (a : Cube) : Cube := fun i => a (p (1,i))

theorem identityRow_continuous : Continuous (identityRow p) :=
  continuous_pi fun i => continuous_apply (p (1,i))

variable {X : Type*} [TopologicalSpace X]

def orbitCode (b : X → Cube) (T : M → X → X) (x : X) : Cube :=
  fun k => b (T (p.symm k).1 x) (p.symm k).2

theorem orbit_embedding {b : X → Cube} (hb : IsEmbedding b)
    {T : M → X → X} (hc : ∀ g, Continuous (T g)) (h1 : ∀ x, T 1 x = x) :
    IsEmbedding (orbitCode p b T) := by
  refine IsEmbedding.of_comp ?_ (identityRow_continuous p) ?_
  · apply continuous_pi
    intro k
    exact (continuous_apply (p.symm k).2).comp (hb.continuous.comp (hc (p.symm k).1))
  · have he : identityRow p ∘ orbitCode p b T = b := by
      funext x i
      simp [Function.comp, identityRow, orbitCode, h1]
    rw [he]
    exact hb

theorem orbit_equivariant (b : X → Cube) {T : M → X → X}
    (hm : ∀ g h x, T (g*h) x = T g (T h x)) (g : M) (x : X) :
    translate p g (orbitCode p b T x) = orbitCode p b T (T g x) := by
  funext k
  simp [translate, orbitCode, hm]

theorem universal [T3Space X] [SecondCountableTopology X]
    (T : M → X → X) (hc : ∀ g, Continuous (T g))
    (h1 : ∀ x, T 1 x = x) (hm : ∀ g h x, T (g*h) x = T g (T h x)) :
    ∃ e : X → Model, IsEmbedding e ∧ ∀ g x, act p g (e x) = e (T g x) := by
  obtain ⟨b, hb⟩ := cube_embedding X
  refine ⟨chart ∘ orbitCode p b T, chart.isEmbedding.comp (orbit_embedding p hb hc h1), ?_⟩
  intro g x
  exact (act_chart p g (orbitCode p b T x)).trans (congrArg chart (orbit_equivariant p b hm g x))

end Rows

/-- Choose the action before choosing the space or the dynamical system. -/
theorem countable_actions (M : Type*) [Monoid M] [Countable M] :
    ∃ S : M → Model → Model,
      (∀ g, Continuous (S g)) ∧ (∀ F, S 1 F = F) ∧
      (∀ g h F, S (g*h) F = S g (S h F)) ∧
      ∀ (X : Type*) [TopologicalSpace X] [T3Space X] [SecondCountableTopology X]
        (T : M → X → X), (∀ g, Continuous (T g)) → (∀ x, T 1 x = x) →
        (∀ g h x, T (g*h) x = T g (T h x)) →
        ∃ e : X → Model, IsEmbedding e ∧ ∀ g x, S g (e x) = e (T g x) := by
  obtain ⟨p⟩ : Nonempty (M × ℕ ≃ ℕ) := inferInstance
  refine ⟨Rows.act p, Rows.act_continuous p, Rows.act_one p, Rows.act_mul p, ?_⟩
  intro X _ _ _ T hc h1 hm
  exact Rows.universal p T hc h1 hm

#print axioms countable_actions

end EmporerAllDimensions.HerglotzDynamics
end
