import HilbertXII.Dirichlet.Spine.Prime
import HilbertXII.Dirichlet.Spine.Combine

/-! Assemble (178) in the two modes of evaluation using the very same list. -/
noncomputable section
namespace HilbertXII.Dirichlet
open Filter
open scoped Topology

variable {l : ℕ} {C : Type*} [Fintype C]

theorem assemble_limit (M : ℕ) {W : Fin l → C → ℕ → ℂ} {U : Fin l → C → ℂ}
    (hw : ∀ j g, Tendsto (W j g) atTop (𝓝 (U j g))) (g : C) :
    Tendsto (fun X => assemble M (fun j t => W j t X) g) atTop (𝓝 (assemble M U g)) := by
  unfold assemble
  refine tendsto_const_nhds.add (tendsto_finsetSum _ (fun j _ => ?_))
  exact ((hw j g).sub ((tendsto_finsetSum _ (fun t _ => hw j t)).const_mul _)).const_mul _

theorem assemble_analytic (M : ℕ) {F : Fin l → C → ℂ → ℂ}
    (hf : ∀ j g, AnalyticAt ℂ (F j g) 1) (g : C) :
    AnalyticAt ℂ (fun s => assemble M (fun j t => F j t s) g) 1 := by
  unfold assemble
  have hc (z : ℂ) : AnalyticAt ℂ (fun _ : ℂ => z) 1 := analyticAt_const
  refine (hc _).add ?_
  apply Finset.analyticAt_fun_sum
  intro j _
  refine (hc _).mul ((hf j g).sub ((hc _).mul ?_))
  exact Finset.analyticAt_fun_sum _ (fun t _ => hf j t)

namespace PrimeIndex
variable (A : PrimeIndex) [CommGroup C]

def rightRow (cls : ℕ → C) (a : Fin l → Seed) (M : ℕ) (g : C) (s : ℂ) : ℂ :=
  assemble M (fun j t => A.rightSeries (Fintype.card C) (A.weights cls (a j) t) s) g

def cutRow (cls : ℕ → C) (a : Fin l → Seed) (b : ℕ → ℂ) (M : ℕ) (g : C) (X : ℕ) : ℂ :=
  assemble M (fun j t => (Fintype.card C : ℂ) * A.ordinary b (A.weights cls (a j) t) X) g

/-- The extension is a witness on a neighborhood, with a prescribed right-hand germ. -/
structure RowAtOne (cls : ℕ → C) (a : Fin l → Seed) (b : ℕ → ℂ) (M : ℕ)
    (v : C → ℂ) : Prop where
  ordinary : ∀ g, Tendsto (A.cutRow cls a b M g) atTop (𝓝 (v g))
  holomorphic : ∃ V : C → ℂ → ℂ, (∀ g, AnalyticAt ℂ (V g) 1) ∧
    (∀ g, V g 1 = v g) ∧
    ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re → ∀ g, V g s = A.rightRow cls a M g s

theorem assemble_boundary {cls : ℕ → C} {a : Fin l → Seed} {b : ℕ → ℂ}
    {U : Fin l → C → ℂ} (M : ℕ)
    (h : ∀ j g, A.Boundary (Fintype.card C) b (A.weights cls (a j) g) (U j g)) :
    A.RowAtOne cls a b M (assemble M U) := by
  refine ⟨assemble_limit M (W := fun j g X =>
    (Fintype.card C : ℂ) * A.ordinary b (A.weights cls (a j) g) X)
      (fun j g => (h j g).ordinary), ?_⟩
  choose F ha hv hr using (fun j g => (h j g).extendsAt)
  refine ⟨fun g s => assemble M (fun j t => F j t s) g, assemble_analytic M ha, ?_, ?_⟩
  · intro g
    simp only [hv]
  · have H : ∀ᶠ s in 𝓝 (1 : ℂ), ∀ j g, 1 < s.re →
        F j g s = A.rightSeries (Fintype.card C) (A.weights cls (a j) g) s :=
      eventually_all.mpr fun j => eventually_all.mpr fun g => hr j g
    filter_upwards [H] with s hs h₁ g
    have hh := fun j g => hs j g h₁
    simp only [rightRow, hh]

end PrimeIndex
end HilbertXII.Dirichlet
end
