import HilbertXII.Dirichlet.Spine.Decay
import HilbertXII.Dirichlet.Spine.Local
import HilbertXII.Dirichlet.Spine.Family
import HilbertXII.Dirichlet.Spine.Seeds
import HilbertXII.Dirichlet.Spine.Descent
import HilbertXII.Dirichlet.Spine.Margin
import HilbertXII.Dirichlet.Spine.Examples

/-! Hilbert XII, BX102–BX110. Work target for the prime-series route.
The number-theory inputs are hypotheses. No logarithmic independence
conjecture or assumed generator occurs in the construction. -/
noncomputable section
namespace HilbertXII.Dirichlet
open scoped IsMulCommutative

variable {K H P : Type*} [Field K] [Field H] [Field P]
  [Algebra K H] [Algebra K P] [Algebra H P] [IsScalarTower K H P]
  [FiniteDimensional K H] [FiniteDimensional K P] [FiniteDimensional H P]
  [IsGalois K P] [IsGalois H P] [IsAbelianGalois K H] [CharZero H] [CharZero P]

/-- Equations (176)–(179) and the mixed-trace test of BX96.
The abstract ray class group is identified with Gal(H/K) for this attachment.
The public formulas rightRow and cutRow work for any finite abelian group.
The seed span can be obtained from radical_span and seed_span. -/
theorem dirichlet_normal_ray {l M : ℕ}
    (A : PrimeIndex) (cls : ℕ → (H ≃ₐ[K] H)) (a : Fin l → Seed)
    (σ : ℕ → (P ≃ₐ[K] P)) (π : (P ≃ₐ[K] P) →* (H ≃ₐ[K] H))
    (hπ : Function.Surjective π)
    (hc : ∀ (τ : P ≃ₐ[K] P) (x : H), τ (algebraMap H P x) = algebraMap H P (π τ x))
    (ιP : P →+* ℂ) (ι : H →+* ℂ) (hι : ∀ x : H, ιP (algebraMap H P x) = ι x)
    (E : IntermediateField K P) (y : Fin l → P)
    (law : A.PrimeLaw σ) (hb : HasSum dyadic logTwo⁻¹)
    (hloc : ∀ j, LocalData A cls (a j) π σ E ιP (y j))
    (hspan : Submodule.span K (Set.range y) = ⊤)
    (hd : DigitBounds M (Module.finrank H P)
      (fun j => orbit K ι (normalizedTrace K H P (y j)))) :
    let x := fun j => normalizedTrace K H P (y j)
    let z := generator K M x
    (∀ j g, A.Boundary (Fintype.card (H ≃ₐ[K] H)) dyadic (A.weights cls (a j) g)
      (orbit K ι (x j) g)) ∧
    A.RowAtOne cls a dyadic M (orbit K ι z) ∧
    Algebra.trace K H z = 1 ∧
    LinearIndependent K (fun g : H ≃ₐ[K] H => g z) ∧
    IntermediateField.adjoin K ({z} : Set H) = ⊤ ∧
    (∀ χ, mode χ (orbit K ι z) ≠ 0) ∧
    (∀ (w : H) (t : H ≃ₐ[K] H),
      (∑ g : H ≃ₐ[K] H, ι (g w) * orbit K ι z (g * t)) =
        ι (algebraMap K H (Algebra.trace K H (w * t z)))) ∧
    (∀ (L : IntermediateField K H) [IsGalois K L],
      IntermediateField.adjoin K ({algebraMap L H (Algebra.trace L H z)} : Set H) = L ∧
      Algebra.trace K L (Algebra.trace L H z) = 1 ∧
      ∃ c : Module.Basis (L ≃ₐ[K] L) K L, ∀ τ : L ≃ₐ[K] L, c τ = τ (Algebra.trace L H z)) := by
  intro x z
  have hor : orbit K ι z = assemble M (fun j => orbit K ι (x j)) := generator_orbit ι M x
  have hrows : ∀ j g, A.Boundary (Fintype.card (H ≃ₐ[K] H)) dyadic
      (A.weights cls (a j) g) (orbit K ι (x j) g) := by
    intro j g
    have hr := A.seed_boundary law hb (hloc j).comparison g
    rw [fiberAvg_eq_orbit π hπ hc ιP ι hι g (y j)] at hr
    exact hr
  have hs : Submodule.span K (Set.range x) = ⊤ := normalizedTrace_span K H y hspan
  have ht : Algebra.trace K H z = 1 := trace_generator ι M x
  have hn := generator_independent ι x hs hd
  refine ⟨hrows, ?_, ht, hn, normal_adjoin z hn, ?_, mixed_trace ι z, ?_⟩
  · rw [hor]
    exact A.assemble_boundary M hrows
  · rw [hor]
    exact all_modes hd (detects_each_mode ι x hs)
  · intro L hL
    exact normal_descent z hn ht L

end HilbertXII.Dirichlet
end
