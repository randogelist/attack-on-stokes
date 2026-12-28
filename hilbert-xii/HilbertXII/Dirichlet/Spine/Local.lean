import HilbertXII.Dirichlet.Spine.Prime

/-! Local arithmetic at the unramified primes. The two finite index sets
may have different sizes at different primes. -/
noncomputable section
namespace HilbertXII.Dirichlet
open Filter
open scoped IsMulCommutative

variable {K P C : Type*} [Field K] [Field P] [Algebra K P]
  [FiniteDimensional K P] [IsGalois K P] [CharZero P] [CommGroup C]

/-- Supply local reductions, never the projected row or a normal element. -/
structure LocalData (A : PrimeIndex) (cls : ℕ → C) (a : Seed)
    (π : (P ≃ₐ[K] P) →* C) (σ : ℕ → (P ≃ₐ[K] P))
    (E : IntermediateField K P) (ι : P →+* ℂ) (y : P) : Prop where
  root : ∃ ζ, DominantRoot a.n a.a (ι y) ζ
  bounded : ∃ R : ℝ, ∀ p, ‖a.D p‖ ≤ R
  project : ∀ᶠ p in atTop, cls p = π (σ p)
  residues : ∀ᶠ p in atTop, ∃ (i j : ℕ)
    (D : FrobeniusData K P (Fin (i+1)) (Fin (j+1)) E (σ p) y a.n (A.Q p % a.n)),
    D.Q = A.Q p ∧ ι D.a = a.a ∧ a.D p = ι D.coefficient

theorem LocalData.comparison {A : PrimeIndex} {cls : ℕ → C} {a : Seed}
    {π : (P ≃ₐ[K] P) →* C} {σ : ℕ → (P ≃ₐ[K] P)}
    {E : IntermediateField K P} {ι : P →+* ℂ} {y : P}
    (h : LocalData A cls a π σ E ι y) :
    A.Comparison cls a π σ (fun τ => ι (τ y)) (ι y) := by
  refine ⟨h.root, h.bounded, h.project, ?_⟩
  filter_upwards [h.residues] with p hp
  obtain ⟨i, j, D, _, _, hD⟩ := hp
  rw [hD]
  exact embedded_local_mean ι D

end HilbertXII.Dirichlet
end
