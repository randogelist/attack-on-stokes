import HilbertXII.Dirichlet.main
import HilbertXII.Reductions.Spine.Rational
import HilbertXII.Reductions.Spine.PrimeLaw
import HilbertXII.Reductions.Spine.Basis
import HilbertXII.Reductions.Spine.PowerTest
import HilbertXII.Reductions.Spine.Separation
import HilbertXII.Reductions.Spine.Sextic
import HilbertXII.Reductions.Spine.Degree

/-! Hilbert XII · BX111–BX124. Work endpoint for the retained abelian tower.
The analytic and arithmetic input obligations are visible below. No use
of logarithm independence, a prescribed normal generator or a radix bound. -/

noncomputable section
namespace HilbertXII.Reductions
open HilbertXII.Dirichlet
open scoped IsMulCommutative

section Assembly

variable {K H P : Type*} [Field K] [Field H] [Field P]
  [Algebra K H] [Algebra K P] [Algebra H P] [IsScalarTower K H P]
  [FiniteDimensional K H] [FiniteDimensional K P] [FiniteDimensional H P]
  [IsAbelianGalois K P] [IsGalois H P] [IsAbelianGalois K H] [CharZero H] [CharZero P]

/-- The arithmetic attachment is a compatible tower, embedded orbit and
one local comparison for each seed. The Euler and scalar conditions
supply both kinds of boundary evaluation at one. -/
theorem retained_boundary {l : ℕ} {I : Type*} [Fintype I]
    (A : PrimeIndex) (cls : ℕ → (H ≃ₐ[K] H)) (a : Fin l → Seed)
    (σ : ℕ → (P ≃ₐ[K] P)) (π : (P ≃ₐ[K] P) →* (H ≃ₐ[K] H))
    (hπ : Function.Surjective π)
    (hc : ∀ (τ : P ≃ₐ[K] P) (x : H), τ (algebraMap H P x) = algebraMap H P (π τ x))
    (ιP : P →+* ℂ) (ι : H →+* ℂ) (hι : ∀ x : H, ιP (algebraMap H P x) = ι x)
    (y : Fin l → P)
    (D : EulerData A σ I) (hw : Mellin.WindowApproximation)
    (hd : DyadicIntegral)
    (hloc : ∀ j, SinglePlaceData A cls (a j) π σ (fun τ => ιP (τ (y j))) (ιP (y j))) :
    ∀ j g, A.Boundary (Fintype.card (H ≃ₐ[K] H)) dyadic (A.weights cls (a j) g)
      (orbit K ι (normalizedTrace K H P (y j)) g) := by
  intro j g
  have h := A.seed_boundary (D.primeLaw hw (normal_convergence A)) (dyadic_hasSum hd) (hloc j).comparison g
  rw [fiberAvg_eq_orbit π hπ hc ιP ι hι g (y j)] at h
  exact h

variable {l : ℕ} {Ω Δ J R κ : Type*} [Fintype Δ] [CommGroup J] [Fintype J]
    [CommRing R] [Field κ]

/-- BX119. For field generation the labels only have to detect each
nonidentity translation. This allows omissions among nontrivial modes. -/
theorem marked_primitive (ι : H →+* ℂ) (x : Fin l → H)
    (label : ((H ≃ₐ[K] H) →* ℂˣ) → Ω) (seed : Fin l → Ω)
    (M : MarkerData (fun i => orbit K ι (x i)) label seed Δ J R κ)
    (hi : Function.Injective seed)
    (hsep : ∀ t : H ≃ₐ[K] H, t ≠ 1 → ∃ χ : (H ≃ₐ[K] H) →* ℂˣ,
      χ t ≠ 1 ∧ ∃ i, label χ = seed i) :
    Algebra.trace K H (generator K 1 x) = 1 ∧
    IntermediateField.adjoin K ({generator K 1 x} : Set H) = ⊤ := by
  refine ⟨trace_generator ι 1 x, adjoin_of_separation ι _ ?_⟩
  rw [generator_orbit]
  exact sparse_separates M.support hi hsep

/-- BX111–119. With one seed for every required label, (198) gives a
trace-one normal generator. The label data consist of a residue model
and a fiber formula. No Fourier nonvanishing hypothesis is used. -/
theorem marked_normal_ray {I : Type*} [Fintype I]
    (A : PrimeIndex) (cls : ℕ → (H ≃ₐ[K] H)) (a : Fin l → Seed)
    (σ : ℕ → (P ≃ₐ[K] P)) (π : (P ≃ₐ[K] P) →* (H ≃ₐ[K] H))
    (hπ : Function.Surjective π)
    (hc : ∀ (τ : P ≃ₐ[K] P) (x : H), τ (algebraMap H P x) = algebraMap H P (π τ x))
    (ιP : P →+* ℂ) (ι : H →+* ℂ) (hι : ∀ x : H, ιP (algebraMap H P x) = ι x)
    (y : Fin l → P)
    (D : EulerData A σ I) (hw : Mellin.WindowApproximation)
    (hd : DyadicIntegral)
    (hloc : ∀ j, SinglePlaceData A cls (a j) π σ (fun τ => ιP (τ (y j))) (ιP (y j)))
    (label : ((H ≃ₐ[K] H) →* ℂˣ) → Ω) (seed : Fin l → Ω)
    (M : MarkerData (fun i => orbit K ι (normalizedTrace K H P (y i))) label seed Δ J R κ)
    (hi : Function.Injective seed)
    (hcover : ∀ χ, χ ≠ 1 → ∃ i, label χ = seed i) :
    let x := fun i => normalizedTrace K H P (y i)
    let z := generator K 1 x
    (∀ i g, A.Boundary (Fintype.card (H ≃ₐ[K] H)) dyadic (A.weights cls (a i) g)
      (orbit K ι (x i) g)) ∧
    A.RowAtOne cls a dyadic 1 (orbit K ι z) ∧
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
  have hrows := retained_boundary A cls a σ π hπ hc ιP ι hι y D hw hd hloc
  have hor : orbit K ι z = assemble 1 (fun j => orbit K ι (x j)) := generator_orbit ι 1 x
  have hall : ∀ χ, mode χ (orbit K ι z) ≠ 0 := by
    rw [hor]
    exact sparse_full M.support hi hcover
  have hlin := normal_of_modes ι z hall
  have htr : Algebra.trace K H z = 1 := trace_generator ι 1 x
  refine ⟨hrows, ?_, htr, hlin, normal_adjoin z hlin, hall, mixed_trace ι z, ?_⟩
  · rw [hor]
    exact A.assemble_boundary 1 hrows
  · intro L hL
    exact normal_descent z hlin htr L

end Assembly

section Optimal

variable {K H Ω : Type*} [Field K] [Field H] [Algebra K H]
  [FiniteDimensional K H] [IsAbelianGalois K H]

/-- At the count of (201), choose labels first. Any subsequent
realization with the exact support of BX117 generates H. -/
theorem optimal_primitive_labels (ι : H →+* ℂ) (J : Subgroup (H ≃ₐ[K] H))
    (q : (J →* ℂˣ) → Ω) (hp : ∀ ψ φ, q ψ = q φ → ∃ k : ℕ, ψ = φ ^ k) :
    ∃ seed : Fin (max 1 (dualRank J)) → Ω, Function.Injective seed ∧
      ∀ x : Fin (max 1 (dualRank J)) → H,
        (∀ i χ, mode χ (orbit K ι (x i)) ≠ 0 ↔ q (χ.comp J.subtype) = seed i) →
        IntermediateField.adjoin K ({generator K 1 x} : Set H) = ⊤ := by
  obtain ⟨seed, hi, hsep⟩ := field_labels_attained J q hp
  refine ⟨seed, hi, ?_⟩
  intro x hs
  apply adjoin_of_separation ι
  rw [generator_orbit]
  apply hsep
  intro i χ he hn
  have hh : ∀ i χ, mode χ (orbit K ι (x i)) ≠ 0 ↔
      (fun χ : (H ≃ₐ[K] H) →* ℂˣ => q (χ.comp J.subtype)) χ = seed i := hs
  rw [selected_mode (U := fun j => orbit K ι (x j))
    (label := fun χ => q (χ.comp J.subtype)) hh hi hn he]
  exact (hs i χ).mpr he

end Optimal

section Independent

variable {E L A J : Type*} [Field E] [Field L] [Algebra E L]
  [FiniteDimensional E L] [IsGalois E L] [Group A] [Group J] [Fintype J]

/-- BX122. Starting from a power identity and the specified Artin
action, produce the character and the exact cyclic test of (206).
Identification with the residue symbol is an arithmetic attachment. -/
theorem cyclic_power_criterion (D : NormData E L A J)
    (p b : ℕ) (hp : p.Prime) (hj : Fintype.card J = p ^ (b + 1))
    (g : J) (hg : orderOf g = Fintype.card J) (hgen : ∀ j, ∃ k : ℕ, j = g ^ k)
    (t : A) (ht : D.N t ≠ 1) (htp : (D.N t) ^ p = 1)
    (y : L) (hy : y ≠ 0) (a : E) (ha : y ^ Fintype.card J = algebraMap E L a)
    (hμ : ∀ ξ : L, ξ ^ Fintype.card J = 1 → ∀ u, D.art u ξ = ξ) :
    ∃ χ : A →* Lˣ, (∀ u, D.art u y = (χ u : L) * y) ∧
      (∀ u, χ u ^ Fintype.card J = 1) ∧
      (IntermediateField.adjoin E ({y} : Set L) = D.P ↔
        (∀ u, D.N u = 1 → χ u = 1) ∧ χ t ≠ 1) := by
  obtain ⟨χ, hχ, hn⟩ := D.power_character hy a ha hμ
  exact ⟨χ, hχ, hn, D.cyclic_test y χ hy hχ p b hp hj g hg hgen t ht htp⟩

end Independent
end HilbertXII.Reductions
end
