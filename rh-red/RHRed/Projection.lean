import Lib.ClassField.GreenbergWiles.ExtendCharacter

/-!
The lattice count adapts Lib/ClassField/GreenbergWiles/ExtendCharacter.lean
from the compact GRH proof by Levent Alpöge with Claude, copyright 2026
Anthropic, PBC. See the compact project's NOTICE and LICENSE (Apache 2.0).
We count the image of the averaging projection directly from its two blocks.
-/

namespace RHRed.Projection

open Polynomial in
private lemma projCount {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (p : Submodule K V) (f : Module.End K V) (hf : LinearMap.IsProj p f) :
    Nat.card p = Nat.card K ^ (f.charpoly.rootMultiplicity 1) := by
  have hz (n : ℕ) : ((X : Polynomial K) ^ n).rootMultiplicity 1 = 0 :=
    rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
  rw [Module.natCard_eq_pow_finrank (K := K), hf.eq_conj_prodMap, LinearEquiv.charpoly_conj,
    LinearMap.charpoly_prodMap, LinearMap.charpoly_zero,
    show (LinearMap.id : p →ₗ[K] p) = 1 from rfl, LinearMap.charpoly_one, mul_comm,
    ← map_one (Polynomial.C : K →+* Polynomial K),
    rootMultiplicity_mul_X_sub_C_pow (pow_ne_zero _ (X_ne_zero (R := K))), hz, zero_add]

open Module Nat Submodule AddSubgroup Fint Function LinearMap Matrix MonoidAlgebra Representation

attribute [local simp] toMatrix_apply Matrix.sum_apply bot_inf_eq finrank_quotient_eq_of_le_torsion

variable {B C : Type} [AddCommGroup B] [AddCommGroup C]

set_option maxHeartbeats 0 in
/-- Let a finite group Δ act on a finite set Z, a finitely generated abelian group C and a finite
projective 𝔽_l[Δ]-module B (∑ gτg⁻¹ = 1). If an equivariant C → ℝ^Z has full rank and rank C ≤ #Z,
then #Hom_Δ(C/torsion, B) = #Map_Δ(Z, B). -/
lemma card_hom_lattice_eq_card_equivariant (l : ℕ) [NeZero l] [Module.Finite ℤ C] {Δ Z : Type}
  [Group Δ] [Fintype Δ] [Finite
  B] [MulAction Δ Z] [Fact l.Prime] {σ : Representation ℤ Δ B} {τ : B →+ B} (hτ : ∀ a, ∑ g, σ g (τ
  (σ g⁻¹ a)) = a) [Module (ZMod l) B] {ρ} {Λ : Z → C →ₗ[ℤ] ℝ} (h : ∀ g z y, Λ z (ρ g⁻¹ y) = Λ (g •
  z) y) (hi : LinearIndependent ℝ Λ) (hr : finrank ℤ C ≤ .card Z) : Nat.card {f : IntertwiningMap
  ρ σ // torsion ℤ C ≤ ker f.1} = .card {F : Z → B // ∀ g z, F (g • z) = σ g (F z)} := by
  let c := finBasis (ZMod l) B
  let N g i j : ℤ := (c.repr (σ g (τ (c j))) i).val
  let ρ' := ρ.quotient (torsion ..) fun g _ ↦ .imp (by simp_all [← map_smul])
  have i := hi.of_comp (lcomp ℝ ℝ (mkQ _)) (v := fun z ↦ liftQ (torsion ℤ C) _ fun _ ⟨_, h⟩ ↦ by
    simpa [Submonoid.smul_def] using congr(Λ z $h))
  have := i.finite
  have k {L ι} [AddCommGroup L] [Free ℤ L] [Module.Finite ℤ L] [Finite ι] (b :
    Basis ι ℤ L) ρ : Nat.card (linHom ρ σ).invariants = .card _ ^ ((∑ g, (toMatrix b b (ρ
    g⁻¹))ᵀ.kronecker (of (N g))).charpoly.map (algebraMap _ (ZMod l))).rootMultiplicity 1 := (by
  let π := ((∑ g, ρ.linHom σ g) ∘ₗ .compRight ℤ τ.toIntLinearMap).toAddMonoidHom.toZModLinearMap l
  rw [← charpoly_map, (?_ : map _ _ = _), π.charpoly_toMatrix (((Pi.basis fun _ ↦ c).reindex
   (.sigmaEquivProd ..)).map (b.constr _))]
  let P := AddSubgroup.toZModSubmodule l (linHom ρ σ).invariants.toAddSubgroup
  refine projCount P π ⟨fun x g ↦ self_norm_apply (linHom ρ σ) g
    (τ.toIntLinearMap ∘ₗ x), ?_⟩
  intro x hx
  have H := (mem_linHom_invariants_iff_isIntertwining (ρ := ρ) (σ := σ) x).mp hx
  ext y
  simp [π, H.isIntertwining, hτ]
  aesop)
  let γ := basisOfLinearIndependentOfCardEqFinrank' _ i (i.fintype_card_le_finrank.antisymm (by
    simp_all [finrank_linearMap]))
  rw [card_congr (.trans (.mk (fun ⟨f, h⟩ ↦ ⟨liftQ _ _ h, (linearMap_qext _ <| f.2 ·)⟩) (⟨·.comp ⟨_,
    fun _ ↦ rfl⟩, le_comap_mkQ _ (ker _)⟩)) (invariantsEquivIntertwiningMap ρ' _).symm.toEquiv),
    k (finBasis ..), ← (k (basis ..) (ofMulAction ..)).symm.trans (card_congr (((basis ..).constr
    ℕ).symm.subtypeEquiv fun _ ↦ inv_surjective.forall.trans (by simp [MonoidAlgebra.lhom_ext'_iff,
    LinearMap.ext_ring_iff, inv_apply_eq_iff])))]
  congr 3
  simp [← (Polynomial.map_injective _ (algebraMap _ ℝ).injective_int).eq_iff, ← charpoly_map]
  convert ((∑ g, TensorProduct.map (lcomp ℝ ℝ (ρ' g⁻¹)) (toLin' (of (N g · ·)))).charpoly_toMatrix
    (.tensorProduct (.ofEquivFun ((finBasis ..).constr ℝ).symm) (Pi.basisFun ..))).trans
    (charpoly_toMatrix _ (γ.tensorProduct (Pi.basisFun ..))).symm <;> ext ⟨⟩ ⟨⟩ <;> simp [mul_comm,
    basis, Finsupp.single_apply, eq_inv_smul_iff, eq_comm, show ∀ g z, (ρ' g⁻¹).lcomp ℝ ℝ (γ z) = γ
    (g • z) by clear * - h; aesop]

end RHRed.Projection
