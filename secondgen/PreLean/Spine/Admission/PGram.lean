import PreLean.Spine.Admission.PAdmissionNode
import PreLean.Foundations.A3FiniteGramRiesz
import PreLean.Spine.Admission.PRank
import Mathlib.Data.Complex.BigOperators

/-!
# Constructing a finite P-admission node

The cutoff depends only on the support. Two real Gram solves give a single
complex representative for every tangent, using the bilinear GP pairing.
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Admission

open Secondgen.Foundations

private def gpCoord (I : Finset Index) (i : Fin I.card) : Index :=
  (I.equivFin.symm i).1

private theorem sum_gpCoord {α : Type*} [AddCommMonoid α]
    (I : Finset Index) (f : Index → α) :
    (∑ i, f (gpCoord I i)) = ∑ i ∈ I, f i :=
  (I.equivFin.symm.sum_comp (fun i : I => f i.1)).trans (Finset.sum_coe_sort I f)

private def gpExtend (I : Finset Index) (c : Fin I.card → ℝ) (i : Index) : ℝ :=
  if hi : i ∈ I then c (I.equivFin ⟨i, hi⟩) else 0

private theorem gpExtend_coord (I : Finset Index) (c : Fin I.card → ℝ)
    (i : Fin I.card) : gpExtend I c (gpCoord I i) = c i := by
  simp [gpExtend, gpCoord, (I.equivFin.symm i).2]

private def gpMatrix (I : Finset Index) (N : ℕ) :
    Matrix (Fin I.card) (Fin I.card) ℝ :=
  A3.gramMatrix (fun n : ↥(Finset.range N) => GP.weight n.1)
    (fun i n => GP.feature (gpCoord I i).1 (gpCoord I i).2 n.1) Finset.univ

private theorem gpMatrix_entry (I : Finset Index) (N : ℕ) (i j : Fin I.card) :
    gpMatrix I N i j = GP.gramFinite N (gpCoord I i) (gpCoord I j) :=
  Finset.sum_coe_sort (Finset.range N) (fun n =>
    GP.weight n * GP.feature (gpCoord I i).1 (gpCoord I i).2 n *
      GP.feature (gpCoord I j).1 (gpCoord I j).2 n)

private theorem gpMatrix_posDef (I : Finset Index) (N : ℕ)
    (hN : ∀ c : Index → ℝ, (∃ i ∈ I, c i ≠ 0) → 0 < GP.gramQuadratic N I c) :
    (gpMatrix I N).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial, gpMatrix_entry, gpMatrix_entry, GP.gramFinite_symm]
  · intro c hc
    have hn : ∃ i ∈ I, gpExtend I c i ≠ 0 := by
      by_contra h
      apply hc
      funext i
      by_contra hi
      exact h ⟨gpCoord I i, (I.equivFin.symm i).2, by rw [gpExtend_coord]; exact hi⟩
    have hp := hN (gpExtend I c) hn
    unfold GP.gramQuadratic at hp
    rw [← Finset.sum_coe_sort (Finset.range N)] at hp
    simp_rw [← sum_gpCoord I, gpExtend_coord] at hp
    unfold gpMatrix
    rw [A3.gram_dot]
    exact hp

private def gpRealData (I : Finset Index) (N : ℕ)
    (hN : ∀ c : Index → ℝ, (∃ i ∈ I, c i ≠ 0) → 0 < GP.gramQuadratic N I c)
    (g : Index → ℝ) : A3.RieszCoordinateData I.card where
  gram := gpMatrix I N
  positiveDefinite := gpMatrix_posDef I N hN
  target := fun i => g (gpCoord I i)

private theorem gpReal_spec (I : Finset Index) (N : ℕ)
    (hN : ∀ c : Index → ℝ, (∃ i ∈ I, c i ≠ 0) → 0 < GP.gramQuadratic N I c)
    (g : Index → ℝ) (j : Index) (hj : j ∈ I) :
    (∑ i ∈ I, GP.gramFinite N j i *
      gpExtend I (A3.rieszCoefficients (gpRealData I N hN g)) i) = g j := by
  let k := I.equivFin ⟨j, hj⟩
  have hk : gpCoord I k = j := by simp [gpCoord, k]
  have h := congrFun (A3.rieszCoefficients_spec (gpRealData I N hN g)) k
  change (gpMatrix I N).mulVec (A3.rieszCoefficients (gpRealData I N hN g)) k =
    g (gpCoord I k) at h
  simp only [Matrix.mulVec_apply_eq_sum, gpMatrix_entry, hk] at h
  rw [← sum_gpCoord I]
  simp only [gpExtend_coord]
  exact h

/-- Invert the same real Gram matrix on the two components of the gradient. -/
def gpRiesz (I : Finset Index) (N : ℕ)
    (hN : ∀ c : Index → ℝ, (∃ i ∈ I, c i ≠ 0) → 0 < GP.gramQuadratic N I c)
    (p : Poly) (i : Index) : ℂ :=
  ⟨gpExtend I (A3.rieszCoefficients (gpRealData I N hN (fun j => (gradient p j).re))) i,
   gpExtend I (A3.rieszCoefficients (gpRealData I N hN (fun j => (gradient p j).im))) i⟩

theorem gpRiesz_spec (I : Finset Index) (N : ℕ)
    (hN : ∀ c : Index → ℝ, (∃ i ∈ I, c i ≠ 0) → 0 < GP.gramQuadratic N I c)
    (p : Poly) (j : Index) (hj : j ∈ I) :
    (∑ i ∈ I, (GP.gramFinite N j i : ℂ) * gpRiesz I N hN p i) = gradient p j := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact gpReal_spec I N hN (fun i => (gradient p i).re) j hj
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact gpReal_spec I N hN (fun i => (gradient p i).im) j hj

theorem pFunctional_eq_gramPairing (I : Finset Index) (N : ℕ)
    (hN : ∀ c : Index → ℝ, (∃ i ∈ I, c i ≠ 0) → 0 < GP.gramQuadratic N I c)
    (p : Poly) (h : Index → ℂ) :
    PFunctional I p h = GP.gramPairing N I (gpRiesz I N hN p) h := by
  unfold PFunctional GP.gramPairing
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← gpRiesz_spec I N hN p j hj, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [GP.gramFinite_symm N i j]
  ring

theorem exists_gp_riesz (I : Finset Index) (p : Poly) :
    ∃ (N : ℕ) (r : Index → ℂ),
      (∀ c : Index → ℝ, (∃ i ∈ I, c i ≠ 0) → 0 < GP.gramQuadratic N I c) ∧
      ∀ h : Index → ℂ, PFunctional I p h = GP.gramPairing N I r h := by
  obtain ⟨N, hN⟩ := exists_gp_cutoff I
  exact ⟨N, gpRiesz I N hN p, hN, pFunctional_eq_gramPairing I N hN p⟩

/-- The node's real energy uses the real part of its complex Riesz vector. -/
def pAdmissionNode_of_relation {I : Finset Index} {p : Poly}
    (hp : FiniteRelation I p) (h : Index → ℂ) : PAdmissionNode :=
  let N := (exists_gp_cutoff I).choose
  let hN := (exists_gp_cutoff I).choose_spec
  { coordinates := I
    polynomial := p
    relation := hp.1
    support := hp.2
    tangent := h
    gramCutoff := N
    gramCoefficients := fun i => (gpRiesz I N hN p i).re
    gramPositiveDefinite := hN
    rieszCoefficients := gpRiesz I N hN p
    gramRepresentation := pFunctional_eq_gramPairing I N hN p h }

theorem exists_pAdmissionNode {I : Finset Index} {p : Poly}
    (hp : FiniteRelation I p) (h : Index → ℂ) :
    ∃ A : PAdmissionNode, A.coordinates = I ∧ A.polynomial = p ∧ A.tangent = h :=
  ⟨pAdmissionNode_of_relation hp h, rfl, rfl, rfl⟩

end Secondgen.Admission
