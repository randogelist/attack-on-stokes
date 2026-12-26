import EmporerAllDimensions.Spine.RapidProduct
import EmporerAllDimensions.Spine.SchwartzSplit

/-!
The periodic side uses the exact weighted sequence model from the native
domain theorem. The Euclidean reduction has two scalar inputs. Neither
input postulates an isomorphism of solenoidal spaces.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.DomainReduction

open AttackOnStokes.Bridges.D2_TORUS
open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open SchwartzSplit

/-- I01 for every admissible dimension, with the original prime list. -/
theorem periodic_sequence (d : ℕ) (hd : 2 ≤ d) : PeriodicSequenceBridge d := by
  letI : NeZero d := ⟨by omega⟩
  exact ⟨RealSlots.primeRapidEquiv (coordinatePrimes d) hd⟩

/-- Native physical uniform-jet coordinates on the common real sequence space. -/
def torusRapid (d : ℕ) (hd : 2 ≤ d) :
    letI : TopologicalSpace (physicalSpace d) := physicalTopology d
    letI : TopologicalSpace rapidSpace := rapidTopology
    physicalSpace d ≃L[ℝ] rapidSpace := by
  letI : NeZero d := ⟨by omega⟩
  letI : TopologicalSpace (physicalSpace d) := physicalTopology d
  letI : TopologicalSpace (constrainedSpace (coordinatePrimes d)) :=
    primeTopology (coordinatePrimes d)
  letI : TopologicalSpace rapidSpace := rapidTopology
  exact (fourierFrechetEquiv (coordinatePrimes d)).trans
    (RealSlots.primeRapidEquiv (coordinatePrimes d) hd)

/-- A cross-dimensional equivalence of the periodic data spaces.
This does not transport differential operators. -/
def torusChange (d e : ℕ) (hd : 2 ≤ d) (he : 2 ≤ e) :
    letI : TopologicalSpace (physicalSpace d) := physicalTopology d
    letI : TopologicalSpace (physicalSpace e) := physicalTopology e
    physicalSpace d ≃L[ℝ] physicalSpace e := by
  letI : TopologicalSpace (physicalSpace d) := physicalTopology d
  letI : TopologicalSpace (physicalSpace e) := physicalTopology e
  letI : TopologicalSpace rapidSpace := rapidTopology
  exact (torusRapid d hd).trans (torusRapid e he).symm

theorem domain_iff_euclidean (d : ℕ) (hd : 2 ≤ d) :
    DomainFrechetIso d ↔ EuclideanSequenceBridge d := by
  letI : TopologicalSpace (physicalSpace d) := physicalTopology d
  letI : TopologicalSpace rapidSpace := rapidTopology
  constructor
  · rintro ⟨e⟩
    exact ⟨e.symm.trans (torusRapid d hd)⟩
  · exact domainIso_of_sequence_bridges d (periodic_sequence d hd)

/-- Scalar Schwartz coordinates, e.g. by a Hermite expansion. -/
def ScalarRapid (d : ℕ) : Prop :=
  letI : TopologicalSpace rapidSpace := rapidTopology
  Nonempty (Scalar d ≃L[ℝ] rapidSpace)

private theorem block (d : ℕ) [NeZero d] (h : ScalarRapid (d+1)) :
    letI : TopologicalSpace rapidSpace := rapidTopology
    Nonempty ((Fin d → Scalar (d+1)) ≃L[ℝ] rapidSpace) := by
  letI : TopologicalSpace rapidSpace := rapidTopology
  obtain ⟨e⟩ := h
  have E : (Fin d → Scalar (d+1)) ≃L[ℝ] (Fin d → rapidSpace) :=
    ContinuousLinearEquiv.piCongrRight (fun _ : Fin d => e)
  exact ⟨E.trans (RapidProduct.equiv d)⟩

theorem euclidean_two (s : Slice 1) (h : ScalarRapid 2) : EuclideanSequenceBridge 2 := by
  letI : TopologicalSpace rapidSpace := rapidTopology
  letI : Unique (Fields 1) := ⟨⟨0⟩, fun x => SchwartzCurl.one_dimensional x⟩
  obtain ⟨e⟩ := block 1 h
  exact ⟨(s.equiv.trans
    (ContinuousLinearEquiv.uniqueProd ℝ (Fin 1 → Scalar 2) (Fields 1))).trans e⟩

theorem euclidean_step {d : ℕ} (hd : 2 ≤ d) (s : Slice d)
    (h : ScalarRapid (d+1)) (ih : EuclideanSequenceBridge d) :
    EuclideanSequenceBridge (d+1) := by
  letI : NeZero d := ⟨by omega⟩
  letI : TopologicalSpace rapidSpace := rapidTopology
  obtain ⟨u⟩ := ih
  obtain ⟨v⟩ := block d h
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ rapidSpace).symm.trans (RapidProduct.equiv 2)
  exact ⟨(s.equiv.trans (u.prodCongr v)).trans e⟩

/-- Only one-coordinate scalar calculus and scalar rapid coordinates remain. -/
theorem euclidean_of_scalar
    (s : ∀ n : ℕ, 1 ≤ n → Nonempty (Slice n))
    (h : ∀ n : ℕ, 2 ≤ n → ScalarRapid n) (d : ℕ) (hd : 2 ≤ d) :
    EuclideanSequenceBridge d := by
  induction d, hd using Nat.le_induction with
  | base => exact euclidean_two (s 1 (by decide)).some (h 2 le_rfl)
  | succ n hn ih => exact euclidean_step hn (s n (by omega)).some (h _ (by omega)) ih

theorem domain_of_scalar
    (s : ∀ n : ℕ, 1 ≤ n → Nonempty (Slice n))
    (h : ∀ n : ℕ, 2 ≤ n → ScalarRapid n) :
    ∀ d : ℕ, 2 ≤ d → DomainFrechetIso d :=
  C_INF_SIGMA_0_DOMAIN_FRECHET_ISOMORPHISM periodic_sequence (euclidean_of_scalar s h)

end EmporerAllDimensions.DomainReduction
end
