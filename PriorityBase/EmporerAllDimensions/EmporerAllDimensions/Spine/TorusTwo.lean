import EmporerAllDimensions.Spine.Slice
import EmporerAllDimensions.Spine.ScalarRapid

/-!
The split projection to the two-torus uses only one scalar coordinate.
Its kernel is nontrivial. The separate isomorphism criterion concerns
the existence of some equivalence of the two full data spaces.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo

open AttackOnStokes.Bridges.D2_TORUS
open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open DomainReduction SchwartzSplit SchwartzSampling
open scoped SchwartzMap ContDiff

attribute [local instance] rapidTopology physicalTopology

/-- Uniform jets on both periodic spaces, in the indicated direction. -/
def periodic (d : ℕ) (hd : 2 ≤ d) :
    physicalSpace d ≃L[ℝ] physicalSpace 2 :=
  torusChange d 2 hd le_rfl

/-- A scalar coordinate with a continuous linear section into the fields. -/
structure Coordinate (d : ℕ) where
  read : Fields d →L[ℝ] Scalar d
  write : Scalar d →L[ℝ] Fields d
  read_write : ∀ f, read (write f) = f

/-- Use the first potential in the solenoidal splitting. A section fills
all potential slots with the same function and sets the lower field to zero. -/
def coordinate (d : ℕ) (hd : 2 ≤ d) : Coordinate d := by
  cases d with
  | zero => exact False.elim (by omega)
  | succ k =>
    letI : NeZero k := ⟨by omega⟩
    let e := SliceResult.solenoidal_split k
    let put : Scalar (k+1) →L[ℝ] (Fields k × (Fin k → Scalar (k+1))) :=
      (0 : Scalar (k+1) →L[ℝ] Fields k).prod
        (ContinuousLinearMap.pi (fun _ : Fin k => ContinuousLinearMap.id ℝ (Scalar (k+1))))
    let get : (Fields k × (Fin k → Scalar (k+1))) →L[ℝ] Scalar (k+1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Scalar (k+1)) 0).comp
        (ContinuousLinearMap.snd ℝ _ _)
    refine ⟨get.comp e.toContinuousLinearMap, e.symm.toContinuousLinearMap.comp put, ?_⟩
    intro f
    change get (e (e.symm (put f))) = f
    rw [e.apply_symm_apply]
    rfl

/-- Read the potential, sample on the positive axis and decode the torus data. -/
def toTorus (d : ℕ) (hd : 2 ≤ d) : Fields d →L[ℝ] physicalSpace 2 := by
  letI : NeZero d := ⟨by omega⟩
  exact (torusRapid 2 le_rfl).symm.toContinuousLinearMap.comp
    ((sample d).comp (coordinate d hd).read)

/-- Interpolate the torus coordinates and assemble a solenoidal field. -/
def fromTorus (d : ℕ) (hd : 2 ≤ d) : physicalSpace 2 →L[ℝ] Fields d := by
  letI : NeZero d := ⟨by omega⟩
  exact (coordinate d hd).write.comp
    ((sectionMap d).comp (torusRapid 2 le_rfl).toContinuousLinearMap)

theorem to_from (d : ℕ) (hd : 2 ≤ d) (v : physicalSpace 2) :
    toTorus d hd (fromTorus d hd v) = v := by
  letI : NeZero d := ⟨by omega⟩
  change (torusRapid 2 le_rfl).symm
    (sample d ((coordinate d hd).read
      ((coordinate d hd).write (sectionMap d (torusRapid 2 le_rfl v))))) = v
  rw [(coordinate d hd).read_write, sample_section, ContinuousLinearEquiv.symm_apply_apply]

/-- Sampling misses a bump at the origin since all sites have norm at least one. -/
theorem sample_kernel (d : ℕ) [NeZero d] :
    ∃ f : Scalar d, f ≠ 0 ∧ sample d f = 0 := by
  let b : ContDiffBump (0 : V d) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let f : Scalar d := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hf : f 0 = 1 := b.eventuallyEq_one.self_of_nhds
  refine ⟨f, ?_, ?_⟩
  · intro h
    have hz := congrArg (fun g : Scalar d => g 0) h
    change f 0 = 0 at hz
    exact one_ne_zero (hf.symm.trans hz)
  · apply Subtype.ext
    funext n
    change b (site d n) = 0
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_site]
    change (1/2 : ℝ) ≤ 1 + (n : ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem nonzero_kernel (d : ℕ) (hd : 2 ≤ d) :
    ∃ u : Fields d, u ≠ 0 ∧ toTorus d hd u = 0 := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨f, hf, hz⟩ := sample_kernel d
  refine ⟨(coordinate d hd).write f, ?_, ?_⟩
  · intro h
    have he := congrArg (coordinate d hd).read h
    rw [(coordinate d hd).read_write, map_zero] at he
    exact hf he
  · change (torusRapid 2 le_rfl).symm
      (sample d ((coordinate d hd).read ((coordinate d hd).write f))) = 0
    rw [(coordinate d hd).read_write, hz, map_zero]

/-- Every periodic datum is recovered exactly, while distinct Euclidean
data can project to the same datum. No scalar isomorphism is assumed. -/
theorem split_surjection (d : ℕ) (hd : 2 ≤ d) :
    Function.LeftInverse (toTorus d hd) (fromTorus d hd) ∧
    Function.Surjective (toTorus d hd) ∧ Function.Injective (fromTorus d hd) ∧
    ¬ Function.Injective (toTorus d hd) := by
  have inv : Function.LeftInverse (toTorus d hd) (fromTorus d hd) := to_from d hd
  refine ⟨inv, fun v => ⟨fromTorus d hd v, inv v⟩, inv.injective, ?_⟩
  obtain ⟨u, hu, hz⟩ := nonzero_kernel d hd
  intro hi
  exact hu (hi (hz.trans (map_zero (toTorus d hd)).symm))

/-- The target dimension can be fixed to two in the isomorphism criterion. -/
theorem iso_iff_scalar (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (Fields d ≃L[ℝ] physicalSpace 2) ↔ ScalarRapid d := by
  refine Iff.trans ?_ (ScalarBridge.domain_iff_scalar (fun n _ => SliceAverage.slice n) d hd)
  constructor
  · rintro ⟨e⟩
    exact ⟨(periodic d hd).trans e.symm⟩
  · rintro ⟨e⟩
    exact ⟨e.symm.trans (periodic d hd)⟩

theorem iso_iff_retract (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (Fields d ≃L[ℝ] physicalSpace 2) ↔ ScalarBridge.Retract d := by
  letI : NeZero d := ⟨by omega⟩
  exact (iso_iff_scalar d hd).trans (ScalarBridge.scalar_iff_retract d)

theorem iso_of_windows (d : ℕ) (hd : 2 ≤ d) (D : WindowFourier.Data d) :
    Nonempty (Fields d ≃L[ℝ] physicalSpace 2) := by
  letI : NeZero d := ⟨by omega⟩
  exact (iso_iff_scalar d hd).mpr (ScalarResult.scalar_of_windows d D)

/-- Exact test for two given families of maps to intertwine. The projected
output must be constant on each input fibre and agree with the prescribed
torus evolution on lifted data. No existence of solution maps is assumed. -/
theorem intertwines_iff {T : Type*} (d : ℕ) (hd : 2 ≤ d)
    (U : T → Fields d → Fields d) (W : T → physicalSpace 2 → physicalSpace 2) :
    (∀ t u, toTorus d hd (U t u) = W t (toTorus d hd u)) ↔
    (∀ t u z, toTorus d hd u = toTorus d hd z →
      toTorus d hd (U t u) = toTorus d hd (U t z)) ∧
    (∀ t v, toTorus d hd (U t (fromTorus d hd v)) = W t v) := by
  constructor
  · intro h
    exact ⟨fun t u z he => by rw [h t u, h t z, he],
      fun t v => by rw [h t (fromTorus d hd v), to_from]⟩
  · rintro ⟨h, g⟩ t u
    exact (h t u (fromTorus d hd (toTorus d hd u))
      (to_from d hd (toTorus d hd u)).symm).trans (g t (toTorus d hd u))

#check periodic
#check toTorus
#check fromTorus
#check split_surjection
#check nonzero_kernel
#check iso_iff_scalar
#check iso_iff_retract
#check iso_of_windows
#check intertwines_iff

#print axioms split_surjection
#print axioms iso_iff_scalar
#print axioms intertwines_iff

end EmporerAllDimensions.TorusTwo
end
