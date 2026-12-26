import EmporerAllDimensions.Spine.DomainPrefix
import EmporerAllDimensions.Spine.SliceAverage

/-! A concrete scalar slice and its two continuous linear decompositions.
Only the scalar coordinate problem remains as an input to domain_of_rapid. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.SliceResult

open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open SchwartzSplit SchwartzCurl DomainReduction

theorem slice_exists (d : ℕ) : Nonempty (Slice d) := ⟨SliceAverage.slice d⟩

/-- Zero fiber integral is exactly the image of the axial derivative. -/
theorem range_direction (d : ℕ) (f : Scalar (d+1)) :
    (∃ g, direction 0 g = f) ↔ SliceAverage.avg d f = 0 := by
  let s := SliceAverage.slice d
  change _ ↔ s.avg f = 0
  constructor
  · rintro ⟨g,rfl⟩
    exact s.avg_zero g
  · intro h
    refine ⟨s.prim f, ?_⟩
    simpa only [h, map_zero, zero_add] using s.split f

/-- The extension and the derivative give unique scalar coordinates. -/
def scalar_split (d : ℕ) : Scalar (d+1) ≃L[ℝ] Scalar d × Scalar (d+1) := by
  let s := SliceAverage.slice d
  let assemble := s.ext.coprod (direction (0 : Fin (d+1)))
  have hi : Function.Injective assemble := by
    rintro ⟨f,g⟩ ⟨u,v⟩ h
    change s.ext f + direction 0 g = s.ext u + direction 0 v at h
    have hu := congrArg s.avg h
    rw [map_add, map_add, s.avg_ext, s.avg_ext, s.avg_zero, s.avg_zero,
      add_zero, add_zero] at hu
    subst u
    exact Prod.ext rfl (direction_injective (0 : Fin (d+1)) (add_left_cancel h))
  exact ContinuousLinearEquiv.equivOfInverse (s.avg.prod s.prim) assemble
    s.split (fun p => hi (s.split (assemble p)))

def solenoidal_split (d : ℕ) :
    Fields (d+1) ≃L[ℝ] Fields d × (Fin d → Scalar (d+1)) :=
  (SliceAverage.slice d).equiv

theorem domain_of_rapid (h : ∀ n : ℕ, 2 ≤ n → ScalarRapid n) :
    ∀ d : ℕ, 2 ≤ d → DomainFrechetIso d :=
  domain_of_scalar (fun n _ => slice_exists n) h

#check slice_exists
#check scalar_split
#check solenoidal_split
#check domain_of_rapid

end EmporerAllDimensions.SliceResult
end
