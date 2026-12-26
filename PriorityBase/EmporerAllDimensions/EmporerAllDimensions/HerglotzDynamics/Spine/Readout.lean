import EmporerAllDimensions.HerglotzDynamics.Spine.Spike
import EmporerAllDimensions.HerglotzDynamics.Spine.Probes

/-! No continuous unweighted mass readout and no finite sampling inverse.
The full profile determines all dyadic masses. -/
set_option autoImplicit false
namespace EmporerAllDimensions.HerglotzDynamics

theorem finite_samples_no_decoder {ι : Type*} [Finite ι] (z : ι → Upper)
    (decode : (ι → Block) → Profiles) :
    ¬ ∀ a : Cube, decode (fun r => cubeMap a (z r)) = cubeMap a := by
  intro h
  obtain ⟨a, b, hab, he⟩ := finite_probe_collision z
  exact hab (cubeMap_injective ((h a).symm.trans ((congrArg decode (funext he)).trans (h b))))

#print axioms finite_samples_no_decoder
#print axioms no_continuous_total_mass
#print axioms not_embedding_of_spikes

end EmporerAllDimensions.HerglotzDynamics
