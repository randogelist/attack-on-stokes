
import Spine.Bridges.StokesSpectrum
import Spine.Bridges.CriticalRestriction

namespace AttackOnStokes.Bridges.StokesRestriction

open MeasureTheory Set StokesGraph FourierTrace
open scoped ENNReal Interval

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem le_measure {T t : ℝ} (ht : t ≤ T) : volume.restrict (Icc 0 t) ≤ volume.restrict (Icc 0 T) :=
  Measure.restrict_mono_set _ (Icc_subset_Icc_right ht)

abbrev restrictTime {T t : ℝ} (ht : t ≤ T) (f : TimeField V T) : TimeField V t :=
  CriticalLocal.restrictTime ht f

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem restrictTime_ae {T t : ℝ} (ht : t ≤ T) (f : TimeField V T) :
    (restrictTime ht f : ℝ → V) =ᵐ[volume.restrict (Icc 0 t)] f := CriticalLocal.restrict_ae ht f

/-- Restrict both Bochner fields and retain the actual initial trace. -/
abbrev restrictGraph (J : V →L[ℝ] V) {T t : ℝ} (ht : t ≤ T) (hp : 0 < t) (u : trajectories J T) :
    trajectories J t := CriticalLocal.restrictPath ht J u (hp.trans_le ht) hp

private theorem first (J D : V →L[ℝ] V) {t : ℝ} (ν : ℝ) (u : trajectories J t) :
    (coordinates J D ν u).1 = u.1.1 := congrArg Prod.fst (coordinates_apply J D ν u)

private theorem initial_eq (J : V →L[ℝ] V) {T t : ℝ} (ht : t ≤ T) (hp : 0 < t)
    (u : trajectories J T) : (restrictGraph J ht hp u).1.1 = u.1.1 :=
  congrArg Prod.fst (CriticalLocal.restrict_fields ht J u (hp.trans_le ht) hp)
private theorem trace_eq (J : V →L[ℝ] V) {T t ν : ℝ} (ht : t ≤ T) (hp : 0 < t)
    (D : V →L[ℝ] V) (u : trajectories J T) : (coordinates J D ν (restrictGraph J ht hp u)).1 = u.1.1 :=
  (first J D ν (restrictGraph J ht hp u)).trans (initial_eq J ht hp u)
private theorem upper_eq (J : V →L[ℝ] V) {T t : ℝ} (ht : t ≤ T) (hp : 0 < t)
    (u : trajectories J T) : (restrictGraph J ht hp u).1.2.1 = restrictTime ht u.1.2.1 :=
  congrArg (fun z => z.2.1) (CriticalLocal.restrict_fields ht J u (hp.trans_le ht) hp)
private theorem rate_eq (J : V →L[ℝ] V) {T t : ℝ} (ht : t ≤ T) (hp : 0 < t)
    (u : trajectories J T) : (restrictGraph J ht hp u).1.2.2 = restrictTime ht u.1.2.2 :=
  congrArg (fun z => z.2.2) (CriticalLocal.restrict_fields ht J u (hp.trans_le ht) hp)

theorem restrict_forcing (J D : V →L[ℝ] V) {T t : ℝ} (ht : t ≤ T) (hp : 0 < t) (ν : ℝ) (u : trajectories J T) :
    (coordinates J D ν (restrictGraph J ht hp u)).2 = restrictTime ht (coordinates J D ν u).2 := by
  apply Lp.ext
  have force := (coordinates_force_ae J D ν u).filter_mono (ae_mono (le_measure ht))
  filter_upwards [coordinates_force_ae J D ν (restrictGraph J ht hp u),restrictTime_ae ht u.1.2.1,
    restrictTime_ae ht u.1.2.2,restrictTime_ae ht (coordinates J D ν u).2,force] with x hu hh hd hf h
  rw [hu,hf,h,upper_eq,rate_eq,hh,hd]

private theorem agree (J D : V →L[ℝ] V) {T t ν : ℝ} (ht : t ≤ T) (hp : 0 < t)
    (inj : Function.Injective (coordinates (T:=t) J D ν)) (u v : trajectories J T) (trace : u.1.1 = v.1.1)
    (force : ((coordinates J D ν u).2 : ℝ → V) =ᵐ[volume.restrict (Icc 0 t)] (coordinates J D ν v).2) :
    (u.1.2.1 : ℝ → V) =ᵐ[volume.restrict (Icc 0 t)] v.1.2.1 ∧
      (u.1.2.2 : ℝ → V) =ᵐ[volume.restrict (Icc 0 t)] v.1.2.2 := by
  have eq : restrictGraph J ht hp u = restrictGraph J ht hp v := by
    apply inj
    apply Prod.ext
    · exact (trace_eq J ht hp D u).trans (trace.trans (trace_eq J ht hp D v).symm)
    · apply (restrict_forcing J D ht hp ν u).trans
      apply Eq.trans _ (restrict_forcing J D ht hp ν v).symm
      exact Lp.ext ((restrictTime_ae ht _).trans (force.trans (restrictTime_ae ht _).symm))
  have he := (upper_eq J ht hp u).symm.trans ((congrArg (fun z : trajectories J t => z.1.2.1) eq).trans (upper_eq J ht hp v))
  have de := (rate_eq J ht hp u).symm.trans ((congrArg (fun z : trajectories J t => z.1.2.2) eq).trans (rate_eq J ht hp v))
  constructor
  · have h := restrictTime_ae ht u.1.2.1
    rw [he] at h; exact h.symm.trans (restrictTime_ae ht _)
  · have h := restrictTime_ae ht u.1.2.2
    rw [de] at h; exact h.symm.trans (restrictTime_ae ht _)

/-- Prefix uniqueness follows by applying the proved Stokes inverse on
the shorter slab. The result gives equality of the high-order fields
and their weak derivatives, on the full prefix, modulo time-null sets. -/
theorem prefixUniqueness {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α) (b : Bool)
    {T t ν : ℝ} (ht : t ≤ T) (hp : 0 < t) (hν : 0 < ν)
    (u v : trajectories (StokesSpectrum.J M) T) (trace : u.1.1 = v.1.1)
    (force : ((StokesSpectrum.graphEquiv M b (hp.trans_le ht) hν u).2 : ℝ → StokesSpectrum.H M)
       =ᵐ[volume.restrict (Icc 0 t)] (StokesSpectrum.graphEquiv M b (hp.trans_le ht) hν v).2) :
    (u.1.2.1 : ℝ → StokesSpectrum.H M) =ᵐ[volume.restrict (Icc 0 t)] v.1.2.1 ∧
      (u.1.2.2 : ℝ → StokesSpectrum.H M) =ᵐ[volume.restrict (Icc 0 t)] v.1.2.2 := agree _ _ ht hp (StokesInverse.coordinate_bijective (StokesSpectrum.spectrum M b) hp hν).1 u v trace force

#print axioms prefixUniqueness

end
end AttackOnStokes.Bridges.StokesRestriction
