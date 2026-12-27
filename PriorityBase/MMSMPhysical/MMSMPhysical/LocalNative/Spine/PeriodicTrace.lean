import MMSMPhysical.LocalNative.Spine.Spectrum
import MMSMPhysical.LocalNative.Spine.PeriodicBounds

/-!
For admissible periodic fields the homogeneous encoder is on its
natural domain. The synthesis and the native charge are exact.
-/

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory
open AttackOnStokes.Bridges.D2_TORUS
open scoped ENNReal ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace MMSMPhysical.LocalNative

variable {d : ℕ}

private theorem wave_pos {k : Mode d} (hk : k ≠ 0) : 0 < (lattice d).ρ k := by
  have hex : ∃ j, k j ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  obtain ⟨j,hj⟩ := hex
  have hp : 0 < (k j)^2 := sq_pos_of_ne_zero hj
  have hx : 0 < latticeSq k :=
    hp.trans_le (Finset.single_le_sum (fun (l : Fin d) _ => sq_nonneg (k l)) (Finset.mem_univ j))
  have hr : 0 < (latticeSq k : ℝ) := by exact_mod_cast hx
  change 0 < 2 * Real.pi * Real.sqrt (latticeSq k : ℝ)
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr hr)

theorem periodic_sum (u : Physical.Field d) (S : Finset (Mode d)) : (∑ z ∈ S, ‖periodicCoeff u z‖ ^ 2) =
      spectralSquare (S.erase 0) (Physical.coeff u) := by
    rw [← Finset.sum_erase (s := S) (a := 0)
      (f := fun z => ‖periodicCoeff u z‖ ^ 2) (by simp [periodicCoeff])]
    unfold spectralSquare
    apply Finset.sum_congr rfl
    intro z hz
    rw [periodicCoeff, if_neg (Finset.mem_erase.mp hz).1, weighted_sq (frequencyWeight_nonneg z),
      Finset.mul_sum]
    simp only [Complex.normSq_eq_norm_sq]

theorem periodic_mem (u : Physical.Field d) (hu : Periodic.Admissible u) :
    MemLp (periodicCoeff u) 2 (Measure.count : Measure (Mode d)) := by
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_of_countable (periodicCoeff u)).aestronglyMeasurable).mpr
  apply integrable_count_iff.mpr
  let v : TorusCore d := ⟨u,hu⟩
  have hs : Summable (fun k => ‖periodicCoeff u k‖ ^ 2) := by
    apply summable_of_sum_le (fun _ => sq_nonneg _)
      (c := ∑ i, (physicalEnergyLevel v i 0 [] + physicalEnergyLevel v i d []))
    intro S
    rw [periodic_sum]
    exact spectral_le_levels v (S.erase 0)
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hs

theorem periodic_native (u : Physical.Field d) (hu : Periodic.Admissible u) (k : Mode d) :
    (periodicLift u).val k = periodicCoeff u k := by
  let f := periodicCoeff u
  let x := (periodic_mem u hu).toLp f
  have hx (z : Mode d) : x z = periodicCoeff u z :=
    Measure.ae_count_iff.mp (periodic_mem u hu).coeFn_toLp z
  have hg : (lattice d).good x := by
    unfold Chart.good
    apply Measure.ae_count_iff.mpr
    intro z
    rw [hx (-z), hx z]
    have hc := physical_constrained hu
    by_cases hz : z = 0
    · subst z
      simp [periodicCoeff]
    have hn : -z ≠ 0 := neg_ne_zero.mpr hz
    simp only [periodicCoeff, if_neg hn, if_neg hz]
    refine ⟨fun j => ?_,?_,fun h => False.elim ((wave_pos hz).ne' h)⟩
    · have he : frequencyWeight (-z) = frequencyWeight z := by
        simp [frequencyWeight,latticeSq]
      change Real.sqrt (frequencyWeight (-z)) • Physical.coeff u (-z) j =
        conj (Real.sqrt (frequencyWeight z) • Physical.coeff u z j)
      rw [he, hc.2.2.1 z j]
      simp [Complex.real_smul, Complex.star_def]
    · let c : ℂ := 2 * Real.pi * (Real.sqrt (frequencyWeight z) : ℂ)
      calc
        _ = ∑ j : Fin d, c * ((z j : ℂ) * Physical.coeff u z j) := by
          apply Finset.sum_congr rfl
          intro j _
          change (((2 * Real.pi * (z j : ℝ)) : ℝ) : ℂ) *
            (Real.sqrt (frequencyWeight z) • Physical.coeff u z j) = _
          rw [Complex.real_smul]
          unfold c
          push_cast
          ring
        _ = 0 := by rw [← Finset.mul_sum, hc.2.2.2 z, mul_zero]
  let X : (lattice d).X := ⟨x,hg⟩
  rw [periodicLift_eq u X hx]
  exact hx k

theorem periodic_charge_exact (u : Physical.Field d) (hu : Periodic.Admissible u) :
    ENNReal.ofReal (‖periodicLift u‖ ^ 2) = Physical.charge u := by
  rw [(lattice d).mass]
  change (∫⁻ k, ENNReal.ofReal (‖(periodicLift u).val k‖ ^ 2) ∂Measure.count) = _
  rw [lintegral_count, ENNReal.tsum_eq_iSup_sum, Physical.charge]
  apply iSup_congr
  intro S
  simp_rw [periodic_native u hu]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), periodic_sum]

theorem periodic_injective {u v : Physical.Field d} (hu : Periodic.Admissible u)
    (hv : Periodic.Admissible v) (he : periodicLift u = periodicLift v) : u = v := by
  have ec : Physical.coeff u = Physical.coeff v := by
    funext k j
    by_cases hk : k = 0
    · subst k
      exact ((physical_constrained hu).2.1 j).trans ((physical_constrained hv).2.1 j).symm
    have e := (periodic_native u hu k).symm
    rw [he, periodic_native v hv] at e
    simp only [periodicCoeff, if_neg hk] at e
    have hp : 0 < frequencyWeight k := pow_pos (wave_pos hk) (d - 1)
    have h := congrArg (fun w : Fiber d => w j) e
    change Real.sqrt (frequencyWeight k) • Physical.coeff u k j =
      Real.sqrt (frequencyWeight k) • Physical.coeff v k j at h
    have h' := congrArg (fun z : ℂ => (Real.sqrt (frequencyWeight k))⁻¹ • z) h
    simpa only [inv_smul_smul₀ (Real.sqrt_pos.mpr hp).ne'] using h'
  exact (PhysicalFourierSynthesis.field_coeff u hu).symm.trans
    ((congrArg PhysicalFourierSynthesis.field ec).trans (PhysicalFourierSynthesis.field_coeff v hv))

end MMSMPhysical.LocalNative
end
