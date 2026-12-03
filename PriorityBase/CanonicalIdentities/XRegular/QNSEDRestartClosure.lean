import XRegular.QNSEDPhysicalRestart

/-! Recover the sharp physical QFA statement from a whole-space continuation
and comparison theorem on the small-product H¹ restart data alone. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set MethbokeAddon.QuasiFeffermanA
open PhysicalRoot QFA.Representation
open scoped ContDiff Interval Topology

/-- Translate all three physical conclusions from positive elapsed time back
to the original trajectory, including equality for its own weak gradient. -/
theorem tails_of_elapsed_time {ν r δ : ℝ} (hr : 0 ≤ r) (hδ : r < δ)
    {u : Velocity} {G : WeakGradient}
    (hs : HasSmoothTail ν (fun t => u (t + r)) (δ - r))
    (he : TailEnergyEquality ν (fun t => u (t + r)) (fun t => G (t + r)) (δ - r))
    (hf : UniqueFuture ν (fun t => u (t + r)) (fun t => G (t + r)) (δ - r)) :
    HasSmoothTail ν u δ ∧ TailEnergyEquality ν u G δ ∧ UniqueFuture ν u G δ := by
  obtain ⟨v, p, hc, hrep⟩ := hs
  have maps : MapsTo (fun z : ℝ × Space => (z.1 - r, z.2)) (tailSpacetime δ) (tailSpacetime (δ-r)) :=
    fun z hz => sub_le_sub_right hz r
  have c : ContDiff ℝ ∞ (fun z : ℝ × Space => (z.1 - r, z.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  refine ⟨⟨fun t => v (t-r), fun t => p (t-r), ⟨hc.velocity_smooth.comp c.contDiffOn maps,
    hc.pressure_smooth.comp c.contDiffOn maps, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact fun t ht => hc.divergence_free _ (sub_le_sub_right ht r)
  · intro t ht x
    have ht' := hδ.trans_le ht
    have htime : SingularClosure.timeDerivative (fun t => v (t-r)) t x =
        SingularClosure.timeDerivative v (t-r) x := by
      unfold SingularClosure.timeDerivative
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds (hr.trans_lt ht')),
        derivWithin_of_mem_nhds (Ici_mem_nhds (sub_pos.mpr ht'))]
      exact deriv_comp_sub_const (fun q => v q x) r t
    rw [htime]
    exact hc.equation _ (sub_le_sub_right ht r) x
  · exact fun t ht => hc.pressure_normalized _ (sub_le_sub_right ht r)
  · intro t ht
    simpa only [sub_add_cancel] using hrep (t-r) (sub_le_sub_right ht r)
  · intro t ht
    have h := he (t-r) (sub_le_sub_right ht r)
    simpa only [intervalIntegral.integral_comp_add_right
      (f := fun q => ∑ j : Fin 3, ‖G q j‖ ^ 2), sub_add_cancel] using h
  · unfold UniqueFuture at *
    simpa only [sub_add_cancel, add_right_comm (δ-r) _ r] using hf

/-- For H¹ data below the calibrated product threshold, continuation and
weak-path comparison are needed at every strictly positive elapsed time. -/
def SubcriticalH1Tails (ν : ℝ) : Prop :=
  ∀ d : PhysicalH1Sigma,
    velocityEnergy (d.val 0) * gradientEnergy (fun j => d.val j.succ) < productThreshold restartParameter ν →
    ∀ u G, LerayHopf ν (d.val 0) u G → ∀ t : ℝ, 0 < t →
      HasSmoothTail ν u t ∧ TailEnergyEquality ν u G t ∧ UniqueFuture ν u G t

/-- The selected H¹ restart of each supplied nonzero-data whole-space path
lies before the sharp cutoff. The elapsed-time theorem for that exact datum
therefore covers every strict physical QFA start. -/
theorem physicalQFA_of_subcriticalH1_tails
    (existsPath : ∀ ν : ℝ, 0 < ν → ∀ a : EnergyDatum, a.val ≠ 0 →
      ∃ u G, LerayHopf ν a.val u G)
    (tail : ∀ ν : ℝ, 0 < ν → SubcriticalH1Tails ν) : PhysicalRoot.QuasiFeffermanA := by
  intro ν hν
  apply (qfaAt_iff_nonzero_tails ν hν).mpr
  intro a ha
  refine ⟨existsPath ν hν a ha, ?_⟩
  intro u G h δ hδ
  obtain ⟨r, hr⟩ := restart_before_physical_cutoff hν ha h
  have hshift := r.shifted_leray_hopf
  rw [← r.datum_velocity] at hshift
  obtain ⟨hs, he, hf⟩ := tail ν hν r.datum r.datum_small_product _ _ hshift (δ-r.time)
    (sub_pos.mpr (hr.trans hδ))
  obtain ⟨hs', he', hf'⟩ := tails_of_elapsed_time r.time_pos.le (hr.trans hδ) hs he hf
  exact ⟨hs', he', hf'.2⟩

end AttackOnStokes.QFAEquivalence3
