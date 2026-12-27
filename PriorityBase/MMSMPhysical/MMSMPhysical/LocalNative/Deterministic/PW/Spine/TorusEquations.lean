import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusBalance
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Orbit
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusEval

/-!
P05 and P06. The static multiplier law gives a force in the spatial core.
The physical equation identifies its scalar Fourier tests. Integrating each
test and separating the lattice coordinates recovers the strong rate.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore AttackOnStokes.Bridges.D2_TORUS TorusEvaluation
variable {d : ℕ}

private def twiceScale (k : Mode d) : ℝ :=
  ((lattice d).bessel k)⁻¹ ^ 2 * Real.sqrt ((lattice d).bessel k ^ d)

private theorem torus_coordinate_twice {z : (lattice d).X}
    (hz : z ∈ (lattice d).smoothCore) (k : Mode d) (i : Fin d) :
    coordinate k i (twice (lattice d) z) =
      twiceScale k • Physical.coeff (torusVelocity z) k i := by
  have hc : Physical.coeff (torusVelocity z) k i = coefficients (lattice d) z k i :=
    congrFun (congrFun (reconstructed_coeff (TorusOrders.constraint hz)) k) i
  have he : (twice (lattice d) z).val k = ((lattice d).bessel k)⁻¹ ^ 2 • z.val k :=
    Measure.ae_count_iff.mp (Orbit.lowerN_ae (M := lattice d) 2 z) k
  change (twice (lattice d) z).val k i = _
  rw [hc, he, coefficients, PiLp.smul_apply, PiLp.smul_apply, twiceScale,
    smul_smul, mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (pow_pos ((lattice d).bessel_pos k) d)).ne', mul_one]

private def modeTest (ki : Mode d × Fin d) : (lattice d).X →L[ℝ] ℂ :=
  coordinate ki.1 ki.2

private theorem modeTest_sep (x y : (lattice d).X)
    (h : ∀ ki, modeTest ki x = modeTest ki y) : x = y := by
  apply Subtype.ext
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro k
  apply PiLp.ext
  exact fun i => h (k,i)

/-- The native interval integration argument with complex-valued tests. -/
private theorem mode_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {ι : Type} {R : ℝ} (A : ι → V →L[ℝ] ℂ)
    (sep : ∀ x y, (∀ n, A n x = A n y) → x = y)
    {v F : ℝ → V} (cv : ContinuousOn v (Icc 0 R)) (cf : ContinuousOn F (Icc 0 R))
    (test : ∀ n, ∀ r ∈ Ioo (0 : ℝ) R,
      HasDerivAt (fun t => A n (v t)) (A n (F r)) r) :
    ∀ t ∈ Ioo (0 : ℝ) R, HasDerivAt v (F t) t := by
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) :
      v t = v 0 + ∫ r in (0 : ℝ)..t, F r := by
    have ci : ContinuousOn F (Icc 0 t) := cf.mono (Icc_subset_Icc_right ht.2)
    have cc : ContinuousOn v (Icc 0 t) := cv.mono (Icc_subset_Icc_right ht.2)
    apply sep
    intro n
    have hv : ContinuousOn (fun r => A n (v r)) (Icc 0 t) :=
      (A n).continuous.comp_continuousOn cc
    have hf : ContinuousOn (fun r => A n (F r)) (Icc 0 t) :=
      (A n).continuous.comp_continuousOn ci
    have eq : (∫ r in (0 : ℝ)..t, A n (F r)) = A n (v t) - A n (v 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun r => A n (F r))
        ht.1 hv (fun r hr => test n r ⟨hr.1,hr.2.trans_le ht.2⟩)
        (hf.intervalIntegrable_of_Icc ht.1)
    rw [map_add, ← (A n).intervalIntegral_comp_comm (ci.intervalIntegrable_of_Icc ht.1),
      eq, add_comm, sub_add_cancel]
  intro t ht
  have hm : Icc (0 : ℝ) R ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have ci : ContinuousOn F (Icc 0 t) := cf.mono (Icc_subset_Icc_right ht.2.le)
  have hmF : StronglyMeasurableAtFilter F (𝓝 t) volume :=
    ⟨Icc 0 R, hm, cf.aestronglyMeasurable measurableSet_Icc⟩
  have dh := intervalIntegral.integral_hasDerivAt_right (ci.intervalIntegrable_of_Icc ht.1.le)
    hmF (cf.continuousAt hm)
  have dv : HasDerivAt (fun r => v 0 + ∫ s in (0 : ℝ)..r, F s) (F t) t :=
    dh.const_add (v 0)
  exact dv.congr_of_eventuallyEq (Filter.eventually_of_mem hm (fun r hr => hi r hr))

private theorem periodic_high (hd : 2 ≤ d) {ν H : ℝ} {a : Physical.Field d}
    {u : Physical.Velocity d} {p : Periodic.Pressure d}
    (sol : Periodic.ClassicalOn ν a u p H) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H) :
    (torusModel d hd).high (u t) ∈ (lattice d).smoothCore ∧
      torusVelocity ((torusModel d hd).high (u t)) = u t := by
  have hi := (torusModel d hd).identify (torusCoreLaw hd)
    (torusRepresented hd (admissible_at sol ht))
  exact ⟨hi.1,hi.2.1⟩

theorem torusEquations (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    (h : TorusForce d hd ν) : TorusEquations hd (TP d hd) ν where
  pressure := by
    intro a u p H sol t ht
    obtain ⟨hz,ex⟩ := periodic_high hd sol ht
    obtain ⟨w,hw,he⟩ := torus_static_rate hd ν hz
    exact (torus_balance hd ν h sol ht hz hw he ex).1.symm
  tested := by
    intro a u p H sol t ht
    let z : ℝ → (lattice d).X := fun r => (torusModel d hd).high (u r)
    let F : ℝ → (lattice d).X := fun r =>
      (-ν.val) • (z r - twice (lattice d) (z r)) + forcing (TP d hd) z r
    have rhs (r : ℝ) : F r = timeRHS (TP d hd) ν (z r) := by
      simp only [F, forcing, timeRHS, sub_eq_add_neg]
    obtain ⟨R,htR,hRH⟩ := exists_between ht.2
    have sub : Icc (0 : ℝ) R ⊆ Ico 0 H := fun _ hr => ⟨hr.1,hr.2.trans_lt hRH⟩
    have cz : ContinuousOn z (Icc 0 R) := (torusContinuous hd sol).mono sub
    have cv : ContinuousOn (fun r => twice (lattice d) (z r)) (Icc 0 R) :=
      (twice (lattice d)).continuous.comp_continuousOn cz
    have cf : ContinuousOn F (Icc 0 R) :=
      ((cz.sub cv).const_smul (-ν.val)).add (forcing_cont (P := TP d hd) cz)
    have test (ki : Mode d × Fin d) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) R) :
        HasDerivAt (fun s => modeTest ki (twice (lattice d) (z s)))
          (modeTest ki (F r)) r := by
      rcases ki with ⟨k,i⟩
      have hri : r ∈ Ico (0 : ℝ) H := sub ⟨hr.1.le,hr.2.le⟩
      obtain ⟨hz,ex⟩ := periodic_high hd sol hri
      change z r ∈ (lattice d).smoothCore at hz
      obtain ⟨w,hw,he⟩ := torus_static_rate hd ν hz
      have hb := (torus_balance hd ν h sol hri hz hw he ex).2 k i
      have dh := (TorusDerivative.coeff_deriv sol hri i k).hasDerivAt (Ici_mem_nhds hr.1)
      let L := twiceScale k • ContinuousLinearMap.id ℝ ℂ
      have hl := L.hasFDerivAt.comp_hasDerivAt r dh
      have ed : L (haarCoefficient k (TorusDerivative.tangentMap sol hri i)) =
          modeTest (k,i) (F r) := by
        change twiceScale k • haarCoefficient k (TorusDerivative.tangentMap sol hri i) =
          coordinate k i (F r)
        rw [hb, rhs, ← he, torus_coordinate_twice hw]
      apply (hl.congr_deriv ed).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
      obtain ⟨hsz,es⟩ := periodic_high hd sol (sub hs)
      change z s ∈ (lattice d).smoothCore at hsz
      change torusVelocity (z s) = u s at es
      change coordinate k i (twice (lattice d) (z s)) = twiceScale k • Physical.coeff (u s) k i
      rw [torus_coordinate_twice hsz,es]
    exact mode_derivative (V := (lattice d).X) (ι := Mode d × Fin d)
      modeTest modeTest_sep cv cf test t ⟨ht.1,htR⟩

end MMSMPhysical.LocalNative.Deterministic.PW
end
