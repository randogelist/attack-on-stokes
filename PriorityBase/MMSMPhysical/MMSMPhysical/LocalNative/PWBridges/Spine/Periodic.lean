import MMSMPhysical.LocalNative.Deterministic.main

/-!
BX11. Pass from the Fourier identities of a classical solution to the
pressure and the strong equation. All modes, including zero, are tested.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges
open CXCore Deterministic
variable {d : ℕ}

def pressureSymbol (v : Physical.Field d) (k : Mode d) : ℂ :=
  -∑ i : Fin d, ∑ j : Fin d,
    ((k i : ℂ) * (k j : ℂ) / ((latticeSq k : ℝ) : ℂ)) *
      UnitAddTorus.mFourierCoeff (fun y => ((v y i * v y j : ℝ) : ℂ)) k

/-- Two coefficient tests on the classical competitor. The first
includes absolute summability and the pressure normalization at zero. -/
structure PeriodicModes (hd : 2 ≤ d) (ν : MMSM.RealViscosity) : Prop where
  pressure : ∀ (a : TorusCore d) (u : Physical.Velocity d) (p : Periodic.Pressure d) (H : ℝ),
    Periodic.ClassicalOn ν.val a.val u p H → ∀ t ∈ Ico (0 : ℝ) H,
    Continuous (p t) ∧ Summable (pressureSymbol (u t)) ∧ ∀ k : Mode d,
      UnitAddTorus.mFourierCoeff (fun y => (p t y : ℂ)) k = pressureSymbol (u t) k
  momentum : ∀ (a : TorusCore d) (u : Physical.Velocity d) (p : Periodic.Pressure d) (H : ℝ),
    Periodic.ClassicalOn ν.val a.val u p H → ∀ t ∈ Ioo (0 : ℝ) H, ∀ k : Mode d,
    let z := fun r => (torusModel d hd).high (u r)
    HasDerivAt (fun r => (twice (lattice d) (z r)).val k)
      ((timeRHS (TP d hd) ν (z t)).val k) t

namespace PeriodicModes

private theorem invert {v : Physical.Field d} {p : Periodic.Torus d → ℝ}
    (cp : Continuous p) (h : Summable (pressureSymbol v))
    (eq : ∀ k : Mode d, UnitAddTorus.mFourierCoeff (fun y => (p y : ℂ)) k = pressureSymbol v k) :
    torusPressure v = p := by
  let F : C(Periodic.Torus d, ℂ) := ⟨fun y => (p y : ℂ), Complex.continuous_ofReal.comp cp⟩
  have he : UnitAddTorus.mFourierCoeff F = pressureSymbol v := funext eq
  have hs : Summable (UnitAddTorus.mFourierCoeff F) := by rw [he]; exact h
  funext x
  have hx : PhysicalFourierSynthesis.scalar (pressureSymbol v) x = F x := by
    rw [← he]
    calc
      _ = ∑' k : Mode d, UnitAddTorus.mFourierCoeff F k * UnitAddTorus.mFourier k x := by
        unfold PhysicalFourierSynthesis.scalar
        exact tsum_congr fun _ => mul_comm _ _
      _ = F x := by
        simpa only [smul_eq_mul] using
          (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs x).tsum_eq
  exact congrArg Complex.re hx

private theorem fiber_bound (y : (lattice d).X) (k : Mode d) : ‖y.val k‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [(lattice d).mass]
  change _ ≤ ∫⁻ l, ENNReal.ofReal (‖y.val l‖ ^ 2) ∂Measure.count
  rw [lintegral_count, ENNReal.tsum_eq_iSup_sum]
  exact le_iSup_of_le ({k} : Finset (Mode d)) (by simp)

private def atMode (k : Mode d) : (lattice d).X →L[ℝ] Fiber d :=
  LinearMap.mkContinuous
    ({ toFun := fun x => x.val k
       map_add' := fun x y => Measure.ae_count_iff.mp (Lp.coeFn_add x.val y.val) k
       map_smul' := fun c x => Measure.ae_count_iff.mp (Lp.coeFn_smul c x.val) k }
      : (lattice d).X →ₗ[ℝ] Fiber d) 1 (by
        intro x
        rw [one_mul]
        exact fiber_bound x k)

private theorem separate (x y : (lattice d).X) (h : ∀ k : Mode d, atMode k x = atMode k y) :
    x = y := by
  apply Subtype.ext
  apply Lp.ext
  exact Measure.ae_count_iff.mpr h

/-- Integrate each mode first, then differentiate the vector primitive.
Adapted from Deterministic.Spine.WholeEquations with fiber-valued tests. -/
private theorem projected_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {R : ℝ} (A : Mode d → V →L[ℝ] Fiber d)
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

theorem equations {hd : 2 ≤ d} {ν : MMSM.RealViscosity} (h : PeriodicModes hd ν) :
    TorusEquations hd (TP d hd) ν where
  pressure := by
    intro a u p H sol t ht
    obtain ⟨cp,hs,eq⟩ := h.pressure a u p H sol t ht
    exact invert cp hs eq
  tested := by
    intro a u p H sol t ht
    obtain ⟨R,htR,hRH⟩ := exists_between ht.2
    let z := fun r => (torusModel d hd).high (u r)
    have cz : ContinuousOn z (Icc 0 R) :=
      (torusContinuous hd sol).mono (fun _ hr => ⟨hr.1,hr.2.trans_lt hRH⟩)
    have cv : ContinuousOn (fun r => twice (lattice d) (z r)) (Icc 0 R) :=
      (twice (lattice d)).continuous.comp_continuousOn cz
    have cg : ContinuousOn (fun r => timeRHS (TP d hd) ν (z r)) (Icc 0 R) := by
      have cf : ContinuousOn (fun r => (-ν.val) • (z r - twice (lattice d) (z r)) +
          forcing (TP d hd) z r) (Icc 0 R) :=
        ((cz.sub cv).const_smul (-ν.val)).add (forcing_cont (P := TP d hd) cz)
      simpa only [timeRHS, forcing, sub_eq_add_neg] using cf
    have step := projected_derivative atMode separate cv cg
      (fun k r hr => h.momentum a u p H sol r ⟨hr.1,hr.2.trans hRH⟩ k) t ⟨ht.1,htR⟩
    simpa only [Rate, timeRHS, forcing, sub_eq_add_neg] using step

end PeriodicModes
end MMSMPhysical.LocalNative.PWBridges
end
