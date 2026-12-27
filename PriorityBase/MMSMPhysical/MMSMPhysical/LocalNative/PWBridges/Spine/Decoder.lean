import MMSMPhysical.LocalNative.Deterministic.main

/-!
BX13, BX15, BX16. The decoder and its pullback are data, with their
Gram identity as an a.e. statement. The physical and spectral actions
of the decoder on an arbitrary supplied evolution remain explicit inputs.
All estimates here are local to the specified closed time interval.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges
open CXCore Deterministic Deterministic.Band

variable {d : ℕ} {ν : MMSM.RealViscosity} {H R : ℝ}
  {P : ProductFacts (angular d)} {u : Euclidean.Velocity d}

/-- Only the composite of the two operators is prescribed.
The intended pullback is the real adjoint of the inverse Fourier decoder. -/
structure Decoder (d : ℕ) where
  V : (angular d).X →L[ℝ] PhysicalL2 d
  pull : PhysicalL2 d →L[ℝ] (angular d).X
  gram : ∀ x : (angular d).X, ∀ᵐ ξ ∂(angular d).μ,
    (pull (V x)).val ξ = (((angular d).bessel ξ) ^ d)⁻¹ • x.val ξ

namespace Decoder
variable (D : Decoder d)

private def bandPow (d n : ℕ) : ℕ → (angular d).X →L[ℝ] (angular d).X
  | 0 => ContinuousLinearMap.id ℝ _
  | k+1 => (B (angular d) n).comp (bandPow d n k)

private theorem bandPow_ae (n k : ℕ) (x : (angular d).X) :
    ∀ᵐ ξ ∂(angular d).μ, (bandPow d n k x).val ξ =
      ((weight (angular d) n).g ξ) ^ k • x.val ξ := by
  induction k with
  | zero =>
    exact .of_forall fun ξ => by simp [bandPow]
  | succ k ih =>
    change ∀ᵐ ξ ∂(angular d).μ, (B (angular d) n (bandPow d n k x)).val ξ = _
    filter_upwards [b_ae (angular d) n (bandPow d n k x), ih] with ξ hb he
    rw [hb, he, smul_smul, pow_succ']

/-- The order-one case is the common operator requested by P14. -/
def readBand (n m : ℕ) : PhysicalL2 d →L[ℝ] (angular d).X :=
  (bandPow d n (d+m)).comp D.pull

private theorem readBand_ae (n m : ℕ) (hp : 0 < d+m) (x : (angular d).X) :
    ∀ᵐ ξ ∂(angular d).μ, (D.readBand n m (D.V x)).val ξ =
      (if (angular d).bessel ξ ≤ n then (angular d).bessel ξ ^ m else 0) • x.val ξ := by
  change ∀ᵐ ξ ∂(angular d).μ, (bandPow d n (d+m) (D.pull (D.V x))).val ξ = _
  filter_upwards [bandPow_ae n (d+m) (D.pull (D.V x)), D.gram x] with ξ hb hg
  rw [hb, hg, smul_smul]
  by_cases h : (angular d).bessel ξ ≤ n
  · have hn := (pow_pos ((angular d).bessel_pos ξ) d).ne'
    simp only [weight, if_pos h, pow_add]
    rw [mul_comm ((angular d).bessel ξ ^ d) ((angular d).bessel ξ ^ m),
      mul_assoc, mul_inv_cancel₀ hn, mul_one]
  · simp only [weight, if_neg h, zero_pow hp.ne', zero_mul]

theorem readBand_one (n : ℕ) (x : (angular d).X) :
    D.readBand n 1 (D.V x) = B (angular d) n x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [D.readBand_ae n 1 (by omega) x, b_ae (angular d) n x] with ξ h hb
  rw [h, hb]
  simp only [weight, pow_one]

theorem readBand_higher (hd : 2 ≤ d) (n m : ℕ) {x : (angular d).X}
    (hx : x ∈ (angular d).smoothCore) :
    D.readBand n m (D.V x) = E (angular d) n ((angular d).higher m x) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [D.readBand_ae n m (by omega) x,
    e_ae (angular d) n ((angular d).higher m x), higher_spec (angular d) hx m]
    with ξ hr he hh
  rw [hr, he, hh, Chart.higherRaw]
  by_cases h : (angular d).bessel ξ ≤ n <;> simp [cut, h]

end Decoder

/-- Prefix data from BX02, BX06, BX08 and BX12. The spatial bound is
independent of time continuity, which is not an input here. -/
structure PrefixLift (D : Decoder d) (P : ProductFacts (angular d))
    (ν : MMSM.RealViscosity) (H R : ℝ) (u : Euclidean.Velocity d) where
  z : ℝ → (angular d).X
  w : ℝ → (angular d).X
  core : ∀ t ∈ Icc (0 : ℝ) R, z t ∈ (angular d).smoothCore
  represents : ∀ t ∈ Icc (0 : ℝ) R, wholeVelocity (z t) = u t
  velocity : ∀ t ∈ Icc (0 : ℝ) R, classOn H u t = D.V (z t)
  force : ∀ t ∈ Icc (0 : ℝ) R, forceClass ν.val H u t = D.V (w t)
  orders : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ t ∈ Icc (0 : ℝ) R, ‖(angular d).higher m (z t)‖ ≤ K
  rateCore : ∀ t ∈ Icc (0 : ℝ) R, w t ∈ (angular d).smoothCore
  rateEq : ∀ t ∈ Icc (0 : ℝ) R, twice (angular d) (w t) = timeRHS P ν (z t)
  bootstrap : ∀ j : ℕ,
    (∀ m : ℕ, ContDiffOn ℝ j (fun t => (angular d).higher m (z t)) (Icc 0 R)) →
    ∀ m : ℕ, ContDiffOn ℝ j (fun t => (angular d).higher m (w t)) (Icc 0 R)
  rateBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) R,
    ‖w t‖ ≤ ν.val * ‖(angular d).higher 2 (z t)‖ +
      C * ‖(angular d).higher 2 (z t)‖ ^ 2

/-- BX09 restricted to one spatial point. -/
def OriginKernel (d : ℕ) : Prop :=
  ∃ K : (angular d).X →L[ℝ] (angular d).X →L[ℝ] ℝ,
    ∀ x ∈ (angular d).smoothCore, wholeQ x 0 =
      K ((angular d).higher 1 x) ((angular d).higher 1 x)

namespace PrefixLift
variable {D : Decoder d} (L : PrefixLift D P ν H R u)

theorem bandVelocity (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) R) :
    D.readBand n 1 (classOn H u t) = B (angular d) n (L.z t) := by
  rw [L.velocity t ht, D.readBand_one]

theorem bandForce (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) R) :
    twice (angular d) (D.readBand n 1 (forceClass ν.val H u t)) =
      B (angular d) n (timeRHS P ν (L.z t)) := by
  rw [L.force t ht, D.readBand_one, twice_comm (angular d) (weight (angular d) n),
    L.rateEq t ht]

private theorem orderTail {x : (angular d).X} (hx : x ∈ (angular d).smoothCore)
    (m n : ℕ) (hn : 0 < (n : ℝ)) :
    dist ((angular d).higher m x) (E (angular d) n ((angular d).higher m x)) ≤
      (n : ℝ)⁻¹ * ‖(angular d).higher (m+1) x‖ := by
  rw [dist_eq_norm]
  apply (angular d).scale_bound _ _ (inv_nonneg.mpr hn.le)
  let y := (angular d).higher m x
  filter_upwards [e_ae (angular d) n y, higher_spec (angular d) hx m,
    higher_spec (angular d) hx (m+1), Lp.coeFn_sub y.val (E (angular d) n y).val]
    with ξ he hy hh hs
  change ‖(y.val - (E (angular d) n y).val) ξ‖ ≤ _
  change y.val ξ = _ at hy
  rw [hs, Pi.sub_apply, he, hy, hh, Chart.higherRaw, Chart.higherRaw]
  by_cases hk : (angular d).bessel ξ ≤ n
  · simp only [cut, if_pos hk, one_smul, sub_self, norm_zero]
    positivity
  · have hb := (angular d).bessel_pos ξ
    simp only [cut, if_neg hk, zero_smul, sub_zero, pow_succ', mul_smul,
      norm_smul, Real.norm_of_nonneg hb.le]
    rw [le_inv_mul_iff₀ hn]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge hk)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Continuity of each order follows by one bounded band and a uniform
tail. No interpolation exponent is needed for either record. -/
theorem continuousOrders (hd : 2 ≤ d) (hR : R < H)
    (hc : ContinuousOn (classOn H u) (Ico 0 H)) (m : ℕ) :
    ContinuousOn (fun t => (angular d).higher m (L.z t)) (Icc 0 R) := by
  obtain ⟨K,hK,hb⟩ := L.orders (m+1)
  have hc' : ContinuousOn (classOn H u) (Icc 0 R) :=
    hc.mono fun _ hr => ⟨hr.1, hr.2.trans_lt hR⟩
  let f := fun t => (angular d).higher m (L.z t)
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (K / (ε/3))
  have hp : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  let v := fun r => D.readBand n m (classOn H u r)
  have cv : ContinuousOn v (Icc 0 R) := (D.readBand n m).continuous.comp_continuousOn hc'
  have close (r : ℝ) (hr : r ∈ Icc (0 : ℝ) R) : dist (f r) (v r) < ε/3 := by
    dsimp only [v, f]
    rw [L.velocity r hr, D.readBand_higher hd n m (L.core r hr)]
    apply lt_of_le_of_lt (orderTail (L.core r hr) m n hp)
    rw [inv_mul_lt_iff₀ hp]
    exact (hb r hr).trans_lt ((div_lt_iff₀ he).mp hn)
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (cv t ht) _ he] with r hr hrt
  have hlast : dist (v t) (f t) < ε/3 := by rw [dist_comm]; exact close t ht
  change dist (f r) (f t) < ε
  linarith [dist_triangle (f r) (v r) (f t), dist_triangle (v r) (v t) (f t), close r hr]

include L in
theorem forceBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) R,
    ‖forceClass ν.val H u t‖ ≤ C := by
  obtain ⟨K,hK,hk⟩ := L.orders 2
  obtain ⟨C,hC,hc⟩ := L.rateBound
  have hv : 0 < ν.val := ν.property
  refine ⟨‖D.V‖ * (ν.val * K + C * K^2), by positivity, ?_⟩
  intro t ht
  rw [L.force t ht]
  apply (D.V.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hc t ht).trans (add_le_add (mul_le_mul_of_nonneg_left (hk t ht) hv.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hk t ht) 2) hC))

include L in
theorem forceContinuous (hd : 2 ≤ d) (hR : R < H)
    (hc : ContinuousOn (classOn H u) (Ico 0 H)) :
    ContinuousOn (forceClass ν.val H u) (Icc 0 R) := by
  have cz : ∀ m, ContDiffOn ℝ (↑(0 : ℕ) : ℕ∞ω)
      (fun t => (angular d).higher m (L.z t)) (Icc 0 R) := by
    intro m
    simpa only [Nat.cast_zero, contDiffOn_zero] using L.continuousOrders hd hR hc m
  have cw : ContinuousOn L.w (Icc 0 R) := by
    simpa only [Chart.higher_zero] using (L.bootstrap 0 cz 0).continuousOn
  exact (D.V.continuous.comp_continuousOn cw).congr L.force

theorem timeOfDerivative
    (hR : R < H) (hder : ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt (classOn H u) (forceClass ν.val H u t) (Ici 0) t) :
    TimeFacts P ν 0 R L.z := by
  refine ⟨⟨L.w,L.rateCore,?_,L.bootstrap⟩,?_⟩
  · intro t ht n
    rw [L.rateEq t ht]
  · intro n t ht
    have dh := (hder t ⟨ht.1.le,ht.2.trans hR⟩).hasDerivAt (Ici_mem_nhds ht.1)
    have hL := (twice (angular d)).hasFDerivAt.comp_hasDerivAt t
      ((D.readBand n 1).hasFDerivAt.comp_hasDerivAt t dh)
    apply (hL.congr_deriv (L.bandForce n (t := t) ⟨ht.1.le,ht.2.le⟩)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    change B (angular d) n (twice (angular d) (L.z s)) =
      twice (angular d) (D.readBand n 1 (classOn H u s))
    rw [L.bandVelocity n hs]
    exact (twice_comm (angular d) (weight (angular d) n) (L.z s)).symm

theorem smoothOfDerivative (hd : 2 ≤ d) (hR : R ∈ Ioo (0 : ℝ) H)
    (hder : ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt (classOn H u) (forceClass ν.val H u t) (Ici 0) t) :
    SmoothSlab (angular d) 0 R L.z := by
  have hc : ContinuousOn (classOn H u) (Ico 0 H) :=
    fun t ht => (hder t ht).continuousWithinAt.mono (fun _ hs => hs.1)
  exact ⟨L.core, (upgrade le_rfl hR.1 L.core (L.continuousOrders hd hR.2 hc)
    (L.timeOfDerivative hR.2 hder)).1⟩

include L in
theorem smoothOrigin (hd : 2 ≤ d) (hR : R ∈ Ioo (0 : ℝ) H)
    (kernel : OriginKernel d) (hder : ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt (classOn H u) (forceClass ν.val H u t) (Ici 0) t) :
    ContDiffOn ℝ ∞ (fun t => recoveredPressure u t 0) (Icc 0 R) := by
  obtain ⟨K, hK⟩ := kernel
  have hz := (L.smoothOfDerivative hd hR hder).2 1
  apply ((K.contDiff.comp_contDiffOn hz).clm_apply hz).congr
  intro t ht
  change recoveredPressure u t 0 =
    K ((angular d).higher 1 (L.z t)) ((angular d).higher 1 (L.z t))
  rw [← hK _ (L.core t ht)]
  change recoveredPressure u t 0 = recoveredPressure (fun _ => wholeVelocity (L.z t)) 0 0
  simp only [recoveredPressure, L.represents t ht]

include L in
/-- If P18 is available directly, restrict it to the spatial origin on
the half-open prefix. This proof needs no separate kernel hypothesis. -/
theorem smoothOriginViaOutput (hd : 2 ≤ d) (hR : R ∈ Ioo (0 : ℝ) H)
    (pressure : ∀ s T z, SmoothSlab (angular d) s T z →
      ContDiffOn ℝ ∞ (fun w : ℝ × Euclidean.Space d =>
        wholeQ (z w.1) w.2) {w | w.1 ∈ tailSet s T})
    (hder : ∀ t ∈ Ico (0 : ℝ) H,
      HasDerivWithinAt (classOn H u) (forceClass ν.val H u t) (Ici 0) t) :
    ContDiffOn ℝ ∞ (fun t => recoveredPressure u t 0) (Ico 0 R) := by
  have hq := pressure 0 R L.z (L.smoothOfDerivative hd hR hder)
  have hg : ContDiff ℝ ∞ (fun t : ℝ => (t, (0 : Euclidean.Space d))) :=
    contDiff_id.prodMk contDiff_const
  have hm : MapsTo (fun t : ℝ => (t, (0 : Euclidean.Space d))) (Ico 0 R)
      {w | w.1 ∈ tailSet 0 R} :=
    fun _ ht => ⟨ht.1, Or.inl rfl, ht.2⟩
  apply (hq.comp hg.contDiffOn hm).congr
  intro t ht
  change recoveredPressure u t 0 = recoveredPressure (fun _ => wholeVelocity (L.z t)) 0 0
  simp only [recoveredPressure, L.represents t ⟨ht.1,ht.2.le⟩]

end PrefixLift

/-- The witness is available for arbitrary Euclidean data, before
specializing the competitor to the subspace datum of WholeEquations. -/
structure DecoderFamily where
  decoder : ∀ d : ℕ, 2 ≤ d → Decoder d
  lift : ∀ {d : ℕ} (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    {H : ℝ} {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d},
    Euclidean.Evolution ν.val a u p (ENNReal.ofReal H) →
    ∀ R ∈ Ioo (0 : ℝ) H, Nonempty (PrefixLift (decoder d hd) (WP d hd) ν H R u)

theorem decoderEquations (F : DecoderFamily) {d : ℕ} (hd : 2 ≤ d)
    (ν : MMSM.RealViscosity) (tr : WholeTransform d) :
    WholeEquations hd (WP d hd) ν where
  transform := tr
  competitors := by
    intro a u p H sol R hR
    obtain ⟨L⟩ := F.lift hd ν sol R hR
    refine ⟨L.z, fun t ht => ⟨L.core t ht, L.represents t ht⟩, L.orders 1, ?_⟩
    intro n
    refine ⟨(F.decoder d hd).readBand n 1, fun _ ht => L.bandVelocity n ht, ?_⟩
    intro t ht
    simpa only [timeRHS, forcing, sub_eq_add_neg] using
      L.bandForce n (t := t) ⟨ht.1.le, ht.2.le⟩

/-- Only the slice tests W02 and the pressure-defect test W03. -/
structure WholeLocal : Prop where
  slices : ∀ {d : ℕ}, 2 ≤ d → ∀ {ν H : ℝ}, 0 < ν → 0 < H →
    ∀ {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d},
    Euclidean.Evolution ν a u p (ENNReal.ofReal H) →
    ∀ t ∈ Ico (0 : ℝ) H, SliceBounds u t
  harmonic : ∀ {d : ℕ}, 2 ≤ d → ∀ {ν H : ℝ}, 0 < ν → 0 < H →
    ∀ {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d},
    Euclidean.Evolution ν a u p (ENNReal.ofReal H) →
    ∀ t ∈ Ioo (0 : ℝ) H, ∀ φ : Euclidean.Field d,
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, ⟪Euclidean.gradient (p t) x - Euclidean.gradient (recoveredPressure u t) x,
      Euclidean.laplacian φ x⟫_ℝ) = 0

private theorem assembleWholeFacts (F : DecoderFamily)
    (dense : ∀ {d : ℕ}, 2 ≤ d → Dense (laplaceTests d))
    (loc : WholeLocal)
    (origin : ∀ {d : ℕ} (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
      {u : Euclidean.Velocity d} {H R : ℝ}, R ∈ Ioo (0 : ℝ) H →
      PrefixLift (F.decoder d hd) (WP d hd) ν H R u →
      (∀ t ∈ Ico (0 : ℝ) H,
        HasDerivWithinAt (classOn H u) (forceClass ν.val H u t) (Ici 0) t) →
      ContDiffOn ℝ ∞ (fun t => recoveredPressure u t 0) (Ico 0 R)) :
    WholeFacts where
  dense := dense
  estimates := by
    intro d hd ν H hν hH a u p sol
    let visc : MMSM.RealViscosity := ⟨ν,hν⟩
    refine ⟨loc.slices hd hν hH sol, loc.harmonic hd hν hH sol, ?_, ?_, ?_⟩
    · intro R hR
      obtain ⟨L⟩ := F.lift hd visc sol R hR
      exact L.forceBound
    · intro hc t ht
      obtain ⟨R,htR,hRH⟩ := exists_between ht.2
      have hR : R ∈ Ioo (0 : ℝ) H := ⟨ht.1.trans_lt htR,hRH⟩
      obtain ⟨L⟩ := F.lift hd visc sol R hR
      apply (L.forceContinuous hd hRH hc t ⟨ht.1,htR.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htR)]
        with s hs hlt
      exact ⟨hs.1, le_of_lt hlt⟩
    · intro hder t ht
      obtain ⟨R,htR,hRH⟩ := exists_between ht.2
      have hR : R ∈ Ioo (0 : ℝ) H := ⟨ht.1.trans_lt htR,hRH⟩
      obtain ⟨L⟩ := F.lift hd visc sol R hR
      apply (origin hd visc hR L hder t ⟨ht.1,htR⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htR)]
        with s hs hlt
      exact ⟨hs.1, hlt⟩

theorem decoderWholeFacts (F : DecoderFamily)
    (dense : ∀ {d : ℕ}, 2 ≤ d → Dense (laplaceTests d))
    (loc : WholeLocal) (kernels : ∀ d : ℕ, 2 ≤ d → OriginKernel d) :
    WholeFacts := by
  apply assembleWholeFacts F dense loc
  intro d hd ν u H R hR L hder
  exact (L.smoothOrigin hd hR (kernels d hd) hder).mono (fun _ ht => ⟨ht.1,ht.2.le⟩)

theorem decoderWholeFactsViaOutput (F : DecoderFamily)
    (dense : ∀ {d : ℕ}, 2 ≤ d → Dense (laplaceTests d))
    (loc : WholeLocal)
    (outputs : ∀ (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity), WholeTests (WP d hd) ν) :
    WholeFacts := by
  apply assembleWholeFacts F dense loc
  intro d hd ν u H R hR L hder
  exact L.smoothOriginViaOutput hd hR (outputs d hd ν).pressure hder

end MMSMPhysical.LocalNative.PWBridges
end
