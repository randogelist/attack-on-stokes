import MMSMPhysical.LocalNative.PWBridges.Spine.Decoder
import MMSMPhysical.LocalNative.PWBridges.Spine.Flux
import MMSMPhysical.LocalNative.PWBridges.Spine.Readout

/-!
BX02 to BX13, BX15 and BX16. Use the same spatial rate at all times,
before imposing any time equation. The second-order bound here only
needs a finite constant. It makes no claim to the sharper paper constant.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.PWBridges
open CXCore Deterministic
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
  {M : Chart d Ω}

namespace Flux

section Quadratic
variable {X : Type*} [NormedAddCommGroup X]

private def HasQuadBound (f : X → X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * ‖x‖^2

private theorem quadTerm [NormedSpace ℝ X] (G : X →L[ℝ] X →L[ℝ] X) (A B : X →L[ℝ] X) :
    HasQuadBound (fun x => G (A x) (B x)) := by
  refine ⟨‖G‖ * ‖A‖ * ‖B‖, by positivity, ?_⟩
  intro x
  calc
    ‖G (A x) (B x)‖ ≤ ‖G (A x)‖ * ‖B x‖ := (G (A x)).le_opNorm _
    _ ≤ (‖G‖ * (‖A‖ * ‖x‖)) * (‖B‖ * ‖x‖) :=
      mul_le_mul ((G.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)))
        (B.le_opNorm x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem quadAdd {f g : X → X} (hf : HasQuadBound f) (hg : HasQuadBound g) :
    HasQuadBound (fun x => f x + g x) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro x
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha x) (hb x))

private theorem quadSub {f g : X → X} (hf : HasQuadBound f) (hg : HasQuadBound g) :
    HasQuadBound (fun x => f x - g x) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro x
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha x) (hb x))

private theorem quadSum (f : Fin d → X → X) (hf : ∀ i, HasQuadBound (f i))
    (s : Finset (Fin d)) : HasQuadBound (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,fun x => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact quadAdd (hf i) ih

end Quadratic

/-- Only one expansion of the lifted flux is needed for W04. -/
private theorem liftedOneBound (P : ProductFacts M) :
    HasQuadBound (fun x => lifted P 1 (M.half x) (M.half x)) := by
  let G := graphFlux P
  let J := (twice M).comp M.half
  let A := fun i : Fin d => (axis P i).comp M.half
  have hs := quadSum (fun (i : Fin d) (x : M.X) => G (A i x) (A i x))
    (fun i => quadTerm G (A i) (A i)) Finset.univ
  have h := quadSub (quadSub (quadAdd (quadTerm G M.half J) (quadTerm G J M.half))
    (quadTerm G J J)) (quadAdd hs hs)
  exact h

private theorem viscousBound {x : M.X} (hx : x ∈ M.smoothCore) :
    ‖M.higher 2 x - x‖ ≤ ‖M.higher 2 x‖ := by
  apply le_trans _ (one_mul ‖M.higher 2 x‖).le
  apply M.scale_bound _ _ zero_le_one
  filter_upwards [higher_spec M hx 2, Lp.coeFn_sub (M.higher 2 x).val x.val] with ξ he hs
  change ‖((M.higher 2 x).val - x.val) ξ‖ ≤ _
  rw [hs, Pi.sub_apply, he, Chart.higherRaw, one_mul]
  have hb : 1 ≤ M.bessel ξ ^ 2 := one_le_pow₀ (M.one_le_bessel ξ)
  have heq : M.bessel ξ ^ 2 • x.val ξ - x.val ξ =
      (M.bessel ξ ^ 2 - 1) • x.val ξ := by rw [sub_smul, one_smul]
  rw [heq, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hb),
    Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (norm_nonneg _)

theorem rateBound (P : ProductFacts M) (ν : MMSM.RealViscosity) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ M.smoothCore, ‖rateOrder P ν 0 x‖ ≤
      ν.val * ‖M.higher 2 x‖ + C * ‖M.higher 2 x‖^2 := by
  obtain ⟨C,hC,h⟩ := liftedOneBound P
  refine ⟨C,hC,?_⟩
  intro x hx
  change ‖(-ν.val) • (M.higher 2 x - M.higher 0 x) -
    lifted P 1 (M.half (M.higher 2 x)) (M.half (M.higher 2 x))‖ ≤ _
  rw [M.higher_zero]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_neg, Real.norm_of_nonneg ν.property.le]
  exact add_le_add (mul_le_mul_of_nonneg_left (viscousBound hx) ν.property.le)
    (h (M.higher 2 x))

end Flux

/-- No free choice of the derivative path or its estimates. -/
structure CanonicalPrefix (D : Decoder d) (P : ProductFacts (angular d))
    (ν : MMSM.RealViscosity) (H R : ℝ) (u : Euclidean.Velocity d) where
  z : ℝ → (angular d).X
  core : ∀ t ∈ Icc (0 : ℝ) R, z t ∈ (angular d).smoothCore
  represents : ∀ t ∈ Icc (0 : ℝ) R, wholeVelocity (z t) = u t
  velocity : ∀ t ∈ Icc (0 : ℝ) R, classOn H u t = D.V (z t)
  force : ∀ t ∈ Icc (0 : ℝ) R, forceClass ν.val H u t = D.V (Flux.rateOrder P ν 0 (z t))
  orders : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ t ∈ Icc (0 : ℝ) R, ‖(angular d).higher m (z t)‖ ≤ K

def CanonicalPrefix.toPrefixLift {D : Decoder d} {P : ProductFacts (angular d)}
    {ν : MMSM.RealViscosity} {H R : ℝ} {u : Euclidean.Velocity d}
    (L : CanonicalPrefix D P ν H R u) : PrefixLift D P ν H R u where
  z := L.z
  w := fun t => Flux.rateOrder P ν 0 (L.z t)
  core := L.core
  represents := L.represents
  velocity := L.velocity
  force := L.force
  orders := L.orders
  rateCore t ht := Flux.rate_core P ν (Translation.whole_wave d) (L.core t ht)
  rateEq t ht := Flux.rate_zero P ν (Translation.whole_wave d) (L.core t ht)
  bootstrap _ hj m := Flux.rate_smooth P ν (Translation.whole_wave d) L.core hj m
  rateBound := by
    obtain ⟨C,hC,h⟩ := Flux.rateBound P ν
    exact ⟨C,hC,fun t ht => h _ (L.core t ht)⟩

structure CanonicalFamily where
  decoder : ∀ d : ℕ, 2 ≤ d → Decoder d
  lift : ∀ {d : ℕ} (hd : 2 ≤ d) (ν : MMSM.RealViscosity)
    {H : ℝ} {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d},
    Euclidean.Evolution ν.val a u p (ENNReal.ofReal H) →
    ∀ R ∈ Ioo (0 : ℝ) H, Nonempty (CanonicalPrefix (decoder d hd) (WP d hd) ν H R u)

def CanonicalFamily.toDecoderFamily (F : CanonicalFamily) : DecoderFamily where
  decoder := F.decoder
  lift := by
    intro d hd ν H a u p sol R hR
    obtain ⟨L⟩ := F.lift hd ν sol R hR
    exact ⟨L.toPrefixLift⟩

/-- The irreducible prefix data here concern just the velocity. -/
structure FourierPrefix (R : ℝ) (u : Euclidean.Velocity d) where
  z : ℝ → (angular d).X
  core : ∀ t ∈ Icc (0 : ℝ) R, z t ∈ (angular d).smoothCore
  represents : ∀ t ∈ Icc (0 : ℝ) R, wholeVelocity (z t) = u t
  orders : ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ t ∈ Icc (0 : ℝ) R, ‖(angular d).higher m (z t)‖ ≤ K

structure FourierFamily where
  decoder : ∀ d : ℕ, 2 ≤ d → Decoder d
  agrees : ∀ (d : ℕ) (hd : 2 ≤ d), ∀ z ∈ (angular d).smoothCore,
    (decoder d hd).V z =ᵐ[volume] wholeVelocity z
  lift : ∀ {d : ℕ}, 2 ≤ d → ∀ (ν : MMSM.RealViscosity)
    {H : ℝ} {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d},
    Euclidean.Evolution ν.val a u p (ENNReal.ofReal H) →
    ∀ R ∈ Ioo (0 : ℝ) H, Nonempty (FourierPrefix R u)

namespace FourierFamily
variable {P : ProductFacts (angular d)} {ν : MMSM.RealViscosity}

/-- Insert the first spatial order of the canonical rate into the static
momentum identity. The physical velocity of that rate is the force. -/
theorem physicalRate (obs : WholeObservation P) (force : WholeForce obs ν)
    {z : (angular d).X} (hz : z ∈ (angular d).smoothCore) (x : Euclidean.Space d) :
    ν.val • Euclidean.laplacian (wholeVelocity z) x - advect (wholeVelocity z) x -
      Euclidean.gradient (wholeQ z) x = wholeVelocity (Flux.rateOrder P ν 0 z) x := by
  let w := Flux.rateOrder P ν 0 z
  have hw : w ∈ (angular d).smoothCore := Flux.rate_core P ν (Translation.whole_wave d) hz
  have h₁ : (angular d).lower ((angular d).higher 1 w) = w := by
    simpa only [Chart.higher_zero] using Observation.lower_higher hw 0
  have hr : twice (angular d) ((angular d).lower ((angular d).higher 1 w)) =
      timeRHS P ν z := by
    rw [h₁]
    exact Flux.rate_zero P ν (Translation.whole_wave d) hz
  have eq := force z hz _ hr x
  change _ = wholeVelocity w x
  rw [obs.velocity w hw x, ← eq]
  unfold Observation.observe advect
  abel

/-- W02 alone is enough. In particular W03 may use this constructor
before the two local facts are packaged together. -/
def canonicalOfSlices (F : FourierFamily)
    (slices : ∀ {d : ℕ}, 2 ≤ d → ∀ {ν H : ℝ}, 0 < ν → 0 < H →
      ∀ {a : Euclidean.Datum d} {u : Euclidean.Velocity d} {p : Euclidean.Pressure d},
      Euclidean.Evolution ν a u p (ENNReal.ofReal H) →
      ∀ t ∈ Ico (0 : ℝ) H, SliceBounds u t)
    (obs : ∀ (d : ℕ) (hd : 2 ≤ d), WholeObservation (WP d hd))
    (forces : ∀ (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity), WholeForce (obs d hd) ν) :
    CanonicalFamily where
  decoder := F.decoder
  lift := by
    intro d hd ν H a u p sol R hR
    obtain ⟨L⟩ := F.lift hd ν sol R hR
    have hH : 0 < H := hR.1.trans hR.2
    have active (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) : t ∈ Ico (0 : ℝ) H :=
      ⟨ht.1,ht.2.trans_lt hR.2⟩
    refine ⟨⟨L.z,L.core,L.represents,?_,?_,L.orders⟩⟩
    · intro t ht
      apply Lp.ext
      have ha := classOn_ae (v := u) (active t ht) (velocity_mem hH sol (active t ht))
      have hb := F.agrees d hd _ (L.core t ht)
      rw [L.represents t ht] at hb
      exact ha.trans hb.symm
    · intro t ht
      have hs := slices hd ν.property hH sol t (active t ht)
      have ha := hs.force_ae ν.val (active t ht) (smooth_velocity hH sol (active t ht))
      have hw := Flux.rate_core (WP d hd) ν (Translation.whole_wave d) (L.core t ht)
      have hb := F.agrees d hd _ hw
      have hq : recoveredPressure u t = wholeQ (L.z t) := by
        funext x
        change recoveredPressure u t x = recoveredPressure (fun _ => wholeVelocity (L.z t)) 0 x
        simp only [recoveredPressure, L.represents t ht]
      apply Lp.ext
      filter_upwards [ha,hb] with x hx hy
      change forceClass ν.val H u t x = ν.val • Euclidean.laplacian (u t) x -
        advect (u t) x - Euclidean.gradient (recoveredPressure u t) x at hx
      rw [hx,hy,hq,← L.represents t ht]
      exact physicalRate (obs d hd) (forces d hd ν) (L.core t ht) x

def canonical (F : FourierFamily) (loc : WholeLocal)
    (obs : ∀ (d : ℕ) (hd : 2 ≤ d), WholeObservation (WP d hd))
    (forces : ∀ (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity), WholeForce (obs d hd) ν) :
    CanonicalFamily :=
  F.canonicalOfSlices loc.slices obs forces

end FourierFamily
end MMSMPhysical.LocalNative.PWBridges
end
