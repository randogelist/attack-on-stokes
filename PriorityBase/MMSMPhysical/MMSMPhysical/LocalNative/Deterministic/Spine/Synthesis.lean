import MMSMPhysical.LocalNative.Deterministic.Spine.Order
import ModifiedNSE.PhysicalFourierSynthesis

/-! The inverse transforms and the pressure are fixed before any trajectory is given. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {M : Chart d Ω}

structure Model (i : MMSM.Case) (M : Chart d Ω) where
  lift : SpaceField i → M.X
  bound : ∀ u, ENNReal.ofReal (‖lift u‖ ^ 2) ≤ charge i u
  velocity : M.X → SpaceField i
  pressure : SpaceField i → ScalarField i

def coefficients (M : Chart d Ω) (z : M.X) (k : Ω) : Fiber d :=
  (Real.sqrt (M.bessel k ^ d))⁻¹ • z.val k

def torusVelocity (z : (lattice d).X) : Physical.Field d :=
  PhysicalFourierSynthesis.field (fun k j => coefficients (lattice d) z k j)

def torusPressure (v : Physical.Field d) (x : Periodic.Torus d) : ℝ :=
  (PhysicalFourierSynthesis.scalar (fun k : Mode d =>
    -∑ i : Fin d, ∑ j : Fin d,
      ((k i : ℂ) * (k j : ℂ) / ((latticeSq k : ℝ) : ℂ)) *
        UnitAddTorus.mFourierCoeff (fun y => ((v y i * v y j : ℝ) : ℂ)) k) x).re

def wholeVelocity (z : (angular d).X) (x : Euclidean.Space d) : Euclidean.Space d :=
  WithLp.toLp 2 fun j => (𝓕⁻ (fun η : Euclidean.Space d =>
    coefficients (angular d) z ((2 * Real.pi) • η) j) x).re

def torusModel (d : ℕ) (hd : 2 ≤ d) :
    Model (⟨d,hd⟩, .torus) (lattice d) where
  lift := @periodicLift d
  bound := @periodic_bound d
  velocity := @torusVelocity d
  pressure := @torusPressure d

def wholeModel (d : ℕ) (hd : 2 ≤ d) :
    Model (⟨d,hd⟩, .wholeSpace) (angular d) where
  lift := @angularLift d
  bound := @angular_bound d
  velocity := @wholeVelocity d
  pressure v := recoveredPressure (d := d) (fun _ => v) 0

def CoreLaw (S : Model i M) : Prop :=
  ∀ z ∈ M.smoothCore, S.lift (S.velocity z) = bridge M z ∧
    ENNReal.ofReal (‖S.lift (S.velocity z)‖ ^ 2) = charge i (S.velocity z)

def TorusTransform (d : ℕ) : Prop :=
  ∀ z ∈ (lattice d).smoothCore, Periodic.Admissible (torusVelocity z) ∧
    ∀ k, periodicCoeff (torusVelocity z) k = ratio (lattice d) k • z.val k

def WholeTransform (d : ℕ) : Prop :=
  ∀ z ∈ (angular d).smoothCore, ∃ h : Euclidean.FiniteSlice (wholeVelocity z),
    Euclidean.fieldCharge (wholeVelocity z) < ⊤ ∧
    AttackOnStokes.Bridges.EuclideanSobolev.divergence (Angular.input (wholeVelocity z) h) = 0 ∧
    Angular.first (wholeVelocity z) h ∧
    ∀ᵐ k ∂(angular d).μ,
      angularCoeff (wholeVelocity z) h k = ratio (angular d) k • z.val k

theorem torus_core (hd : 2 ≤ d) (h : TorusTransform d) : CoreLaw (torusModel d hd) := by
  intro z hz
  obtain ⟨ha,hc⟩ := h z hz
  refine ⟨periodicLift_eq (torusVelocity z) (bridge (lattice d) z) ?_,
    periodic_charge_exact _ ha⟩
  intro k
  exact (Measure.ae_count_iff.mp (bridge_ae (lattice d) z) k).trans (hc k).symm

theorem whole_core (hd : 2 ≤ d) (h : WholeTransform d) : CoreLaw (wholeModel d hd) := by
  intro z hz
  obtain ⟨hf,hq,hdv,ho,hc⟩ := h z hz
  obtain ⟨he,hcharge⟩ := Angular.native hd _ hf hq hdv ho
  refine ⟨?_,hcharge⟩
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [he,hc,bridge_ae (angular d) z] with k h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃.symm)

namespace Model
variable (S : Model i M)

def high (u : SpaceField i) := M.raise (S.lift u)
def read (x : M.X) : SpaceField i × ScalarField i :=
  let v := S.velocity (fromTrace M x)
  (v, S.pressure v)

def Represented (u : SpaceField i) : Prop := ∃ z ∈ M.smoothCore, S.velocity z = u

theorem identify (h : CoreLaw S) {u : SpaceField i} (hu : S.Represented u) :
    S.high u ∈ M.smoothCore ∧ S.velocity (S.high u) = u ∧ bridge M (S.high u) = S.lift u := by
  obtain ⟨z,hz,rfl⟩ := hu
  rw [high,(h z hz).1,raise_bridge]
  exact ⟨hz,rfl,rfl⟩

theorem read_lower {z : M.X} (hz : z ∈ M.smoothCore) :
    S.read (M.lower z) = (S.velocity z,S.pressure (S.velocity z)) := by
  simp only [read,fromTrace_lower M hz]

theorem read_high (h : CoreLaw S) {u : SpaceField i} (hu : S.Represented u) :
    S.read (M.lower (S.high u)) = (u,S.pressure u) := by
  obtain ⟨hz,he,_⟩ := S.identify h hu
  rw [S.read_lower hz,he]

theorem read_bound (h : CoreLaw S) (hd : 1 ≤ d) (z : M.X) :
    charge i (S.read (M.lower z)).1 ≤ ENNReal.ofReal (‖M.half z‖ ^ 2) := by
  obtain ⟨hl,hq⟩ := h _ (fromTrace_good M (M.lower z))
  change charge i (S.velocity (fromTrace M (M.lower z))) ≤ _
  rw [← hq,hl]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (fromTrace_norm M hd z) 2)

theorem read_inverse (h : CoreLaw S) {y : M.X} (hy : M.canRaise y)
    (hz : M.raise y ∈ M.smoothCore) : S.lift (S.read (M.lower (M.raise y))).1 = y := by
  rw [S.read_lower hz]
  exact (h _ hz).1.trans (bridge_raise M hy)

end Model
end MMSMPhysical.LocalNative.Deterministic
end
