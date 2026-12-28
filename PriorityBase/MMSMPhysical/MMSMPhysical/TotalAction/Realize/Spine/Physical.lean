import MMSMPhysical.TotalAction.main
import MMSMPhysical.TotalAction.Realize.Spine.Assembly

/-!
BX30–34. Attach the estimates to the selected PW velocity, the original
fourth-power density, and the original r4 action. Every analytic input
is visible in the declaration that consumes it.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open Set Filter Topology
open scoped ENNReal RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize
open Native CXCore

def mass : ∀ i : MMSM.Case, SpaceField i → ℝ≥0∞
  | (d, .torus), u =>
      ∫⁻ x : ModifiedNSE.Periodic.Torus d.val, ENNReal.ofReal (‖u x‖ ^ 2)
  | (d, .wholeSpace), u =>
      ∫⁻ x : ModifiedNSE.Euclidean.Space d.val, ENNReal.ofReal (‖u x‖ ^ 2)

variable (i : MMSM.Case) (ν : MMSM.RealViscosity)

def initialEnergy (a : Data i) : ℝ := (mass i (initial i a)).toReal

def kinetic (a : Data i) (t : ℝ) : ℝ :=
  (mass i ((pw.nativeFlows i ν).velocity a t)).toReal

theorem kinetic_zero (a : Data i) : kinetic i ν a 0 = initialEnergy i a := by
  rw [kinetic, (pw.nativeFlows i ν).starts, initialEnergy]

/-- At every active time, even on a finite lifetime, the square is read
without taking the real part of an infinite charge. -/
theorem active_charge (a : Data i) (t : ℝ) (ht : 0 ≤ t)
    (hl : ENNReal.ofReal t < duration i ν a) :
    charge i ((pw.nativeFlows i ν).velocity a t) < ⊤ ∧
    Q i ν a t = ENNReal.ofReal (chargeAt i ν a t ^ 2) := by
  obtain ⟨B,hB,h⟩ := (pw.nativeFlows i ν).compact_charge a t ht hl
  have hf : charge i ((pw.nativeFlows i ν).velocity a t) < ⊤ :=
    (h t ⟨ht, le_rfl⟩).trans_lt hB
  refine ⟨hf, ?_⟩
  unfold chargeAt
  rw [fourth, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf.ne]

theorem global_J (a : Data i) (ha : duration i ν a = ⊤) :
    J i ν a = total (series ν.val ⊤ (Q i ν a)) := by
  unfold J
  rw [read_windows, ha]

/-- All information here is on global paths. -/
def RawBands : Prop :=
  ∀ a : Data i, duration i ν a = ⊤ →
    (∃ A, OnRay ν.val (kinetic i ν a) A (chargeAt i ν a)) ∧
      Strips i.1.val ν.val (kinetic i ν a 0) (chargeAt i ν a)

def RawTwo : Prop :=
  ∀ a : Data i, duration i ν a = ⊤ →
    ∃ A, OnRay ν.val (kinetic i ν a) A (chargeAt i ν a) ∧
      ∀ t, 0 < t → chargeAt i ν a t ^ 2 ≤ kinetic i ν a t * A t

section Lifts
variable {U₀ : Type*} [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀]
variable {Z : Type*} [NormedAddCommGroup Z]

theorem raw_of_frames
    (p : ∀ a : Data i, duration i ν a = ⊤ →
      ∃ x : RayLift U₀ Z ν.val (kinetic i ν a) (chargeAt i ν a), Frames x i.1.val) :
    RawBands i ν := by
  intro a ha
  obtain ⟨x,hx⟩ := p a ha
  exact ⟨⟨x.A, x.trace⟩, strips_of_frames x ν.property hx⟩

theorem raw_two_of_multiplier
    (p : ∀ a : Data i, duration i ν a = ⊤ →
      ∃ (x : RayLift U₀ Z ν.val (kinetic i ν a) (chargeAt i ν a)) (z : ℝ → U₀),
        (∀ t, 0 < t → x.A t = ‖z t‖ ^ 2) ∧
        ∀ t, 0 < t → chargeAt i ν a t = ⟪x.u t, z t⟫) :
    RawTwo i ν := by
  intro a ha
  obtain ⟨x,z,hz,hr⟩ := p a ha
  exact ⟨x.A,x.trace,x.interpolate z hz hr⟩
end Lifts

/-- (68) using the prescribed d-dependent scale, fixed before observation. -/
theorem bandInput (hd : 3 ≤ i.1.val) (s : RawBands i ν) : BandInput i ν := by
  intro a ha
  obtain ⟨⟨A,w⟩,p⟩ := s a ha
  obtain ⟨N,h⟩ := bands_on_ray hd ν.property w p
  exact ⟨N,kinetic i ν a 0,scale i.1.val ν.val,h⟩

theorem shells (hd : 3 ≤ i.1.val) (s : RawBands i ν) : ShellInput i ν :=
  shells_of_bands i ν (bandInput i ν hd s)

theorem shell_iff_scalar : ShellInput i ν ↔
    ∀ a : Data i, duration i ν a = ⊤ → ScalarDecay i.1.val (chargeAt i ν a) := by
  unfold ShellInput
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  exact spectral_iff_scalar (R := chargeAt i ν a)
    (fun _ _ => ENNReal.toReal_nonneg) (q_read i ν a ha)

theorem from_strips (hd : 5 ≤ i.1.val) (s : RawBands i ν) : Realization i ν :=
  Or.inl (shells i ν (by omega) s)

theorem two (s : RawTwo i ν) : EnergyTwo i ν := by
  intro a ha
  obtain ⟨A,w,hi⟩ := s a ha
  refine ⟨initialEnergy i a, ?_⟩
  intro n
  refine ⟨kinetic i ν a (horizon n), ?_⟩
  have hw := congrFun (read_windows i ν a) n
  rw [ha] at hw
  rw [hw, ← kinetic_zero i ν a]
  exact two_cost ν.property w (q_read i ν a ha) hi (horizon_pos n)

/-- BX33. All data, including finite lifetimes. The projected test and
moving trace use the actual native charge and the physical initial mass. -/
structure WeightedTests (a : Data i) where
  C : ℝ → ℝ
  D : ℝ → ℝ
  flux : ℝ → ℝ
  continuous : ∀ u, 0 < u → ENNReal.ofReal u < duration i ν a →
    ContinuousOn (chargeAt i ν a) (Icc 0 u)
  test : ∀ t, 0 < t → ENNReal.ofReal t < duration i ν a →
    SelfPair (factor i) (C t) (D t) (chargeAt i ν a t) (flux t)
  diff : ∀ t, 0 < t → ENNReal.ofReal t < duration i ν a →
    HasDerivAt C (2 * flux t - 2 * ν.val * D t) t
  moving : ∀ t, 0 < t → ENNReal.ofReal t < duration i ν a →
    MovingTrace ν.val (factor i) (order i) (initialEnergy i a) t (C t)

def tested (a : Data i) (p : WeightedTests i ν a) :
    EnergyData ν.val (factor i) (order i) (initialEnergy i a) (duration i ν a) (Q i ν a) where
  energy := ENNReal.toReal_nonneg
  C := p.C
  D := p.D
  R := chargeAt i ν a
  flux := p.flux
  continuous := p.continuous
  read := fun t ht hl => (active_charge i ν a t ht hl).2
  test := p.test
  diff := p.diff
  moving := p.moving

def energyInput (hd : 5 ≤ i.1.val) (a : Data i) (p : WeightedTests i ν a) :
    EnergyInput i ν a (initialEnergy i a) :=
  let w := (tested i ν a p).path ν.property (factor_pos i) (order_gt i hd)
  ⟨w.energy,w.C,w.nonneg,w.weighted,w.segment⟩

theorem from_weighted (hd : 5 ≤ i.1.val) (s : ∀ a, Nonempty (WeightedTests i ν a)) :
    Realization i ν := by
  right
  intro a
  obtain ⟨u⟩ := s a
  exact ⟨initialEnergy i a,⟨energyInput i ν hd a u⟩⟩

theorem physical_cutoff (hd : 5 ≤ i.1.val) (a : Data i) (s : WeightedTests i ν a) :
    (windows i ν ⌊Native.H i ν (initialEnergy i a)⌋₊ a ≠ ⊤ ↔ J i ν a < ⊤) ∧
    (J i ν a = ⊤ ↔ duration i ν a ≤ ENNReal.ofReal (Native.H i ν (initialEnergy i a))) :=
  one_index i ν hd a (initialEnergy i a) (energyInput i ν hd a s)

theorem physical_tail (hd : 3 ≤ i.1.val) (s : RawBands i ν)
    (a : Data i) (ha : duration i ν a = ⊤) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ T, horizon N ≤ T →
      (J i ν a).toReal - (cost ν.val (duration i ν a) (Q i ν a) T).toReal ≤
        (scale i.1.val ν.val ^ (i.1.val - 1) *
          (((2 : ℝ) ^ i.1.val - 1) * initialEnergy i a) ^ 2) /
          (((i.1.val - 2 : ℕ) : ℝ) * ν.val ^ 3 * T ^ (i.1.val - 2)) := by
  obtain ⟨⟨A,w⟩,p⟩ := s a ha
  rw [global_J i ν a ha, ha, ← kinetic_zero i ν a]
  exact sharp_tail hd ν.property w p (q_read i ν a ha)

end MMSMPhysical.TotalAction.Realize
end
