import MMSMPhysical.TotalAction.Realize.Spine.Spectrum
import MMSMPhysical.TotalAction.Realize.Spine.BallLimit
import MMSMPhysical.TotalAction.Realize.Spine.Periodic

/-!
BX35. Both conclusions concern the supremum of the original action.
Convergence of the rescaled Fourier transform is an analytic input.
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

variable (i : MMSM.Case) (ν : MMSM.RealViscosity)

theorem native_limit (hd : 5 ≤ i.1.val) (s : RawBands i ν)
    (a : Data i) (ha : duration i ν a = ⊤)
    {L : ℝ} (p : Late.Translated i.1.val ν.val L (chargeAt i ν a)) :
    Tendsto (fun t : ℝ => t ^ ((i.1.val : ℝ) + 1/2) * chargeAt i ν a t) atTop (𝓝 L) ∧
    Tendsto (fun t : ℝ => t ^ (2*i.1.val) *
      ((J i ν a).toReal - (cost ν.val (duration i ν a) (Q i ν a) t).toReal)) atTop
      (𝓝 (L ^ 2 / (2 * (i.1.val : ℝ) * ν.val ^ 3))) := by
  obtain ⟨⟨A,w⟩,b⟩ := s a ha
  have q := q_read i ν a ha
  have hf := strips_total (by omega) ν.property w b q
  have h := p.profile hd ν.property
  rw [global_J i ν a ha, ha]
  exact ⟨h.charge_limit, Late.tail_limit hd ν.property w.continuous q hf h⟩

theorem native_periodic (hd : 3 ≤ i.1.val) (a : Data i) (ha : duration i ν a = ⊤)
    {A : ℝ → ℝ} (w : OnRay ν.val (kinetic i ν a) A (chargeAt i ν a))
    (hP : ∀ t, 0 < t → (4 * Real.pi ^ 2) * kinetic i ν a t ≤ A t)
    (s : Late.MovingStrips i.1.val ν.val (kinetic i ν a) (chargeAt i ν a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      (J i ν a).toReal - (cost ν.val (duration i ν a) (Q i ν a) T).toReal ≤
        C * Real.exp (-(16 * Real.pi ^ 2 * ν.val * T)) := by
  obtain ⟨C,hC,h⟩ := Late.periodic_tail hd ν.property
    (by positivity : 0 < 4 * Real.pi ^ 2) w hP s (q_read i ν a ha)
  rw [global_J i ν a ha, ha]
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  rw [show 16 * Real.pi ^ 2 * ν.val * t = 4 * ν.val * (4 * Real.pi ^ 2) * t by ring]
  exact ht

namespace Moments
open ModifiedNSE.Euclidean

variable {d : ℕ}

abbrev Tensor (d : ℕ) := Fin d → Fin d → ℝ

def initialTensor (u : ModifiedNSE.Euclidean.Field d) : Tensor d :=
  fun j k => ∫ x : Space d, u x j * x k

def stressTensor (u : ModifiedNSE.Euclidean.Velocity d) : Tensor d :=
  fun j k => ∫ t in Ici (0 : ℝ), ∫ x : Space d, u t x j * u t x k

def applyTensor (B : Tensor d) (y : Space d) : Space d :=
  WithLp.toLp 2 (fun j => ∑ k : Fin d, B j k * y k)

def projected (y z : Space d) : Space d := z - (⟪y,z⟫ / ‖y‖ ^ 2) • y

/-- The factor −i is a fixed isometry. It is included so the local limit
is a statement about the complex vector, with its Euclidean norm. -/
def limiting (v : ℝ) (B G : Tensor d) (y : Space d) : EuclideanSpace ℂ (Fin d) :=
  let z := applyTensor B y + projected y (applyTensor G y)
  WithLp.toLp 2 (fun j => -Complex.I * (Real.exp (-(v * ‖y‖ ^ 2)) : ℂ) * (z j : ℂ))

def coefficient (v : ℝ) (B G : Tensor d) :=
  Late.profileIntegral volume d (limiting v B G)

/-- This formulation fixes both tensors by the actual fields. The
integrability hypotheses exclude default values of Bochner integrals. -/
structure FourierData (d : ℕ) (v : ℝ) (b : ModifiedNSE.Euclidean.Field d) (u : ModifiedNSE.Euclidean.Velocity d)
    (e R : ℝ → ℝ) where
  initial_ok : ∀ j k : Fin d, Integrable (fun x : Space d => b x j * x k)
  stress_ok : ∀ j k : Fin d, IntegrableOn
    (fun t => ∫ x : Space d, u t x j * u t x k) (Ici (0 : ℝ))
  spatial_ok : ∀ t, 0 ≤ t → ∀ j k : Fin d, Integrable (fun x : Space d => u t x j * u t x k)
  M : ℝ
  C : ℝ
  split : Late.Split (((d : ℝ)+2)/2) (e 0) M C e
  trunc : ℕ → ℝ → ℝ
  strip : ∀ t : ℝ, 0 < t → Eligible d v (e (t/2)) (t/2) →
    ∃ f : Strip d v (e (t/2)) (t/2) (radius d v (t/2)) (R t),
      ∀ m, trunc m t = f.trunc m
  V : ℝ → Space d → EuclideanSpace ℂ (Fin d)
  balls : Late.BallLimit volume d v trunc V (limiting v (initialTensor b) (stressTensor u))

def FourierData.translate {v : ℝ} {b : ModifiedNSE.Euclidean.Field d} {u : ModifiedNSE.Euclidean.Velocity d} {e R : ℝ → ℝ}
    (p : FourierData d v b u e R) (hv : 0 < v) (he : ∀ t, 0 ≤ t → 0 ≤ e t) :
    Late.Translated d v (coefficient v (initialTensor b) (stressTensor u)) R :=
  p.balls.translated hv R e p.M p.C p.split he p.strip

end Moments

/-- At the whole-space member of each dimension the coefficient in (74)
uses the selected velocity and the registered input. -/
theorem whole_moment_limit (hd : 5 ≤ i.1.val) (s : RawBands (i.1, .wholeSpace) ν)
    (a : Data (i.1, .wholeSpace)) (ha : duration (i.1, .wholeSpace) ν a = ⊤)
    (p : Moments.FourierData i.1.val ν.val (initial (i.1, .wholeSpace) a)
      ((pw.nativeFlows (i.1, .wholeSpace) ν).velocity a)
      (kinetic (i.1, .wholeSpace) ν a) (chargeAt (i.1, .wholeSpace) ν a)) :
    let j : MMSM.Case := (i.1, .wholeSpace)
    let L := Moments.coefficient ν.val
      (Moments.initialTensor (d := i.1.val) (initial j a))
      (Moments.stressTensor (d := i.1.val) ((pw.nativeFlows j ν).velocity a))
    Tendsto (fun t : ℝ => t ^ ((i.1.val : ℝ) + 1/2) * chargeAt j ν a t) atTop (𝓝 L) ∧
    Tendsto (fun t : ℝ => t ^ (2*i.1.val) *
      ((J j ν a).toReal - (cost ν.val (duration j ν a) (Q j ν a) t).toReal)) atTop
      (𝓝 (L ^ 2 / (2 * (i.1.val : ℝ) * ν.val ^ 3))) :=
  native_limit (i.1, .wholeSpace) ν hd s a ha
    (p.translate ν.property (fun _ _ => ENNReal.toReal_nonneg))

/-- The same probe exceptional set works before the viscosity is chosen.
The implication from a nonzero probe to strict positivity is analytic. -/
theorem positive_on_global (L : StrongDual ℝ (Data i)) (x : Data i) (hx : L x ≠ 0)
    (c : MMSM.RealViscosity → Data i → ℝ)
    (h : ∀ v a, duration i v a = ⊤ → L a ≠ 0 → 0 < c v a) :
    ∀ᵐ a ∂selectedLaw i, ∀ v, duration i v a = ⊤ → 0 < c v a := by
  have he : ∀ᵐ a ∂selectedLaw i, L a ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using probe_null i L x hx
  filter_upwards [he] with a ha
  exact fun v hv => h v a hv ha

end MMSMPhysical.TotalAction.Realize
end
