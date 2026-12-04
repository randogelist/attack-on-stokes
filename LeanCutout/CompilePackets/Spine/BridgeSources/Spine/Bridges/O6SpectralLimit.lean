import Spine.Bridges.O6NativeBalanceLimit
import Spine.Bridges.O2PeriodicSignedWork
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.LiminfLimsup

/-!
# O6: lower semicontinuity of the actual Fourier action

The spectral liminf inequality follows from modewise convergence on the
torus, or a.e. convergence of the actual L² Fourier representatives on
the whole space. These are explicit convergence inputs, not assumed
consequences of a weak local spatial limit. In particular the Euclidean
a.e. Fourier premise is stronger than local physical L² convergence.

The physical Galerkin weak limit must still be constructed from the
original datum. The lemmas below remove a separate action-density
lower-semicontinuity hypothesis once the indicated convergence is
available. No high-dimensional probability tightness is asserted.
-/
set_option autoImplicit false

namespace AttackOnStokes.Bridges.O6SpectralLimit
open MeasureTheory Set Filter
open scoped ENNReal Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O6PrefixExhaustion O6NativeBalanceLimit O2PeriodicSignedWork

noncomputable section

/-- The nonnegative Fourier moment is lower semicontinuous under
almost-everywhere convergence of its scalar spectral densities. -/
theorem moment_liminf {K : Type*} [MeasurableSpace K] (μ : Measure K)
    (f : ℕ → K → ℝ≥0∞) (g : K → ℝ≥0∞)
    (hm : ∀ j, AEMeasurable (f j) μ)
    (hc : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    (∫⁻ x, g x ∂μ) ≤ liminf (fun j => ∫⁻ x, f j x ∂μ) atTop := by
  calc
    _ ≤ ∫⁻ x, liminf (fun j => f j x) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hc] with x hx
      exact hx.liminf_eq.ge
    _ ≤ _ := lintegral_liminf_le' hm

/-- Lattice Fourier charge of the actual physical field. No uniform
higher Sobolev bound is needed, and the liminf retains infinity. -/
theorem torusSq_liminf_of_modes (d m : ℕ)
    (u : ℕ → Field (periodic d)) (a : Field (periodic d))
    (conv : ∀ k : Lattice d,
      Tendsto (fun j => torusFourier d (u j) k) atTop (𝓝 (torusFourier d a k))) :
    torusSq d m a ≤ liminf (fun j => torusSq d m (u j)) atTop := by
  let f (j : ℕ) (k : Lattice d) := ENNReal.ofReal (modeSq d m (u j) k)
  let g (k : Lattice d) := ENNReal.ofReal (modeSq d m a k)
  have hc : ∀ᵐ k ∂(Measure.count : Measure (Lattice d)),
      Tendsto (fun j => f j k) atTop (𝓝 (g k)) := by
    apply ae_of_all
    intro k
    by_cases hk : k = 0
    · simpa [f,g,modeSq,hk] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · let W : EuclideanSpace ℂ (Fin d) → ℝ≥0∞ :=
        fun z => ENNReal.ofReal (waveRadius d k ^ m * ‖z‖^2)
      have hW : Continuous W := by
        dsimp only [W]
        exact ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))
      simpa only [f,g,modeSq,hk,if_false,W,Function.comp_def] using
        (hW.continuousAt.tendsto.comp (conv k))
  have h := moment_liminf (Measure.count : Measure (Lattice d)) f g
    (fun j => (measurable_of_countable (f j)).aemeasurable) hc
  simpa only [f,g,lintegral_count,← torusSq_modes] using h

/-- Full-volume Fourier version. The hypothesis is on the physical
Plancherel representatives, not on a substitute spectral object. -/
theorem wholeSq_liminf_of_fourier_ae (d m : ℕ)
    (u : ℕ → Field (euclidean d)) (a : Field (euclidean d))
    (conv : ∀ᵐ ξ : Vec d ∂volume,
      Tendsto (fun j => wholeFourier d (u j) ξ) atTop (𝓝 (wholeFourier d a ξ))) :
    wholeSq d m a ≤ liminf (fun j => wholeSq d m (u j)) atTop := by
  let f (j : ℕ) (ξ : Vec d) :=
    ENNReal.ofReal ((2*Real.pi*‖ξ‖)^m * ‖wholeFourier d (u j) ξ‖^2)
  let g (ξ : Vec d) :=
    ENNReal.ofReal ((2*Real.pi*‖ξ‖)^m * ‖wholeFourier d a ξ‖^2)
  have hm (j : ℕ) : Measurable (f j) := by
    dsimp only [f]
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.mul measurable_norm).pow_const m).mul
        ((wholeFourier d (u j)).stronglyMeasurable.measurable.norm.pow_const 2))
  have hc : ∀ᵐ ξ : Vec d ∂volume,
      Tendsto (fun j => f j ξ) atTop (𝓝 (g ξ)) := by
    filter_upwards [conv] with ξ hξ
    let W : EuclideanSpace ℂ (Fin d) → ℝ≥0∞ :=
      fun z => ENNReal.ofReal ((2*Real.pi*‖ξ‖)^m * ‖z‖^2)
    have hW : Continuous W := by
      dsimp only [W]
      exact ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))
    exact hW.continuousAt.tendsto.comp hξ
  exact moment_liminf volume f g (fun j => (hm j).aemeasurable) hc

/-- Passing from the squared midpoint charge to the quartic normalized
action density preserves the liminf inequality, including at infinity. -/
theorem density_liminf_of_charge_liminf {ν : ℝ} (hν : 0 < ν)
    (q : ℝ≥0∞) (Q : ℕ → ℝ≥0∞)
    (h : q ≤ liminf Q atTop) :
    q^2 / ENNReal.ofReal (ν^3) ≤
      liminf (fun j => (Q j)^2 / ENNReal.ofReal (ν^3)) atTop := by
  let W : ℝ≥0∞ → ℝ≥0∞ := fun x => x^2 / ENNReal.ofReal (ν^3)
  have hc : ENNReal.ofReal (ν^3) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos hν 3)).ne'
  have hm : Monotone W := fun x y hxy =>
    ENNReal.div_le_div_right (pow_le_pow_left' hxy 2) _
  have hW : Continuous W :=
    (ENNReal.continuous_div_const _ hc).comp (ENNReal.continuous_pow 2)
  calc
    _ = W q := rfl
    _ ≤ W (liminf Q atTop) := hm h
    _ = _ := hm.map_liminf_of_continuousAt Q hW.continuousAt

section Native
variable {S : Type*} [MeasurableSpace S]

/-- Only convergence of each actual mode is required from the periodic
global weak compactness construction. The action bound itself is not
part of this contract. -/
def PeriodicModeLimit (d : ℕ) (datum : S → Field (periodic d))
    (ν : ℝ) (v : ℕ → S → ℝ → Field (periodic d)) : Prop :=
  ∀ (a : S) (n : ℕ) (φ : ℕ → ℕ), (∀ i, i ≤ φ i) →
    ∃ (ψ : ℕ → ℕ), (∀ i, i ≤ ψ i) ∧
      ∃ p : LHPath (periodic d) ν (datum a),
        ∀ᵐ t ∂volume.restrict (Icc 0 (horizon n)),
          ∀ k : Lattice d, Tendsto
            (fun j => torusFourier d (v (φ (ψ j)) a t) k)
            atTop (𝓝 (torusFourier d (p.1 t) k))

theorem nativeLimit_of_periodic_modes (d m : ℕ)
    (datum : S → Field (periodic d)) (ν : ℝ) (hν : 0 < ν)
    (v : ℕ → S → ℝ → Field (periodic d))
    (lim : PeriodicModeLimit d datum ν v) :
    NativeLimit (periodic d) datum (torusSq d m) ν v := by
  intro a n φ hφ
  obtain ⟨ψ,hψ,p,hp⟩ := lim a n φ hφ
  refine ⟨ψ,hψ,p,?_⟩
  filter_upwards [hp] with t ht
  exact density_liminf_of_charge_liminf hν _ _
    (torusSq_liminf_of_modes d m (fun j => v (φ (ψ j)) a t) (p.1 t) ht)

/-- Whole-space version with the stronger a.e. spectral convergence
input made explicit. Local physical convergence alone is insufficient
to invoke this theorem without an additional argument. -/
def EuclideanFourierLimit (d : ℕ) (datum : S → Field (euclidean d))
    (ν : ℝ) (v : ℕ → S → ℝ → Field (euclidean d)) : Prop :=
  ∀ (a : S) (n : ℕ) (φ : ℕ → ℕ), (∀ i, i ≤ φ i) →
    ∃ (ψ : ℕ → ℕ), (∀ i, i ≤ ψ i) ∧
      ∃ p : LHPath (euclidean d) ν (datum a),
        ∀ᵐ t ∂volume.restrict (Icc 0 (horizon n)),
          ∀ᵐ ξ : Vec d ∂volume, Tendsto
            (fun j => wholeFourier d (v (φ (ψ j)) a t) ξ)
            atTop (𝓝 (wholeFourier d (p.1 t) ξ))

theorem nativeLimit_of_euclidean_fourier (d m : ℕ)
    (datum : S → Field (euclidean d)) (ν : ℝ) (hν : 0 < ν)
    (v : ℕ → S → ℝ → Field (euclidean d))
    (lim : EuclideanFourierLimit d datum ν v) :
    NativeLimit (euclidean d) datum (wholeSq d m) ν v := by
  intro a n φ hφ
  obtain ⟨ψ,hψ,p,hp⟩ := lim a n φ hφ
  refine ⟨ψ,hψ,p,?_⟩
  filter_upwards [hp] with t ht
  exact density_liminf_of_charge_liminf hν _ _
    (wholeSq_liminf_of_fourier_ae d m (fun j => v (φ (ψ j)) a t) (p.1 t) ht)

end Native

#check @torusSq_liminf_of_modes
#check @wholeSq_liminf_of_fourier_ae
#check @nativeLimit_of_periodic_modes
#check @nativeLimit_of_euclidean_fourier

end
end AttackOnStokes.Bridges.O6SpectralLimit
