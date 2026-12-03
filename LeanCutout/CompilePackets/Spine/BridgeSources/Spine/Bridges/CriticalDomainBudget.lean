import Spine.Bridges.CriticalPeriodic
import Spine.Bridges.CriticalGraphAction
namespace AttackOnStokes.Bridges.CriticalDomainBudget
open MeasureTheory Set FourierTrace StokesSpectrum SpectralInterpolation CriticalMetric CriticalGraphBudget
open scoped ENNReal InnerProductSpace Interval
noncomputable section

def euclideanD : ℕ → ℝ
  | 0 => 0
  | d+1 => Real.sqrt (CriticalKernel.constantSq d)

def periodicD : ℕ → ℝ
  | 0 => 0
  | d+1 => Real.sqrt (LatticeCriticalKernel.constantSq d)

private theorem zero_order {d : ℕ} {α : Type*} [MeasurableSpace α] {M : Model d α}
    (W V : Radius M) (u : H M) : Q W 0 u = Q V 0 u := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M (symbol W 0) u,multiplier_ae M (symbol V 0) u] with ξ h1 h2
  rw [h1,h2]; simp [symbol]

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α) (q : ℕ) (b : Bool)

/-- On each closed existence interval the very same physical graph trajectory
has kinetic conservation with viscosity, strict critical dissipation and the
registered homogeneous quartic bound. -/
def Estimates {ν T : ℝ} (C : ℝ) (hT : 0 < T) (x : slab M T) : Prop :=
  let W := physical M b
  let K := CriticalMetric.kinetic M
  let m := μ M W q x
  ∀ t ∈ Icc 0 T,
    (size M K q hT x t)^2 + 2*ν*(∫ r in Icc 0 t, magnitude M K q b (x.1.2.1 r)) = (μ M K q x)^2 ∧
    (size M W q hT x t)^2 + 2*(ν-C*m)*(∫ r in Icc 0 t, magnitude M W q b (x.1.2.1 r)) ≤ m^2 ∧
    IntegrableOn (fun r => ‖CriticalGraphAction.Z M b q (x.1.2.1 r)‖^4) (Icc 0 t) ∧
    (∫ r in Icc 0 t, ‖CriticalGraphAction.Z M b q (x.1.2.1 r)‖^4) ≤ m^4/(2*(ν-C*m))

private theorem calibrate {T ν C : ℝ} (hT : 0<T) (x : slab M T) (B : Bilinear M) (sol : localEquation M b x B (ν:=ν))
    (small : C*(μ M (physical M b) q x)<ν) (hc : 0≤C)
    (ez : ∀ u : H M, ⟪Q (CriticalMetric.kinetic M) q (B (middle M u) (middle M u)),Q (CriticalMetric.kinetic M) q u⟫_ℝ=0)
    (high : ∀ u : H M, -⟪Q (physical M b) q (B (middle M u) (middle M u)),Q (physical M b) q u⟫_ℝ ≤
        C*‖Q (physical M b) q (J M u)‖*magnitude M (physical M b) q b u) : Estimates M q b C hT x (ν:=ν) := by
  let W := physical M b
  have E := CriticalGraphBudget.budget M W q b hT x B C hc sol small high
  intro t ht
  exact ⟨CriticalGraphBudget.kinetic M (CriticalMetric.kinetic M) q b hT x B sol ez t ht,E t ht,
    CriticalGraphAction.action M b q hT (sub_pos.mpr small) x E t ht⟩

/-- Unconditional spatial calibration on ℝⁿ for every n≥2. The only analytic
hypotheses are the actual graph equation and the strict initial margin. -/
theorem euclidean (q : ℕ) {T ν : ℝ} (hT : 0<T) (x : slab (CriticalEuclidean.M q) T)
    (sol : localEquation (CriticalEuclidean.M q) true x (SpatialFlux.Euclidean.B q) (ν:=ν))
    (small : euclideanD q*(μ (CriticalEuclidean.M q) (physical (CriticalEuclidean.M q) true) q x)<ν) :
    Estimates (CriticalEuclidean.M q) q true (euclideanD q) hT x (ν:=ν) := by
  apply calibrate _ _ _ hT x _ sol small _ (CriticalEuclidean.cancellation q)
  · intro u; cases q with
    | zero =>
      rw [zero_order (physical _ true) (CriticalMetric.kinetic _) _,zero_order (physical _ true) (CriticalMetric.kinetic _) u,
        CriticalEuclidean.cancellation]
      simp [euclideanD]
    | succ d => exact CriticalEuclidean.critical d u
  · cases q <;> first | exact le_rfl | exact Real.sqrt_nonneg _

/-- Unconditional spatial calibration on the unit torus in either input
metric. Its native Fourier space includes exactly the nonzero lattice modes. -/
theorem periodic (q : ℕ) (hom : Bool) {T ν : ℝ} (hT : 0<T) (x : slab (CriticalPeriodic.M q hom) T)
    (sol : localEquation (CriticalPeriodic.M q hom) (!hom) x (SpatialFlux.Periodic.B q hom) (ν:=ν))
    (small : periodicD q*(μ (CriticalPeriodic.M q hom) (physical (CriticalPeriodic.M q hom) (!hom)) q x)<ν) :
    Estimates (CriticalPeriodic.M q hom) q (!hom) (periodicD q) hT x (ν:=ν) := by
  apply calibrate _ _ _ hT x _ sol small _ (CriticalPeriodic.cancellation q hom)
  · intro u; cases q with
    | zero =>
      rw [zero_order (physical _ (!hom)) (CriticalMetric.kinetic _) _,zero_order (physical _ (!hom)) (CriticalMetric.kinetic _) u,
        CriticalPeriodic.cancellation]
      simp [periodicD]
    | succ d => exact CriticalPeriodic.critical hom d u
  · cases q <;> first | exact le_rfl | exact Real.sqrt_nonneg _

/-- The diagonal of the bilinear convection map is even, while its pairing
with the field is odd. The one-sided absorption estimate therefore bounds
the absolute value with exactly the same domain constant. -/
private theorem two_sided (W : Radius M) (B : Bilinear M) (D : ℝ)
    (bound : ∀ u : H M, -⟪Q W q (B (middle M u) (middle M u)), Q W q u⟫_ℝ ≤
      D * ‖Q W q (J M u)‖ * ‖G M b (Q W q u)‖^2) (u : H M) :
    |⟪Q W q (B (middle M u) (middle M u)), Q W q u⟫_ℝ| ≤
      D * ‖Q W q (J M u)‖ * ‖G M b (Q W q u)‖^2 := by
  apply abs_le.mpr
  constructor
  · linarith only [bound u]
  · simpa only [map_neg, neg_apply, neg_neg, inner_neg_right, norm_neg] using bound (-u)

/-- Absolute homogeneous convection bound for all d≥2 on Euclidean space.
In two dimensions the calibrated constant vanishes by kinetic cancellation. -/
theorem euclidean_diagonal (n : ℕ) (u : H (CriticalEuclidean.M n)) :
    let M := CriticalEuclidean.M n
    let W := physical M true
    |⟪Q W n (CriticalEuclidean.adv n u), Q W n u⟫_ℝ| ≤
      euclideanD n * ‖Q W n (J M u)‖ * ‖G M true (Q W n u)‖^2 := by
  apply two_sided _ n true _ (SpatialFlux.Euclidean.B n)
  intro v
  cases n with
  | zero =>
    rw [zero_order (physical _ true) (CriticalMetric.kinetic _) _, zero_order (physical _ true) (CriticalMetric.kinetic _) v,
      CriticalEuclidean.cancellation]
    simp [euclideanD]
  | succ d => exact CriticalEuclidean.critical d v

/-- Absolute homogeneous convection bound on the mean-zero unit lattice,
retaining its calibrated periodic constant and physical Fourier normalization. -/
theorem periodic_diagonal (n : ℕ) (hom : Bool) (u : H (CriticalPeriodic.M n hom)) :
    let M := CriticalPeriodic.M n hom
    let W := physical M (!hom)
    |⟪Q W n (CriticalPeriodic.adv n hom u), Q W n u⟫_ℝ| ≤
      periodicD n * ‖Q W n (J M u)‖ * ‖G M (!hom) (Q W n u)‖^2 := by
  apply two_sided _ n (!hom) _ (SpatialFlux.Periodic.B n hom)
  intro v
  cases n with
  | zero =>
    rw [zero_order (physical _ (!hom)) (CriticalMetric.kinetic _) _, zero_order (physical _ (!hom)) (CriticalMetric.kinetic _) v,
      CriticalPeriodic.cancellation]
    simp [periodicD]
  | succ d => exact CriticalPeriodic.critical hom d v

#print axioms euclidean_diagonal
#print axioms periodic_diagonal

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalDomainBudget