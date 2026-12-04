import Spine.Bridges.O2PeriodicModalIntegrability
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# O2: native scalar modal momentum identity

One Boolean parameter selects the real or imaginary part of the negative
Fourier character. Its quadrature is respectively Im chi or -Re chi.
The same native weak-gradient test removes the viscous spatial term
in both cases. The native weak momentum equation is tested with a smooth
compact time multiplier and a transverse real amplitude.

The scalar weak derivative below is a source candidate with no supplied
modal momentum hypothesis. Vector separation in the transverse subspace
and the finite-window weighted balance are subsequent formalization
steps. Nothing here proves high-dimensional nonlinear depletion.
No native compiler or certification receipt is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O2PeriodicScalarMomentum

open MeasureTheory Set Filter Function
open scoped ENNReal Interval BigOperators InnerProductSpace ContDiff Topology
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicGradientReadout
open O2PeriodicModalTests O2PeriodicModalIntegrability

noncomputable section

def part (real : Bool) (z : ℂ) : ℝ := if real then z.re else z.im

def phase (d : ℕ) (k : Lattice d) (real : Bool) (x : Torus d) : ℝ :=
  part real (character d k x)

def quad (d : ℕ) (k : Lattice d) (real : Bool) (x : Torus d) : ℝ :=
  if real then imagChar d k x else -realChar d k x

def read (d : ℕ) (b : Vec d) (real : Bool) : CVec d →L[ℝ] ℝ :=
  (if real then Complex.reCLM else Complex.imCLM).comp
    ((innerSL ℂ (complexify d b)).restrictScalars ℝ)

theorem read_apply (d : ℕ) (b : Vec d) (real : Bool) (z : CVec d) :
    read d b real z = part real ⟪complexify d b,z⟫_ℂ := by
  cases real <;> rfl

theorem complexify_inner (d : ℕ) (b v : Vec d) :
    ⟪complexify d b,complexify d v⟫_ℂ = (⟪b,v⟫_ℝ : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, complexify_coordinate,
    Complex.conj_ofReal, RCLike.conj_to_real, Complex.ofReal_sum, Complex.ofReal_mul]

theorem read_character (d : ℕ) (b v : Vec d) (real : Bool) (c : ℂ) :
    read d b real (c • complexify d v) = part real c * ⟪v,b⟫_ℝ := by
  rw [read_apply,inner_smul_right,complexify_inner,real_inner_comm b v]
  cases real <;> simp [part,Complex.mul_re,Complex.mul_im]

theorem phase_valid (d : ℕ) (k : Lattice d) (real : Bool) :
    test (periodic d) (phase d k real) := by
  cases real
  · exact imagChar_valid d k
  · exact realChar_valid d k

theorem quad_valid (d : ℕ) (k : Lattice d) (real : Bool) :
    test (periodic d) (quad d k real) := by
  cases real
  · refine ⟨HasCompactSupport.of_compactSpace _,?_⟩
    intro x
    exact ((realChar_valid d k).2 x).neg
  · exact imagChar_valid d k

theorem phase_derivative (d : ℕ) (k : Lattice d) (real : Bool)
    (i : Fin d) (x : Torus d) :
    HasDerivAt (fun r : ℝ => phase d k real ((periodic d).translate x
      (r • EuclideanSpace.single i 1))) (angular d k i * quad d k real x) 0 := by
  cases real
  · exact imagChar_derivative d k i x
  · exact realChar_derivative d k i x

theorem quad_derivative (d : ℕ) (k : Lattice d) (real : Bool)
    (i : Fin d) (x : Torus d) :
    HasDerivAt (fun r : ℝ => quad d k real ((periodic d).translate x
      (r • EuclideanSpace.single i 1))) ((-angular d k i) * phase d k real x) 0 := by
  cases real
  · simpa [quad,phase,part,imagChar,neg_mul] using
      (realChar_derivative d k i x).neg
  · simpa [quad,phase,part,realChar,mul_neg,neg_mul] using
      imagChar_derivative d k i x

/-- Scalar physical Fourier readout density. -/
def pairDensity (d : ℕ) (k : Lattice d) (b : Vec d) (real : Bool)
    (x : Torus d) (v : Vec d) : ℝ :=
  phase d k real x * ⟪v,b⟫_ℝ

def convDensity (d : ℕ) (k : Lattice d) (b : Vec d) (real : Bool)
    (x : Torus d) (v : Vec d) : ℝ :=
  quad d k real x * (⟪(2 * Real.pi : ℝ) • latticeVector d k,v⟫_ℝ * ⟪v,b⟫_ℝ)

theorem pairDensity_read (d : ℕ) (k : Lattice d) (b : Vec d) (real : Bool)
    (x : Torus d) (v : Vec d) :
    read d b real (UnitAddTorus.mFourier (-k) x • complexify d v) =
      pairDensity d k b real x v :=
  read_character d b v real (character d k x)

theorem pairDensity_integrable (d : ℕ) (a : Field (periodic d))
    (k : Lattice d) (b : Vec d) (real : Bool) :
    Integrable (fun x => pairDensity d k b real x (a x)) (periodic d).μ := by
  have h := (read d b real).integrable_comp (fourier_integrable d a k)
  exact h.congr (.of_forall fun x => pairDensity_read d k b real x (a x))

theorem pair_integral (d : ℕ) (a : Field (periodic d))
    (k : Lattice d) (b : Vec d) (real : Bool) :
    (∫ x, pairDensity d k b real x (a x) ∂(periodic d).μ) =
      read d b real (torusFourier d a k) := by
  unfold torusFourier
  rw [← (read d b real).integral_comp_comm (fourier_integrable d a k)]
  apply integral_congr
  intro x
  exact (pairDensity_read d k b real x (a x)).symm

theorem quad_integrable (d : ℕ) (a : Field (periodic d))
    (k : Lattice d) (b : Vec d) (real : Bool) :
    Integrable (fun x => quad d k real x * ⟪a x,b⟫_ℝ) (periodic d).μ := by
  cases real
  · simpa [quad, pairDensity,phase,part,realChar,neg_mul] using
      (pairDensity_integrable d a k b true).neg
  · exact pairDensity_integrable d a k b false

theorem convDensity_read (d : ℕ) (k : Lattice d) (b : Vec d) (real : Bool)
    (x : Torus d) (v : Vec d) :
    read d b real ((-Complex.I) • forceDensity d k x v) =
      convDensity d k b real x v := by
  unfold forceDensity convDensity
  rw [smul_smul,read_character,real_inner_smul_left]
  cases real <;> simp [part,quad,realChar,imagChar,Complex.mul_re,Complex.mul_im]

theorem convDensity_integrable (d : ℕ) (a : Field (periodic d))
    (k : Lattice d) (b : Vec d) (real : Bool) :
    Integrable (fun x => convDensity d k b real x (a x)) (periodic d).μ := by
  have h := (read d b real).integrable_comp
    ((forceDensity_integrable d a k).const_smul (-Complex.I))
  exact h.congr (.of_forall fun x => convDensity_read d k b real x (a x))

theorem conv_integral (d : ℕ) (a : Field (periodic d))
    (k : Lattice d) (b : Vec d) (real : Bool) :
    (∫ x, convDensity d k b real x (a x) ∂(periodic d).μ) =
      read d b real (convForce d a k) := by
  change _ = read d b real ((-Complex.I) •
    (∫ x, forceDensity d k x (a x) ∂(periodic d).μ))
  rw [← integral_smul, ← (read d b real).integral_comp_comm
    ((forceDensity_integrable d a k).const_smul (-Complex.I))]
  apply integral_congr
  intro x
  exact (convDensity_read d k b real x (a x)).symm

theorem angular_inner (d : ℕ) (k : Lattice d) (v : Vec d) :
    ⟪(2 * Real.pi : ℝ) • latticeVector d k,v⟫_ℝ =
      ∑ i : Fin d, angular d k i * v i := by
  simp [PiLp.inner_apply,RCLike.inner_apply,PiLp.smul_apply,latticeVector,
    angular,smul_eq_mul,mul_comm]

def separatedTest (d : ℕ) (k : Lattice d) (b : Vec d) (real : Bool)
    (η : ℝ → ℝ) (t : ℝ) (x : Torus d) : Vec d :=
  η t • (phase d k real x • b)

theorem separatedTest_valid (d : ℕ) (k : Lattice d) (b : Vec d)
    (hb : (∑ i : Fin d, angular d k i * b i)=0) (real : Bool)
    (η : ℝ → ℝ) (hs : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    weakTest (periodic d) (separatedTest d k b real η) :=
  separated_momentum_test d k b hb (phase d k real) (quad d k real)
    (phase_valid d k real) (phase_derivative d k real) η hs hc

theorem separatedTest_dt (d : ℕ) (k : Lattice d) (b : Vec d) (real : Bool)
    (η : ℝ → ℝ) (hs : ContDiff ℝ ∞ η) (t : ℝ) (x : Torus d) :
    deriv (fun s => separatedTest d k b real η s x) t =
      (deriv η t * phase d k real x) • b := by
  have H := ((hs.differentiable (by simp) t).hasDerivAt.smul_const
    (phase d k real x • b)).deriv
  simpa only [separatedTest,smul_smul] using H

theorem separatedTest_dx (d : ℕ) (k : Lattice d) (b : Vec d) (real : Bool)
    (η : ℝ → ℝ) (t : ℝ) (i : Fin d) (x : Torus d) :
    dx (periodic d) (separatedTest d k b real η t) i x =
      (η t * (angular d k i * quad d k real x)) • b := by
  have H := (((phase_derivative d k real i x).smul_const b).const_smul (η t)).deriv
  simpa only [dx,separatedTest,smul_smul] using H

/-- Use the native weak gradient at the same time and on its original
representatives. The quadrature derivative has the opposite sign. -/
theorem weak_gradient_pair {d : ℕ} (u : Torus d → Vec d)
    (g : Fin d → Torus d → Vec d) (weak : weakGradient (periodic d) u g)
    (k : Lattice d) (b : Vec d) (real : Bool) (i : Fin d) :
    (∫ x, quad d k real x * ⟪g i x,b⟫_ℝ ∂(periodic d).μ) =
      angular d k i * (∫ x, pairDensity d k b real x (u x) ∂(periodic d).μ) := by
  let ψ : Torus d → Vec d := fun x => quad d k real x • b
  have hψ : test (periodic d) ψ := by
    refine ⟨HasCompactSupport.of_compactSpace _,?_⟩
    intro x
    exact ((quad_valid d k real).2 x).smul_const b
  have hd (x : Torus d) :
      dx (periodic d) ψ i x = ((-angular d k i)*phase d k real x) • b :=
    ((quad_derivative d k real i x).smul_const b).deriv
  have H := weak i ψ hψ
  simp_rw [hd] at H
  simp only [ψ,real_inner_smul_right] at H
  calc
    _ = -(∫ x, ((-angular d k i)*phase d k real x)*⟪u x,b⟫_ℝ
      ∂(periodic d).μ) := H
    _ = -(∫ x, (-angular d k i)*pairDensity d k b real x (u x)
      ∂(periodic d).μ) := by
        congr 1
        apply integral_congr
        intro x
        unfold pairDensity
        ring
    _ = _ := by rw [integral_const_mul]; ring

/-- This is exactly the spatial momentum integral appearing in
EnergyPath.weakEquation, not a separately postulated forcing equation. -/
def momentumSlice {d : ℕ} (ν : ℝ) (u : ℝ → Torus d → Vec d)
    (g : ℝ → Fin d → Torus d → Vec d) (φ : ℝ → Torus d → Vec d) (t : ℝ) : ℝ :=
  ∫ x, ⟪u t x,deriv (fun s => φ s x) t⟫_ℝ +
    (∑ i, u t x i * ⟪u t x,dx (periodic d) (φ t) i x⟫_ℝ) -
    ν*(∑ i, ⟪g t i x,dx (periodic d) (φ t) i x⟫_ℝ) ∂(periodic d).μ

/-- Calibrate the native spatial integral to two scalar Fourier
readouts and the exact physical Laplacian multiplier. -/
theorem momentumSlice_read {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (k : Lattice d) (b : Vec d) (real : Bool)
    (η : ℝ → ℝ) (hs : ContDiff ℝ ∞ η) {t : ℝ} (ht : 0 ≤ t)
    (hg : (∀ i, MemLp (p.2.grad t i) 2 (periodic d).μ) ∧
      weakGradient (periodic d) (p.2.raw t) (p.2.grad t)) :
    momentumSlice ν p.2.raw p.2.grad (separatedTest d k b real η) t =
      deriv η t * read d b real (torusFourier d (p.1 t) k) +
      η t * (read d b real (convForce d (p.1 t) k) -
        ν*waveRadius d k^2*read d b real (torusFourier d (p.1 t) k)) := by
  classical
  let P (x : Torus d) := pairDensity d k b real x (p.2.raw t x)
  let C (x : Torus d) := convDensity d k b real x (p.2.raw t x)
  let G (i : Fin d) (x : Torus d) := quad d k real x * ⟪p.2.grad t i x,b⟫_ℝ
  let Z := read d b real (torusFourier d (p.1 t) k)
  let F := read d b real (convForce d (p.1 t) k)
  have hp : Integrable P (periodic d).μ := by
    apply (pairDensity_integrable d (p.1 t) k b real).congr
    filter_upwards [p.2.represents t ht] with x hx
    dsimp [P]
    rw [hx]
  have hc : Integrable C (periodic d).μ := by
    apply (convDensity_integrable d (p.1 t) k b real).congr
    filter_upwards [p.2.represents t ht] with x hx
    dsimp [C]
    rw [hx]
  have hg' (i : Fin d) : Integrable (G i) (periodic d).μ := by
    let g : Field (periodic d) := (hg.1 i).toLp (p.2.grad t i)
    apply (quad_integrable d g k b real).congr
    filter_upwards [(hg.1 i).coeFn_toLp] with x hx
    dsimp [G,g]
    rw [hx]
  have hpRead : (∫ x, P x ∂(periodic d).μ) = Z := calc
    _ = ∫ x, pairDensity d k b real x (p.1 t x) ∂(periodic d).μ := by
      apply integral_congr_ae
      filter_upwards [p.2.represents t ht] with x hx
      dsimp [P]
      rw [hx]
    _ = Z := pair_integral d (p.1 t) k b real
  have hcRead : (∫ x, C x ∂(periodic d).μ) = F := calc
    _ = ∫ x, convDensity d k b real x (p.1 t x) ∂(periodic d).μ := by
      apply integral_congr_ae
      filter_upwards [p.2.represents t ht] with x hx
      dsimp [C]
      rw [hx]
    _ = F := conv_integral d (p.1 t) k b real
  have hgRead (i : Fin d) : (∫ x, G i x ∂(periodic d).μ) = angular d k i*Z := by
    change (∫ x, quad d k real x * ⟪p.2.grad t i x,b⟫_ℝ ∂(periodic d).μ) = _
    rw [weak_gradient_pair (p.2.raw t) (p.2.grad t) hg.2 k b real i,← hpRead]
  have hpoint (x : Torus d) :
      ⟪p.2.raw t x,deriv (fun s => separatedTest d k b real η s x) t⟫_ℝ +
        (∑ i, p.2.raw t x i *
          ⟪p.2.raw t x,dx (periodic d) (separatedTest d k b real η t) i x⟫_ℝ) -
        ν*(∑ i, ⟪p.2.grad t i x,dx (periodic d) (separatedTest d k b real η t) i x⟫_ℝ) =
      deriv η t * P x + η t * C x -
        ν*(∑ i, (η t * angular d k i)*G i x) := by
    rw [separatedTest_dt d k b real η hs]
    simp_rw [separatedTest_dx,real_inner_smul_right]
    have hC :
        (∑ i, p.2.raw t x i *
          ((η t * (angular d k i * quad d k real x))*⟪p.2.raw t x,b⟫_ℝ)) =
          η t*C x := by
      unfold C convDensity
      rw [angular_inner]
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hG :
        (∑ i, (η t * (angular d k i * quad d k real x))*⟪p.2.grad t i x,b⟫_ℝ) =
        ∑ i, (η t * angular d k i)*G i x := by
      apply Finset.sum_congr rfl
      intro i _
      unfold G
      ring
    rw [hC,hG]
    dsimp [P,pairDensity]
    ring
  have hsum : Integrable (fun x => ∑ i, (η t * angular d k i)*G i x) (periodic d).μ :=
    integrable_finsetSum Finset.univ (fun i _ => (hg' i).const_mul _)
  have hV :
      (∑ i, (η t * angular d k i)*(angular d k i*Z)) =
        η t * waveRadius d k^2 * Z := by
    rw [waveRadius_sq]
    simp only [Finset.mul_sum,Finset.sum_mul,angular]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold momentumSlice
  rw [integral_congr hpoint,integral_sub ((hp.const_mul _).add (hc.const_mul _))
      (hsum.const_mul _),integral_add (hp.const_mul _) (hc.const_mul _)]
  rw [integral_const_mul,integral_const_mul,integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => (hg' i).const_mul _)]
  simp_rw [integral_const_mul,hpRead,hcRead,hgRead,hV]
  change _ = deriv η t * Z + η t*(F-ν*waveRadius d k^2*Z)
  ring

/-- The actual native weak equation implies the distributional time
equation in each transverse scalar readout. All spatial and temporal
integrability is obtained from the original native energy path. -/
theorem scalar_modal_weakDerivative {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (k : Lattice d) (b : Vec d) (hb : (∑ i : Fin d, angular d k i * b i)=0)
    (real : Bool) {T : ℝ} (hT : 0 < T) :
    WeakTime.WeakDerivativeOn T
      (fun t => read d b real (torusFourier d (p.1 t) k))
      (fun t => read d b real (convForce d (p.1 t) k) -
        ν*waveRadius d k^2*read d b real (torusFourier d (p.1 t) k)) := by
  intro η he
  let φ := separatedTest d k b real η
  let Z (t : ℝ) := read d b real (torusFourier d (p.1 t) k)
  let F (t : ℝ) := read d b real (convForce d (p.1 t) k) -
    ν*waveRadius d k^2*Z t
  let f (t : ℝ) := deriv η t*Z t + η t*F t
  have hzero : η 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => (he.2.2 hz).1.false)
  have H := p.2.equation φ (separatedTest_valid d k b hb real η he.1 he.2.1)
  change (∫ r in Ici 0, momentumSlice ν p.2.raw p.2.grad φ r) +
    (∫ x, ⟪a x,φ 0 x⟫_ℝ ∂(periodic d).μ) = 0 at H
  have hinit : (∫ x, ⟪a x,φ 0 x⟫_ℝ ∂(periodic d).μ) = 0 := by
    simp [φ,separatedTest,hzero]
  rw [hinit,add_zero] at H
  have heq : momentumSlice ν p.2.raw p.2.grad φ =ᵐ[volume.restrict (Ici (0:ℝ))] f := by
    filter_upwards [p.2.gradient,ae_restrict_mem (μ:=volume) measurableSet_Ici] with r hg hr
    exact momentumSlice_read p k b real η he.1 hr hg
  rw [integral_congr_ae heq] at H
  have hcut : (∫ r in Ici 0, f r) = ∫ r in Icc 0 T, f r := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
      Icc_subset_Ici_self
    intro r hr
    have hn : r ∉ tsupport η := fun hmem => hr.2 (Ioo_subset_Icc_self (he.2.2 hmem))
    have hz : η r = 0 := image_eq_zero_of_notMem_tsupport hn
    have hd : deriv η r = 0 := notMem_support.mp
      (fun hmem => hn (support_deriv_subset hmem))
    simp [f,hz,hd]
  rw [hcut,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT.le] at H
  have hZc : ContinuousOn Z (Icc 0 T) :=
    (read d b real).continuous.comp_continuousOn ((modal_continuous p k).mono Icc_subset_Ici_self)
  have hZi := hZc.intervalIntegrable_of_Icc hT.le
  have hFi : IntervalIntegrable F volume 0 T := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      ((read d b real).integrable_comp
        (convForce_time_integrable p hν k (S:=0) (T:=T) le_rfl))
    exact hi.sub (hZi.const_mul (ν*waveRadius d k^2))
  have h1 := hZi.continuousOn_mul (he.1.continuous_deriv (by simp)).continuousOn
  have h2 := hFi.continuousOn_mul he.1.continuous.continuousOn
  dsimp only [f] at H
  rw [intervalIntegral.integral_add h1 h2] at H
  simpa only [Z,F,smul_eq_mul] using H

#check @weak_gradient_pair
#check @momentumSlice_read
#check @scalar_modal_weakDerivative

end
end AttackOnStokes.Bridges.O2PeriodicScalarMomentum
