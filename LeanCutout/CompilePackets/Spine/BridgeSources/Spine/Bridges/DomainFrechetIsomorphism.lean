import Spine.Bridges.D2_TORUS
import ModifiedNSE.Euclidean
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Positivity

/-! Conditional cross-domain Fréchet representation of the exact native
smooth solenoidal data spaces, in each finite dimension d >= 2.

The torus carries uniform jet topology. The whole-space side is the
kernel of divergence in the real vector-valued Schwartz space, NOT the
intersection of unweighted spatial Sobolev spaces. The common space is
the real rapid sequence space with every polynomial weighted l1 norm.

Only the two identifications with this common sequence space are assumed.
The periodic Fourier identification is the existing native equivalence.
No PDE conjugacy, Lie isomorphism, or global regularity claim is made. -/

namespace AttackOnStokes.Bridges.DomainFrechetIsomorphism

open Filter MeasureTheory FourierTransform
open scoped ENNReal BigOperators Topology SchwartzMap

noncomputable section

/-- Fixed concrete model of the real rapidly decreasing sequence space. -/
def rapidWeight (m n : ℕ) : ℝ := (1 + (n : ℝ)) ^ m

private theorem rapidWeight_nonneg (m n : ℕ) : 0 ≤ rapidWeight m n := by
  unfold rapidWeight
  positivity

def RapidCondition (b : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Summable (fun n => rapidWeight m n * ‖b n‖)

def rapidSpace : Submodule ℝ (ℕ → ℝ) where
  carrier := {b | RapidCondition b}
  zero_mem' := by simp [RapidCondition]
  add_mem' := by
    intro a b ha hb
    change RapidCondition a at ha
    change RapidCondition b at hb
    change RapidCondition (a + b)
    intro m
    apply Summable.of_nonneg_of_le
      (fun n => mul_nonneg (rapidWeight_nonneg _ _) (norm_nonneg _)) _
      ((ha m).add (hb m))
    intro n
    simp only [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (rapidWeight_nonneg _ _)
  smul_mem' := by
    intro c b hb
    change RapidCondition b at hb
    change RapidCondition (c • b)
    intro m
    simpa only [Pi.smul_apply, norm_smul, mul_left_comm] using (hb m).mul_left ‖c‖

def rapidLevel (b : rapidSpace) (m : ℕ) : lp (fun _ : ℕ => ℝ) 1 :=
  ⟨fun n => rapidWeight m n • b.val n, memℓp_gen (by
    simp only [ENNReal.toReal_one, Real.rpow_one, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (rapidWeight_nonneg _ _)]
    exact b.property m)⟩

@[instance_reducible] def rapidTopology : TopologicalSpace rapidSpace :=
  TopologicalSpace.induced rapidLevel inferInstance

/-- Real Euclidean Schwartz fields with the exact native divergence.
The kernel construction follows the existing Measureman Schwartz datum
construction, using the native Euclidean coordinate basis directly. -/
abbrev V (d : ℕ) := ModifiedNSE.Euclidean.Space d

def schwartzDivergence (d : ℕ) :
    𝓢(V d, V d) →L[ℝ] 𝓢(V d, ℝ) :=
  ∑ i : Fin d, (SchwartzMap.postcompCLM
      (PiLp.proj 2 (fun _ : Fin d => ℝ) i : V d →L[ℝ] ℝ)).comp
    ((SchwartzMap.evalCLM ℝ (V d) (V d)
      (ModifiedNSE.Euclidean.basis i)).comp
      (SchwartzMap.fderivCLM ℝ (V d) (V d)))

theorem schwartzDivergence_apply {d : ℕ} (g : 𝓢(V d, V d)) (x : V d) :
    schwartzDivergence d g x =
      ModifiedNSE.Euclidean.divergence (fun y => g y) x := by
  simp only [schwartzDivergence, sum_apply, ContinuousLinearMap.comp_apply,
    ModifiedNSE.Euclidean.divergence, ModifiedNSE.Euclidean.spatialDerivative] <;> rfl

abbrev solenoidalSchwartz (d : ℕ) := (schwartzDivergence d).ker

theorem mem_solenoidalSchwartz {d : ℕ} (g : 𝓢(V d, V d)) :
    g ∈ solenoidalSchwartz d ↔
      ∀ x : V d, ModifiedNSE.Euclidean.divergence (fun y => g y) x = 0 := by
  change schwartzDivergence d g = 0 ↔ _
  constructor
  · intro h x
    rw [← schwartzDivergence_apply, h]
    rfl
  · intro h
    apply DFunLike.ext
    intro x
    change schwartzDivergence d g x = 0
    rw [schwartzDivergence_apply]
    exact h x

theorem isClosed_solenoidalSchwartz (d : ℕ) :
    IsClosed ((solenoidalSchwartz d).carrier) :=
  (schwartzDivergence d).isClosed_ker

/-- Canonical prime coordinates, identical to the existing dimensional
PriorityBase construction; there is no arbitrary choice of topology. -/
def coordinatePrimes (d : ℕ) : D2_TORUS.Primes d where
  p i := Nat.nth Nat.Prime i.val
  prime i := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val
  distinct := (Nat.nth_injective Nat.infinite_setOfPred_prime).comp Fin.val_injective

/-- I01: compress the Hermitian, zero-mode-free, transverse periodic
coefficients onto the fixed real rapid sequence space, in its actual
weighted-l1 topology. This is a genuine remaining hypothesis. -/
def PeriodicSequenceBridge (d : ℕ) : Prop :=
  letI : TopologicalSpace (D2_TORUS.constrainedSpace (coordinatePrimes d)) :=
    D2_TORUS.primeTopology (coordinatePrimes d)
  letI : TopologicalSpace rapidSpace := rapidTopology
  Nonempty (D2_TORUS.constrainedSpace (coordinatePrimes d) ≃L[ℝ] rapidSpace)

/-- I02: a common rapid-sequence parametrization of the entire real
solenoidal Schwartz kernel, with the inherited Schwartz topology.
It is not the Sobolev H-infinity equivalence. -/
def EuclideanSequenceBridge (d : ℕ) : Prop :=
  letI : TopologicalSpace rapidSpace := rapidTopology
  Nonempty (solenoidalSchwartz d ≃L[ℝ] rapidSpace)

/-- The desired cross-domain statement on actual physical data spaces. -/
def DomainFrechetIso (d : ℕ) : Prop :=
  letI : TopologicalSpace (D2_TORUS.physicalSpace d) :=
    D2_TORUS.physicalTopology d
  Nonempty (D2_TORUS.physicalSpace d ≃L[ℝ] solenoidalSchwartz d)

/-- Explicit composition of the native Fourier equivalence and the two
sequence identifications. ContinuousLinearEquiv supplies both exact
inverse identities, real linearity and continuity in both directions. -/
def composeDomainIso (d : ℕ) :
    letI : TopologicalSpace (D2_TORUS.physicalSpace d) :=
      D2_TORUS.physicalTopology d
    letI : TopologicalSpace (D2_TORUS.constrainedSpace (coordinatePrimes d)) :=
      D2_TORUS.primeTopology (coordinatePrimes d)
    letI : TopologicalSpace rapidSpace := rapidTopology
    (D2_TORUS.constrainedSpace (coordinatePrimes d) ≃L[ℝ] rapidSpace) →
    (solenoidalSchwartz d ≃L[ℝ] rapidSpace) →
    (D2_TORUS.physicalSpace d ≃L[ℝ] solenoidalSchwartz d) := by
  letI : TopologicalSpace (D2_TORUS.physicalSpace d) :=
    D2_TORUS.physicalTopology d
  letI : TopologicalSpace (D2_TORUS.constrainedSpace (coordinatePrimes d)) :=
    D2_TORUS.primeTopology (coordinatePrimes d)
  letI : TopologicalSpace rapidSpace := rapidTopology
  intro t r
  exact ((D2_TORUS.fourierFrechetEquiv (coordinatePrimes d)).trans t).trans r.symm

theorem domainIso_of_sequence_bridges (d : ℕ)
    (hT : PeriodicSequenceBridge d) (hR : EuclideanSequenceBridge d) :
    DomainFrechetIso d := by
  letI : TopologicalSpace (D2_TORUS.physicalSpace d) :=
    D2_TORUS.physicalTopology d
  letI : TopologicalSpace (D2_TORUS.constrainedSpace (coordinatePrimes d)) :=
    D2_TORUS.primeTopology (coordinatePrimes d)
  letI : TopologicalSpace rapidSpace := rapidTopology
  obtain ⟨t⟩ := hT
  obtain ⟨r⟩ := hR
  exact ⟨composeDomainIso d t r⟩

/-- Conditional all-dimensional cross-domain isomorphism. The two
analytic sequence-space bridges are explicit theorem premises. -/
theorem C_INF_SIGMA_0_DOMAIN_FRECHET_ISOMORPHISM
    (hT : ∀ d : ℕ, 2 ≤ d → PeriodicSequenceBridge d)
    (hR : ∀ d : ℕ, 2 ≤ d → EuclideanSequenceBridge d) :
    ∀ d : ℕ, 2 ≤ d → DomainFrechetIso d :=
  fun d hd => domainIso_of_sequence_bridges d (hT d hd) (hR d hd)

#check @C_INF_SIGMA_0_DOMAIN_FRECHET_ISOMORPHISM
#print axioms C_INF_SIGMA_0_DOMAIN_FRECHET_ISOMORPHISM
#print axioms mem_solenoidalSchwartz

end

end AttackOnStokes.Bridges.DomainFrechetIsomorphism
