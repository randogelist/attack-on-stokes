import Spine.Bridges.O3TimeFiniteRank
import Spine.Bridges.O3EuclideanCurlCore
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# O3.4: finite-rank physical compact spacetime tests

Finite linear combinations of genuine compact solenoidal spatial
fields, with smooth compact time coefficients, are admissible
physical momentum tests. A single time bump can be chosen identically
one on a neighborhood of a positive window. Both derivative jets
then coincide with the uncut finite-rank curve on that window.

This is the physical realization of the temporal approximation
step, without a new spatial density or reference regularity premise.

Uncompiled candidate.
-/
namespace AttackOnStokes.Bridges.O3FiniteRankTests

open MeasureTheory Set Filter Function Metric
open scoped ENNReal ContDiff Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath
open O3WindowWorkConvergence

noncomputable section
set_option autoImplicit false

variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega]
    [TopologicalSpace Omega] [T2Space Omega] (M : Space d Omega)

private theorem separable_compact (eta : ℝ → ℝ) (z : Omega → Vec d)
    (heta : HasCompactSupport eta) (hz : HasCompactSupport z) :
    HasCompactSupport (Function.uncurry (fun t x => eta t • z x)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport eta) from heta).prod
      (show IsCompact (tsupport z) from hz))
  intro p hp
  constructor
  · by_contra hn
    exact hp (by simp [Function.uncurry,image_eq_zero_of_notMem_tsupport hn])
  · by_contra hn
    exact hp (by simp [Function.uncurry,image_eq_zero_of_notMem_tsupport hn])

theorem separated_test (eta : ℝ → ℝ) (z : Omega → Vec d)
    (heta : ContDiff ℝ ∞ eta) (hc : HasCompactSupport eta)
    (hz : test M z) (div : ∀ x,∑ i : Fin d,dx M z i x i=0) :
    weakTest M (fun t x => eta t • z x) := by
  refine ⟨separable_compact eta z hc hz.1,?_,?_⟩
  · intro x
    exact (heta.comp contDiff_fst).smul ((hz.2 x).comp contDiff_snd)
  · intro t x
    have H (i : Fin d) : dx M (fun y => eta t • z y) i x=eta t • dx M z i x := by
      unfold dx
      exact deriv_fun_const_smul_field _ _
    simp only [H,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum,div x,mul_zero]

section Finite
variable {J : Type*} [Fintype J]

def finiteField (eta : J → ℝ → ℝ) (z : J → Omega → Vec d) :
    Velocity (d:=d) (Ω:=Omega) := fun t x => ∑ j,eta j t • z j x

theorem finite_timeJet (eta : J → ℝ → ℝ) (z : J → Omega → Vec d)
    (heta : ∀ j,ContDiff ℝ ∞ (eta j)) (t : ℝ) (x : Omega) :
    timeJet (finiteField eta z) t x = ∑ j,deriv (eta j) t • z j x := by
  unfold timeJet finiteField
  exact (HasDerivAt.fun_sum fun j _ =>
    ((heta j).differentiable (by simp) t).hasDerivAt.smul_const (z j x)).deriv

theorem finite_spaceJet (eta : J → ℝ → ℝ) (z : J → Omega → Vec d)
    (hz : ∀ j,test M (z j)) (t : ℝ) (i : Fin d) (x : Omega) :
    spaceJet M (finiteField eta z) t i x = ∑ j,eta j t • dx M (z j) i x := by
  unfold spaceJet finiteField dx
  have H (j : J) : DifferentiableAt ℝ (fun r : ℝ =>
      z j (M.translate x (r • EuclideanSpace.single i 1))) 0 :=
    (((hz j).2 x).comp (contDiff_id.smul contDiff_const)).differentiable
      (by simp) _
  exact (HasDerivAt.fun_sum fun j _ => (H j).hasDerivAt.const_smul (eta j t)).deriv

/-- All the sums are finite. The sum of spatial divergences is exactly
zero, not merely small in a weak topology. -/
theorem finite_test (eta : J → ℝ → ℝ) (z : J → Omega → Vec d)
    (heta : ∀ j,ContDiff ℝ ∞ (eta j))
    (compact : ∀ j,HasCompactSupport (eta j))
    (hz : ∀ j,test M (z j))
    (sol : ∀ j x,∑ i : Fin d,dx M (z j) i x i=0) :
    weakTest M (finiteField eta z) := by
  classical
  have each (j : J) := separated_test M (eta j) (z j) (heta j)
    (compact j) (hz j) (sol j)
  refine ⟨?_,?_,?_⟩
  · have H (A : Finset J) :
        HasCompactSupport (fun p : ℝ × Omega => ∑ j∈A,eta j p.1 • z j p.2) := by
      induction A using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
      | insert j A hj ih =>
        simp only [Finset.sum_insert hj]
        exact ((each j).1).add ih
    exact H Finset.univ
  · intro x
    exact ContDiff.sum (fun j _ => (each j).2.1 x)
  · intro t x
    change (∑ i : Fin d,spaceJet M (finiteField eta z) t i x i)=0
    simp_rw [finite_spaceJet M eta z hz,WithLp.ofLp_sum,Finset.sum_apply,
      PiLp.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,sol,mul_zero,Finset.sum_const_zero]

/-- A common smooth time cutoff leaves both physical jets unchanged
on the entire closed positive window. -/
theorem compact_window (eta : J → ℝ → ℝ) (z : J → Omega → Vec d)
    (heta : ∀ j,ContDiff ℝ ∞ (eta j)) (hz : ∀ j,test M (z j))
    (sol : ∀ j x,∑ i : Fin d,dx M (z j) i x i=0)
    {s T : ℝ} (hs : 0<s) (hT : s≤T) :
    ∃ phi : Velocity (d:=d) (Ω:=Omega), weakTest M phi ∧
      ∀ t∈Icc s T,
        phi t=finiteField eta z t ∧
        timeJet phi t=timeJet (finiteField eta z) t ∧
        ∀ i,spaceJet M phi t i=spaceJet M (finiteField eta z) t i := by
  let c : ℝ := (s+T)/2
  let chi : ContDiffBump c :=
    ⟨(T-s)/2+s/8,(T-s)/2+s/4,by linarith,by linarith⟩
  let a (j : J) (t : ℝ) := chi t*eta j t
  let phi := finiteField a z
  have ha (j : J) : ContDiff ℝ ∞ (a j) := chi.contDiff.mul (heta j)
  have hc (j : J) : HasCompactSupport (a j) := by
    change HasCompactSupport (fun t => chi t*eta j t)
    apply HasCompactSupport.of_support_subset_isCompact chi.hasCompactSupport
    intro t ht
    by_contra hn
    exact ht (by simp [image_eq_zero_of_notMem_tsupport hn])
  refine ⟨phi,finite_test M a z ha hc hz sol,?_⟩
  intro t ht
  have one : (fun r : ℝ => chi r)=ᶠ[𝓝 t] 1 := by
    apply chi.eventuallyEq_one_of_mem_ball
    rw [mem_ball,Real.dist_eq,abs_lt]
    dsimp [chi,c]
    constructor <;> linarith [ht.1,ht.2]
  have equal : phi t=finiteField eta z t := by
    funext x
    simp only [phi,finiteField,a,one.eq_of_nhds,one_mul]
  refine ⟨equal,?_,?_⟩
  · funext x
    unfold timeJet
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [one] with r hr
    simp [phi,finiteField,a,hr]
  · intro i
    unfold spaceJet
    rw [equal]

end Finite

#check @finite_timeJet
#check @finite_spaceJet
#check @compact_window
end
end AttackOnStokes.Bridges.O3FiniteRankTests
