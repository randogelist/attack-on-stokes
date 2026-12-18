import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# A9 — Resolvent derivative and trace-class hierarchy

The general algebra-valued resolvent jet is separated from the
normal-discrete-spectrum trace-class specialization. The resolvent
identity is only used on an open subset of the resolvent set.
-/

namespace Secondgen.Foundations.A9

def resolventPower (m : ℕ) : ℕ := m + 1
def resolventFactor (m : ℕ) : ℕ := Nat.factorial m

def IsResolventFamily
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    (U : Set ℂ) (op : A) (R : ℂ → A) : Prop :=
  IsOpen U ∧
  ∀ z ∈ U, R z * (z • (1 : A) - op) = 1 ∧
           (z • (1 : A) - op) * R z = 1

def FirstResolventDerivativeLaw
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    (U : Set ℂ) (R : ℂ → A) : Prop :=
  ∀ z ∈ U, HasDerivAt R (-(R z * R z)) z

def ResolventJetLaw
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (U : Set ℂ) (R : ℂ → A) : Prop :=
  ∀ m z, z ∈ U →
    iteratedDeriv m R z =
      (((-1 : ℂ) ^ m) * (Nat.factorial m : ℂ)) •
        (R z) ^ (m + 1)

structure SpectralPowerSummability (eigenvalue : ℕ → ℂ) (q : ℕ) where
  q_ge_two : 2 ≤ q
  majorant : ∀ K : Set ℂ, IsCompact K →
    (∀ z ∈ K, ∀ n, z ≠ eigenvalue n) →
    ∃ b : ℕ → ℝ,
      Summable b ∧
      ∀ z ∈ K, ∀ n,
        ‖(z - eigenvalue n)⁻¹‖ ^ q ≤ b n

theorem resolvent_difference
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    {U : Set ℂ} {op : A} {R : ℂ → A}
    (h : IsResolventFamily U op R) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    R z - R w = (w - z) • (R z * R w) := by
  calc
    R z - R w =
        R z * ((w • (1 : A) - op) * R w) -
        (R z * (z • (1 : A) - op)) * R w := by
          rw [(h.2 w hw).2, (h.2 z hz).1, mul_one, one_mul]
    _ = R z * ((w • (1 : A) - op) - (z • (1 : A) - op)) * R w := by
          rw [← mul_assoc (R z) (w • (1 : A) - op), ← sub_mul, ← mul_sub]
    _ = _ := by
          rw [sub_sub_sub_cancel_right, ← sub_smul, mul_smul_comm, mul_one, smul_mul_assoc]

open Filter
open scoped Topology

/-- Inside U the difference identity controls the norm of the nearby
inverse. This uses only the inverses already supplied on U. -/
theorem first_resolvent_derivative
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {U : Set ℂ} {op : A} {R : ℂ → A}
    (h : IsResolventFamily U op R) : FirstResolventDerivativeLaw U R := by
  intro z hz
  let d : ℂ → ℝ := fun w => ‖z - w‖ * ‖R z‖
  have hd : Tendsto d (𝓝 z) (𝓝 0) := by
    have hc : Continuous d := (continuous_const.sub continuous_id).norm.mul continuous_const
    simpa [d] using hc.tendsto z
  have hc : Tendsto R (𝓝 z) (𝓝 (R z)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (g := fun w => d w * (2 * ‖R z‖))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [h.1.mem_nhds hz,
        hd.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with w hw hs
      have hb : ‖R w - R z‖ ≤ d w * ‖R w‖ := by
        unfold d
        rw [resolvent_difference h hw hz, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((norm_mul_le (R w) (R z)).trans_eq (mul_comm _ _)) (norm_nonneg _)
      have hn : 0 ≤ d w := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ hn)
      have hs' := mul_le_mul_of_nonneg_right hs.le (norm_nonneg (R w))
      linarith only [norm_sub_norm_le (R w) (R z), hb, hs']
    · simpa only [zero_mul] using hd.mul_const (2 * ‖R z‖)
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun w => -(R w * R z)) (𝓝[≠] z) (𝓝 (-(R z * R z))) :=
    (hc.mul_const (R z)).neg.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.1.mem_nhds hz)]
    with w hw hwU
  have hn : w ≠ z := hw
  change -(R w * R z) = slope R z w
  rw [slope_def_module, resolvent_difference h hwU hz, ← neg_sub w z,
    neg_smul, smul_neg, inv_smul_smul₀ (sub_ne_zero.mpr hn)]

/-- Product rule with the factors kept in their original order. -/
private theorem resolvent_pow_deriv
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {R : ℂ → A} {z : ℂ} (h : HasDerivAt R (-(R z * R z)) z) (n : ℕ) :
    HasDerivAt (fun w => R w ^ n) ((n : ℂ) • (-(R z ^ (n + 1)))) z := by
  induction n with
  | zero =>
    simpa only [pow_zero, Nat.cast_zero, zero_smul] using (hasDerivAt_const z (1 : A))
  | succ n ih =>
    rw [show (fun w => R w ^ (n + 1)) = (fun w => R w ^ n) * R by
      funext w
      exact pow_succ (R w) n]
    apply (ih.mul h).congr_deriv
    simp only [smul_mul_assoc, neg_mul, mul_neg, pow_succ, mul_assoc,
      Nat.cast_succ, add_smul, one_smul]

theorem jet_of_first
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {U : Set ℂ} {R : ℂ → A} (hU : IsOpen U)
    (h : FirstResolventDerivativeLaw U R) : ResolventJetLaw U R := by
  intro m
  induction m with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero]
  | succ m ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hp := (resolvent_pow_deriv (h z hz) (m + 1)).const_smul
      (((-1 : ℂ) ^ m) * (Nat.factorial m : ℂ))
    have hd := hp.congr_of_eventuallyEq (f₁ := iteratedDeriv m R)
      (Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => ih w hw))
    rw [hd.deriv, smul_smul, smul_neg, ← neg_smul, Nat.factorial_succ,
      Nat.cast_mul, pow_succ (-1 : ℂ)]
    congr 1
    ring

/-- All orders on the supplied open resolvent domain. -/
theorem resolvent_jets
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {U : Set ℂ} {op : A} {R : ℂ → A}
    (h : IsResolventFamily U op R) : ResolventJetLaw U R :=
  jet_of_first h.1 (first_resolvent_derivative h)

/-- Scalar spectral power series at a point away from the listed eigenvalues. -/
theorem SpectralPowerSummability.summable {ev : ℕ → ℂ} {q : ℕ}
    (h : SpectralPowerSummability ev q) {z : ℂ} (hz : ∀ n, z ≠ ev n) :
    Summable (fun n => ((z - ev n)⁻¹) ^ q) := by
  obtain ⟨b, hb, hbound⟩ := h.majorant {z} isCompact_singleton (by simpa using hz)
  apply Summable.of_norm_bounded hb
  intro n
  rw [norm_pow]
  exact hbound z (Set.mem_singleton z) n

end Secondgen.Foundations.A9
