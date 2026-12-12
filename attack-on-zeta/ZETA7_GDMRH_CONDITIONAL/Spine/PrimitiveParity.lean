import ZETA7_GDMRH_CONDITIONAL.Spine.CharacterCorrections
import ZETA7_GDMRH_CONDITIONAL.Spine.PrimitiveEulerResponse
import Mathlib.Analysis.Normed.Group.Bounded

/-!
The centered gamma and principal-pole correction in the frozen Gauss
direction. The aggregate bound at every natural n already includes
the two parity test points 1 and L*q-1. No characterwise triangle
inequality with a growing number of q-characters is used.
-/
set_option autoImplicit false
noncomputable section
open Complex Set
open scoped BigOperators Topology

namespace Zeta7GDMRH

open LanglandsAssembly.AHVRPNTSharpCutoff

def centeredGamma (ε : ℂ) (s : ℂ) : ℂ :=
  (Complex.digamma ((s + ε) / 2) -
    Complex.digamma (((2 : ℂ) + ε) / 2)) / 2

def characterCenteredGamma {c : ℕ} (χ : DirichletCharacter ℂ c)
    (s : ℂ) : ℂ := by
  classical
  exact if χ.Even then centeredGamma 0 s else centeredGamma 1 s

theorem characterCenteredGamma_parity {c : ℕ}
    (χ : DirichletCharacter ℂ c) (s : ℂ) :
    characterCenteredGamma χ s =
      (centeredGamma 0 s + centeredGamma 1 s) / 2 +
      χ (-1) * ((centeredGamma 0 s - centeredGamma 1 s) / 2) := by
  classical
  rcases χ.even_or_odd with he | ho
  · have hval : χ (-1) = 1 := he
    rw [characterCenteredGamma, if_pos he, hval]
    ring
  · have hval : χ (-1) = -1 := ho
    rw [characterCenteredGamma, if_neg ho.not_even, hval]
    ring

private theorem natCast_pred_level_eq_neg_one {m c : ℕ} [NeZero m]
    (hc : c ∣ m) : ((m - 1 : ℕ) : ZMod c) = -1 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  rw [Nat.cast_sub hm, Nat.cast_one, (ZMod.natCast_eq_zero_iff m c).mpr hc]
  simp

/-- Sum of the even/odd gamma responses in the actual primitive direction. -/
def weightedCenteredGamma {L q : ℕ} [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  ∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
    kingsGaussCoefficient a ψ *
      characterCenteredGamma (kingsJoinedCharacter η ψ).primitiveCharacter s

theorem weightedCenteredGamma_eq_twoMoments {L q : ℕ} [NeZero L] [NeZero q]
    (a : ZMod q) (s : ℂ) :
    weightedCenteredGamma (L := L) a s =
      primitiveGaussAggregate (L := L) a 1 *
        ((centeredGamma 0 s + centeredGamma 1 s) / 2) +
      primitiveGaussAggregate (L := L) a (L * q - 1) *
        ((centeredGamma 0 s - centeredGamma 1 s) / 2) := by
  classical
  letI : NeZero (L * q) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne q)⟩
  unfold weightedCenteredGamma primitiveGaussAggregate
  simp only [characterCenteredGamma_parity, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro η _
  apply Finset.sum_congr rfl
  intro ψ _
  rw [natCast_pred_level_eq_neg_one (kingsJoinedCharacter η ψ).conductor_dvd_level]
  simp only [Nat.cast_one, map_one]
  ring

private theorem digamma_continuousAt_right (z : ℂ) (hz : 0 < z.re) :
    ContinuousAt Complex.digamma z := by
  have hG : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    apply (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
    intro n hn
    have he := congrArg Complex.re hn
    change 0 < w.re at hw
    simp only [Complex.neg_re, Complex.natCast_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ho : IsOpen {w : ℂ | 0 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have ha := hG.analyticAt (ho.mem_nhds hz)
  simpa only [Complex.digamma_def, logDeriv_apply] using
    ha.deriv.continuousAt.div ha.continuousAt (Complex.Gamma_ne_zero_of_re_pos hz)

private theorem centeredGamma_continuousOn (ε : ℂ) (he : 0 ≤ ε.re) :
    ContinuousOn (fun σ : ℝ => centeredGamma ε (σ : ℂ)) (Icc 1 2) := by
  intro σ hσ
  have hpos : 0 < (((σ : ℂ) + ε) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
    linarith [hσ.1]
  have harg : ContinuousAt (fun x : ℝ => ((x : ℂ) + ε) / 2) σ :=
    (Complex.continuous_ofReal.continuousAt.add continuousAt_const).div_const _
  have hd := (digamma_continuousAt_right _ hpos).comp harg
  exact ((hd.sub continuousAt_const).div_const _).continuousWithinAt

theorem weightedCenteredGamma_uniform_bound (L : ℕ) [NeZero L] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {q : ℕ} [NeZero q] [Fact q.Prime],
      L.Coprime q → ∀ (a : ZMod q) (σ : ℝ), σ ∈ Icc 1 2 →
        ‖weightedCenteredGamma (L := L) a (σ : ℂ)‖ ≤ B := by
  obtain ⟨B0, h0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (centeredGamma_continuousOn 0 (by norm_num))
  obtain ⟨B1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (centeredGamma_continuousOn 1 (by norm_num))
  have h0pos : 0 ≤ B0 := (norm_nonneg _).trans (h0 1 (by norm_num))
  have h1pos : 0 ≤ B1 := (norm_nonneg _).trans (h1 1 (by norm_num))
  refine ⟨(L.totient : ℝ) * (B0 + B1),
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg h0pos h1pos), ?_⟩
  intro q _ _ hc a σ hσ
  let U := (centeredGamma 0 (σ : ℂ) + centeredGamma 1 (σ : ℂ)) / 2
  let V := (centeredGamma 0 (σ : ℂ) - centeredGamma 1 (σ : ℂ)) / 2
  have hU : ‖U‖ ≤ (B0 + B1) / 2 := by
    dsimp [U]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add (h0 σ hσ) (h1 σ hσ))) (by norm_num)
  have hV : ‖V‖ ≤ (B0 + B1) / 2 := by
    dsimp [V]
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (h0 σ hσ) (h1 σ hσ))) (by norm_num)
  rw [weightedCenteredGamma_eq_twoMoments]
  change ‖primitiveGaussAggregate (L := L) a 1 * U +
    primitiveGaussAggregate (L := L) a (L * q - 1) * V‖ ≤ _
  calc
    _ ≤ ‖primitiveGaussAggregate (L := L) a 1 * U‖ +
        ‖primitiveGaussAggregate (L := L) a (L * q - 1) * V‖ :=
      norm_add_le _ _
    _ ≤ (L.totient : ℝ) * ((B0 + B1) / 2) +
        (L.totient : ℝ) * ((B0 + B1) / 2) := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (primitiveGaussAggregate_norm_le_totient hc a 1) hU
          (norm_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul (primitiveGaussAggregate_norm_le_totient hc a _) hV
          (norm_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by ring

/-- The only primitive conductor-one contribution is the principal pair. -/
theorem kingsJoined_conductor_one_iff {L q : ℕ} [NeZero L] [NeZero q]
    (η : DirichletCharacter ℂ L) (ψ : DirichletCharacter ℂ q)
    (hc : L.Coprime q) :
    (kingsJoinedCharacter η ψ).conductor = 1 ↔ η = 1 ∧ ψ = 1 := by
  rw [kingsJoined_conductor η ψ hc, Nat.mul_eq_one,
    ← DirichletCharacter.eq_one_iff_conductor_eq_one η,
    ← DirichletCharacter.eq_one_iff_conductor_eq_one ψ]

theorem weightedPrincipalCoefficient {L q : ℕ} [NeZero L] [NeZero q]
    (hc : L.Coprime q) (a : ZMod q) :
    (∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
      kingsGaussCoefficient a ψ *
        (if (kingsJoinedCharacter η ψ).conductor = 1 then (1 : ℂ) else 0)) =
      kingsGaussCoefficient a 1 := by
  classical
  simp_rw [kingsJoined_conductor_one_iff _ _ hc]
  simp [mul_ite, ite_and]

#check weightedCenteredGamma_eq_twoMoments
#print axioms weightedCenteredGamma_eq_twoMoments
#check weightedCenteredGamma_uniform_bound
#print axioms weightedCenteredGamma_uniform_bound
#check weightedPrincipalCoefficient
#print axioms weightedPrincipalCoefficient

end Zeta7GDMRH
