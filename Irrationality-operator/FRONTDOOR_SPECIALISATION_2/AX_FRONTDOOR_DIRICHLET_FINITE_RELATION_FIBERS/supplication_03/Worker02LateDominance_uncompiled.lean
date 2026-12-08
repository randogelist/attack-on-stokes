import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.Receiver_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE.SubAxioms_uncompiled
import Frontdoor.DenominatorEdge
import Frontdoor.AlphabetEdge
import Frontdoor.CubicGrowthEdge
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Worker 02 isolated AX06 SA02 candidate.
The existing quantitative AX06 argument is contracted to the frozen
receiver and native FRONTDOOR arithmetic. In particular no AX03, AX04,
AX05 or AX06 proof-bearing candidate is imported. The actual upstream
conclusions remain ordinary theorem parameters, not new assumptions.
All term and tail readouts are the frozen subspine definitions.
Source-only until an exact native work-check. -/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_worker02_relationBound_nonneg (g : DirichletLIndex →₀ ℂ) :
    0 ≤ relationBound g := by
  classical
  unfold relationBound Finsupp.sum
  apply mul_nonneg
  · unfold dirichletLBound
    exact tsum_nonneg (fun _ => by positivity)
  · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem ax06_worker02_relationShift_norm_le
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (g : DirichletLIndex →₀ ℂ) (r : ℕ) :
    ‖relationShift g r‖ ≤ relationBound g := by
  classical
  unfold relationShift relationBound Finsupp.sum
  calc
    ‖∑ i ∈ g.support, g i * dirichletLValue i r‖ ≤
        ∑ i ∈ g.support, ‖g i * dirichletLValue i r‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ g.support, dirichletLBound * ‖g i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, mul_comm dirichletLBound]
      exact mul_le_mul_of_nonneg_left (h04.uniform_bound i r) (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem ax06_worker02_signedDigit_abs_le {b : ℕ} {σ : ℝ}
    (c d : FrontdoorCode b σ) (n : ℕ) :
    |ax06SignedDigit c d n| ≤ (NumberTheory.Frontdoor.alphabet b σ n : ℝ) := by
  have hc : (c.1 n : ℝ) ≤ (NumberTheory.Frontdoor.alphabet b σ n : ℝ) := by
    exact_mod_cast (c.2 n).2
  have hd : (d.1 n : ℝ) ≤ (NumberTheory.Frontdoor.alphabet b σ n : ℝ) := by
    exact_mod_cast (d.2 n).2
  have hc0 : (0 : ℝ) ≤ (c.1 n : ℝ) := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (d.1 n : ℝ) := Nat.cast_nonneg _
  unfold ax06SignedDigit
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem ax06_worker02_signedDigit_abs_ge_one {b : ℕ} {σ : ℝ}
    (c d : FrontdoorCode b σ) (n : ℕ) (hne : c.1 n ≠ d.1 n) :
    1 ≤ |ax06SignedDigit c d n| := by
  unfold ax06SignedDigit
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : (c.1 n : ℝ) + 1 ≤ (d.1 n : ℝ) := by
      exact_mod_cast (show c.1 n + 1 ≤ d.1 n by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hh : (d.1 n : ℝ) + 1 ≤ (c.1 n : ℝ) := by
      exact_mod_cast (show d.1 n + 1 ≤ c.1 n by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem ax06_worker02_differenceTerm_norm {b : ℕ} {σ : ℝ}
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (n : ℕ) :
    ‖ax06SubspineTerm g c d n‖ =
      |ax06SignedDigit c d n| / (NumberTheory.Frontdoor.denom b (n + 1) : ℝ) *
        ‖relationShift g (n + 1)‖ := by
  simp only [ax06SubspineTerm, relationShift, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_natCast, Real.norm_eq_abs]

theorem ax06_worker02_differenceTerm_majorant {b : ℕ} {σ : ℝ}
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (n : ℕ) :
    ‖ax06SubspineTerm g c d n‖ ≤ relationBound g * maximalDigitTerm b σ n := by
  rw [ax06_worker02_differenceTerm_norm]
  unfold maximalDigitTerm
  calc
    _ ≤ ((NumberTheory.Frontdoor.alphabet b σ n : ℝ) /
          (NumberTheory.Frontdoor.denom b (n + 1) : ℝ)) * relationBound g := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (ax06_worker02_signedDigit_abs_le c d n)
          (NumberTheory.Frontdoor.denom_cast_positive b (n + 1)).le
      · exact ax06_worker02_relationShift_norm_le h04 g (n + 1)
      · exact norm_nonneg _
      · exact div_nonneg (Nat.cast_nonneg _)
          (NumberTheory.Frontdoor.denom_cast_positive b (n + 1)).le
    _ = _ := mul_comm _ _

theorem ax06_worker02_differenceTail_norm_le {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (j : ℕ) :
    ‖ax06SubspineTail g c d j‖ ≤
      2 * relationBound g /
        ((NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
          (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ)) := by
  have hm : Summable (fun k : ℕ => maximalDigitTerm b σ (k + (j + 1))) :=
    (summable_nat_add_iff (j + 1)).2 (h05.maximalSummable b σ hb hs ht)
  unfold ax06SubspineTail
  calc
    _ ≤ ∑' k : ℕ, relationBound g * maximalDigitTerm b σ (k + (j + 1)) :=
      tsum_of_norm_bounded (hm.mul_left (relationBound g)).hasSum
        (fun k => ax06_worker02_differenceTerm_majorant h04 g c d (k + (j + 1)))
    _ = relationBound g * (∑' k : ℕ, maximalDigitTerm b σ (k + (j + 1))) :=
      hm.tsum_mul_left (relationBound g)
    _ ≤ relationBound g * (2 /
        ((NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
          (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ))) :=
      mul_le_mul_of_nonneg_left (h05.tail b σ hb hs ht j) (ax06_worker02_relationBound_nonneg g)
    _ = _ := by ring

theorem ax06_worker02_late_digit_bounds {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h03 : DirichletShiftLeadingCoefficient)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ N J : ℕ, 1 ≤ N ∧ relationCoefficient g N ≠ 0 ∧
      ∀ (c d : FrontdoorCode b σ) (j : ℕ), J ≤ j →
        c.1 j ≠ d.1 j →
        (‖relationCoefficient g N‖ /
          (2 * (NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
            (N : ℝ) ^ (2 * (j + 1))) ≤ ‖ax06SubspineTerm g c d j‖) ∧
        (‖ax06SubspineTail g c d j‖ ≤ ‖relationCoefficient g N‖ /
          (4 * (NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
            (N : ℝ) ^ (2 * (j + 1)))) := by
  classical
  obtain ⟨N, hN, ha, _, _, R, hR⟩ := h03 g hg
  have ha0 : 0 < ‖relationCoefficient g N‖ := norm_pos_iff.mpr ha
  have hlim : Tendsto (fun j : ℕ =>
      (2 * relationBound g) * ((N : ℝ) ^ (2 * (j + 1)) /
        (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ))) atTop (nhds (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 2 * relationBound g)).mul (h05.domination b σ hb hs ht N hN)
  have hev := hlim.eventually_lt_const (show 0 < ‖relationCoefficient g N‖ / 4 by positivity)
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 hev
  refine ⟨N, max R J0, hN, ha, ?_⟩
  intro c d j hj hne
  let q : ℝ := (NumberTheory.Frontdoor.denom b (j + 1) : ℝ)
  let w : ℝ := (NumberTheory.Frontdoor.weight b σ (j + 1) : ℝ)
  let p : ℝ := (N : ℝ) ^ (2 * (j + 1))
  let a : ℝ := ‖relationCoefficient g N‖
  let B : ℝ := relationBound g
  have hq : 0 < q := NumberTheory.Frontdoor.denom_cast_positive b (j + 1)
  have hw : 0 < w := by
    dsimp [w]
    exact_mod_cast NumberTheory.Frontdoor.weight_pos_of_cutoff b σ (j + 1)
      (NumberTheory.Frontdoor.cubic_cutoff b hb (j + 1))
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < p := pow_pos hNp _
  have ha' : 0 < a := ha0
  have hRj : R ≤ j + 1 :=
    le_trans (le_trans (le_max_left R J0) hj) (Nat.le_succ j)
  have hJj : J0 ≤ j := le_trans (le_max_right _ _) hj
  have hlead : a / (2 * p) ≤ ‖relationShift g (j + 1)‖ := hR _ hRj
  have hsmall : (2 * B) * (p / w) < a / 4 := hJ0 j hJj
  have hcross : (2 * B) * p < (a / 4) * w := by
    rw [← mul_div_assoc] at hsmall
    exact (div_lt_iff₀ hw).1 hsmall
  have htailbound : 2 * B / (q * w) ≤ a / (4 * q * p) := by
    apply (div_le_div_iff₀ (mul_pos hq hw) (by positivity : 0 < 4 * q * p)).2
    calc
      (2 * B) * (4 * q * p) = ((2 * B) * p) * (4 * q) := by ring
      _ ≤ ((a / 4) * w) * (4 * q) :=
        mul_le_mul_of_nonneg_right hcross.le (show 0 ≤ 4 * q by positivity)
      _ = a * (q * w) := by ring
  have hfirst : a / (2 * q * p) ≤ ‖ax06SubspineTerm g c d j‖ := by
    rw [ax06_worker02_differenceTerm_norm]
    change a / (2 * q * p) ≤ |ax06SignedDigit c d j| / q * ‖relationShift g (j + 1)‖
    calc
      _ = (1 / q) * (a / (2 * p)) := by
        field_simp [hq.ne', hp.ne'] <;> ring
      _ ≤ _ := mul_le_mul
        (div_le_div_of_nonneg_right (ax06_worker02_signedDigit_abs_ge_one c d j hne) hq.le)
        hlead (by positivity) (div_nonneg (abs_nonneg _) hq.le)
  have htail : ‖ax06SubspineTail g c d j‖ ≤ a / (4 * q * p) :=
    (ax06_worker02_differenceTail_norm_le hb hs ht h04 h05 g c d j).trans htailbound
  exact ⟨hfirst, htail⟩

theorem ax06_worker02_sa02_provider
    (h03 : DirichletShiftLeadingCoefficient)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE) :
    AX06_SA02_LATE_DOMINANCE := by
  intro b σ hb hs ht g hg
  obtain ⟨N, J, hN, ha, hbounds⟩ := ax06_worker02_late_digit_bounds hb hs ht h03 h04 h05 g hg
  refine ⟨J, ?_⟩
  intro c d j hj hne
  obtain ⟨hfirst, htail⟩ := hbounds c d j hj hne
  let q : ℝ := (NumberTheory.Frontdoor.denom b (j + 1) : ℝ)
  let p : ℝ := (N : ℝ) ^ (2 * (j + 1))
  let a : ℝ := ‖relationCoefficient g N‖
  have hq : 0 < q := NumberTheory.Frontdoor.denom_cast_positive b (j + 1)
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < p := pow_pos hNp _
  have ha0 : 0 < a := norm_pos_iff.mpr ha
  have hpos : 0 < a / (4 * q * p) :=
    div_pos ha0 (mul_pos (mul_pos (by norm_num) hq) hp)
  have hhalf : a / (2 * q * p) = 2 * (a / (4 * q * p)) := by
    field_simp [hq.ne', hp.ne'] <;> ring
  change a / (2 * q * p) ≤ ‖ax06SubspineTerm g c d j‖ at hfirst
  change ‖ax06SubspineTail g c d j‖ ≤ a / (4 * q * p) at htail
  change ‖ax06SubspineTail g c d j‖ < ‖ax06SubspineTerm g c d j‖
  linarith only [hfirst, htail, hpos, hhalf]

end NumberTheory.FrontdoorSpecialisation2
