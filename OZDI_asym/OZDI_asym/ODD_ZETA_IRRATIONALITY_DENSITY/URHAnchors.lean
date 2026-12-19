import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFrequency
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHQuadrature
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Signed tests with adaptive anchors

The choices at cutoff M may depend on the character, exponent and M.
Each successful test needs only M signed correlations to control M²
terms of the original energy. Subpower growth also controls all choices.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter OZDIAsym.LogarithmicDensity

theorem univ_log_pos : 0 < logLower (fun _ => True) := by
  refine lt_of_lt_of_le zero_lt_one ?_
  unfold logLower
  apply le_liminf_of_le (mean_bdd (weight_le _)).isCoboundedUnder_ge
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (zero_lt_one.trans hn') (Nat.cast_le.mpr (Nat.le_succ n))
  rw [mean, le_div_iff₀ (Real.log_pos hn'), one_mul]
  refine (hl.trans (log_add_one_le_harmonic n)).trans_eq ?_
  simp [weight, harmonic_eq_sum_Icc, one_div]

def blockError (j : ℕ) : ℝ := 3240 / ((j:ℝ)+1)

theorem blockError_nonneg (j : ℕ) : 0 ≤ blockError j := by
  unfold blockError
  positivity

theorem blockError_small : PrefixSmall blockError := by
  intro ε hε
  obtain ⟨C,hC,hc⟩ := harmonic_subpower
    (u := fun k => 36 / ((k:ℝ)+1)) (fun _ => le_rfl) ε hε
  refine ⟨90*C, by positivity, ?_⟩
  intro n
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc n) (by norm_num : (0:ℝ) ≤ 90))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  unfold blockError
  exact le_of_eq (by ring)

theorem blockEnergy_nonneg (c : ℕ → ℂ) (j : ℕ) : 0 ≤ blockEnergy c j :=
  Finset.sum_nonneg fun _ _ => by unfold relativeTerm; positivity

theorem block_iff_cancellation (c : ℕ → ℂ) :
    PrefixSmall (blockEnergy c) ↔ Cancellation c := by
  unfold PrefixSmall Cancellation
  simp only [sum_blocks]
  exact (square_prefix (u := relativeTerm c) (fun _ => by unfold relativeTerm; positivity)).symm

def Selects (M : ℕ) (a : ℕ → ℕ) : Prop := ∀ j < M, InWindow j (a j)

theorem selects_square (M : ℕ) : Selects M (fun j => j^2) := by
  intro j _
  exact ⟨le_rfl, by nlinarith⟩

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def AnchorTest (M : ℕ) (y : ℝ) : Prop :=
  ∃ a : ℕ → ℕ, Selects M a ∧ (∑ j ∈ Finset.range M, pairScore χ (a j)) ≤ y

theorem anchor_error {M : ℕ} {a : ℕ → ℕ} (ha : Selects M a) :
    |(∑ k ∈ Finset.range (M^2), relativeTerm (delta (samples χ.LFunction)) k) -
      2 * ∑ j ∈ Finset.range M, pairScore χ (a j)| ≤
        ∑ j ∈ Finset.range M, blockError j := by
  rw [← sum_blocks, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj => block_pairScore χ (ha j (Finset.mem_range.mp hj)))

/-- A bound for the full energy controls every selection simultaneously. -/
theorem cross_all_anchors (h : CrossBound χ) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, ∀ a : ℕ → ℕ, Selects M a →
      (∑ j ∈ Finset.range M, pairScore χ (a j)) ≤ C * (M:ℝ)^t := by
  have hb := (block_iff_cancellation _).mpr ((cross_iff χ).mp h)
  obtain ⟨C,hC,hc⟩ := hb.all (blockEnergy_nonneg _) t ht
  obtain ⟨D,hD,hd⟩ := blockError_small.all blockError_nonneg t ht
  refine ⟨(C+D)/2, by positivity, ?_⟩
  intro M a ha
  have hh := (abs_le.mp (anchor_error χ ha)).1
  rw [← sum_blocks] at hh
  linarith only [hh, hc M, hd M]

theorem cross_of_frequent_anchors (h : FrequentTest (AnchorTest χ)) : CrossBound χ := by
  apply (cross_iff χ).mpr
  apply (block_iff_cancellation _).mp
  refine prefix_of_frequent (blockEnergy_nonneg _) blockError_nonneg blockError_small ?_ h
  rintro M y ⟨a,ha,hy⟩
  have hh := (abs_le.mp (anchor_error χ ha)).2
  rw [sum_blocks]
  linarith only [hh, hy]

/-- Existence of successful choices even on sparse cutoff sets is
equivalent to the original bound. The selected sites need not be nested. -/
theorem frequent_anchors_iff : FrequentTest (AnchorTest χ) ↔ CrossBound χ := by
  refine ⟨cross_of_frequent_anchors χ, ?_⟩
  intro h
  apply frequent_of_logLower univ_log_pos
  intro t ht
  obtain ⟨C,hC,hc⟩ := cross_all_anchors χ h t ht
  exact ⟨C,hC,Eventually.of_forall fun M _ =>
    ⟨_, selects_square M, hc M _ (selects_square M)⟩⟩

theorem primitive_grh_of_frequent_anchors
    (h : ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N),
      ψ.IsPrimitive → FrequentTest (AnchorTest ψ)) :
    ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N),
      ψ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        ψ.LFunction s = 0 → s.re = (1:ℝ)/2 :=
  primitive_grh_of_cross fun N _ ψ hp => cross_of_frequent_anchors ψ (h N ψ hp)

#print axioms log_cover_of_margin
#print axioms moment_step
#print axioms block_pairScore
#print axioms anchor_error
#print axioms cross_all_anchors
#print axioms frequent_anchors_iff
#print axioms primitive_grh_of_frequent_anchors

end Secondgen.Admission.OddURH

end
