import RHRed.GIGAGP_E01.Spine.Short
import RHRed.GIGAGP_E01.Spine.TightLift
import RHRed.GIGAGP_E01.Spine.CompactRows

/-!
GIGA_GP E01 · main
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The short-index witness gives both bounds for the same scalar.
-/

set_option autoImplicit true

section
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P} (D : Data P)

/-- One scalar simultaneously supplies the logarithm and every local norm. -/
lemma Data.gp_common_q :
    ∃ q : ℚ, 0 < q ∧
      log q = ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        (⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ : ℤ) * log l ∧
      ∀ (l : ℕ) [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^
        (⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ : ℤ) := by
  refine exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
    (fun l ↦ ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋) ?_ ?_
  · intro l hl
    rcases mem_union.mp hl with hp | hp
    · exact (mem_filter.mp hp).2.1
    · rw [mem_singleton.mp hp]
      exact D.N_prime
  · intro l hl
    simp only [mem_union, mem_singleton, not_or] at hl
    simp [Data.allowedLoss, hl.1, hl.2]

lemma Data.gp_short_forms_tight : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + (D.x ^ 99 + 5 * D.budget))) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.GPIndexLe y (#t) (#t * finrank ℂ D.Column * D.budget) := by
  obtain ⟨q, q0, e, v⟩ := D.gp_common_q
  exact ⟨q, q0, (q : ℂ) • D.projectedPoincare, rfl,
    D.gp_short_arch_at (q := q) q0 e, D.gp_short_index_at (q := q) v⟩
end

-- New/Endgame/LongForms.lean L78–92
section
open Finset LinearMap Real Submodule LevelPlaces.LevelForm
lemma Data.gp_family_tight {P} (D : Data P) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
  (∃ nt, ∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.GPIndexLe y nt δ) ∧ ∀ σ,
  covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + (D.x ^ 99 + 5 * D.budget))) := by
  obtain ⟨⟨q, q0, B, hB, ⟨S, hS, sp, size⟩, index⟩, -, -, t, ht, big⟩ :=
    D.gp_short_forms_tight, D.enough_forms
  -- the family: a basis among the translates
  let Y := Set.image2 (B ·) t S
  obtain ⟨y, hy, -, i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  rw [(by simp [Y, ← Set.iUnion_image_left, span_iUnion₂, sp]
          simp [hB, range_smul, q0.ne'] : iSup _ = span ℂ Y)] at big
  -- index and length
  exact ⟨_, y, i, big, ⟨#t, _, mul_le_mul_of_nonneg_right ht (HasLogBound.pos D).le, index t _ y
    (Set.image2_subset_left hS <| hy ·)⟩, fun σ ↦ covolumeSq_le
    (have ⟨s, _, φ, h, e⟩ := hy ·; by simpa [e] using size φ h s σ)⟩
end

namespace GPArithmetic
open Finset Real LinearMap Submodule LevelPlaces.LevelForm
noncomputable section

variable {Q : Parameters} (D : Data Q)

/-- Any independent family with the stated volume and index bounds gives
the archimedean estimate for the reciprocal of its index denominator. -/
theorem gp_certificate_arch {l B : ℕ} {y : Fin l → D.rows}
    (hB : B ≠ 0) (hi : LinearIndependent ℂ y)
    (hl : (1 - 4 / D.b ^ 2) * D.rowDim ≤ l)
    (hIX : D.IndexLe y (log (B : ℝ) / 2))
    (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
      exp (l * (D.mainHeight - D.m * D.remainder + (D.x ^ 99 + 5 * D.budget)))) :
    ∀ τ : ℂ ≃+* ℂ, ‖τ ((B : ℂ)⁻¹)‖ ≤ ‖τ (gpPplus D)‖ *
      exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
        D.rowDim * D.b + D.m * D.gpLiftArch) := by
  classical
  intro σ
  have hp : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast, ← exp_log hp, ← exp_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (gp_forced_arch D σ) (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  obtain ⟨θ, o⟩ := exists_isFitFamily D
  obtain ⟨_, _, Z⟩ := D.volume_iota_eq_prod_liftVolume
  have hd := Data.heightLe_volume_rows hi hl hIX hV o
  have h0 : (0 : ℝ) ≤ 2 * (_ + _ + _) + _ :=
    (((hd.pow 2).mul (Data.gp_tight_volume_sq o)).mono le_rfl
      (by simp [field]; simp [(Z _).1])).nonneg
  unfold Data.mainHeight at h0 ⊢
  unfold Data.gpLiftArch
  apply sub_nonneg.mp
  refine (add_nonneg (sub_nonneg.mpr (gp_reserve D hl))
    (div_nonneg h0 (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
  try push_cast
  ring

end
end GPArithmetic

namespace GPArithmetic
open Finset IntermediateField Module Real AdjoinSimple
noncomputable section

variable {Q : Parameters} (D : Data Q)

/-- For any positive integer with the prescribed local exponents, take
the reciprocal, all its embeddings, the reduced fraction 1/B and the
degree-one rounded table. No family of rows is required. -/
theorem gp_certificate_finite {B nt : ℕ} (hB : B ≠ 0)
    (hv : ∀ p : ℕ, B.factorization p = 2 * D.gpIndexPower nt p) :
    let W : ℂ := (B : ℂ)⁻¹
    ∃ (s : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ)) (σ : (ℚ⟮W⟯ →ₐ[ℚ] ℂ) → ℂ ≃+* ℂ)
      (κ : ℕ →₀ ℕ),
      W ≠ 0 ∧ IsAlgebraic ℚ W ∧
      (∀ ι : PrimePadicIso, ‖ι.2 W‖ ≤ exp (gpTableCost D nt ι.1.val)) ∧
      (∀ j, j ∈ s) ∧ (∀ j, σ j W = j (gen ℚ W)) ∧
      s.card = finrank ℚ ℚ⟮W⟯ ∧ 0 < s.card ∧ B ≠ 0 ∧ Nat.Coprime (1 : ℤ).natAbs B ∧
      (∏ j ∈ s, σ j W) * (B : ℂ) = ((1 : ℤ) : ℂ) ∧
      (∀ p ∈ κ.support, Nat.Prime p) ∧
      (∀ p : ℕ, p.Prime → κ p = ⌊(s.card : ℝ) * gpTableCost D nt p / log p⌋₊) ∧
      GIGA_GP B κ := by
  classical
  intro W
  have hw : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  have hA : IsAlgebraic ℚ W := (isAlgebraic_natCast (R := ℚ) (A := ℂ) B).inv
  have hbot : ℚ⟮W⟯ = ⊥ :=
    adjoin_simple_eq_bot_iff.mpr ((⊥ : IntermediateField ℚ ℂ).inv_mem (IntermediateField.natCast_mem _ B))
  have hu (j : ℚ⟮W⟯ →ₐ[ℚ] ℂ) : j = ℚ⟮W⟯.val :=
    algHom_ext_of_eq_adjoin ℚ (hbot.trans (adjoin_empty ℚ ℂ).symm) (by simp)
  let s : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ) := {ℚ⟮W⟯.val}
  have hs : s.card = 1 := card_singleton _
  obtain ⟨κ, _, hκ, hT⟩ := gp_rounded_table D 1 nt
  have hu0 (p : ℕ) : 0 ≤ gpUnits D p := by unfold gpUnits; positivity
  have he (p : ℕ) : gpTableCost D nt p =
      (gpUnits D p + (B.factorization p : ℝ)) * log p := by
    rw [hv, gpTableCost, add_mul, add_comm]
    simp only [gpProjection, gpLoose, gpUnits, Data.gpIndex, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  refine ⟨s, fun _ => RingEquiv.refl ℂ, κ,
    inv_ne_zero hw, hA, ?_, fun j => mem_singleton.mpr (hu j), fun j => by rw [hu j] <;> rfl,
    by rw [hs, hbot, IntermediateField.finrank_bot],
    by rw [hs]; decide, hB, by simp, ?_, hκ, ?_, ?_⟩
  · intro i
    have hp : (0 : ℝ) < i.1.val := by exact_mod_cast i.1.property.pos
    rw [he]
    refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (hu0 i.1.val)) (log_natCast_nonneg i.1.val)))
    unfold W
    have ht : (B : ℚ_[i.1.val]) ≠ 0 := by exact_mod_cast hB
    rw [map_inv₀, norm_inv, map_natCast, ← map_natCast (algebraMap ℚ_[i.1.val] (PadicAlgCl i.1.val)) B]
    change ‖((B : ℚ_[i.1.val]) : PadicAlgCl i.1.val)‖⁻¹ ≤ _
    rw [PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation ht, Padic.valuation_natCast,
      zpow_neg, zpow_natCast, inv_inv, Nat.factorization_def B i.1.property, exp_nat_mul, exp_log hp]
  · calc
      _ = (∏ _j ∈ s, W) * (B : ℂ) := by
        apply congrArg (fun z : ℂ => z * (B : ℂ))
        exact Finset.prod_congr rfl (fun _ _ => by simp only [RingEquiv.refl_apply])
      _ = W * (B : ℂ) := by rw [Finset.prod_const, hs, pow_one]
      _ = ((1 : ℤ) : ℂ) := by simpa only [Int.cast_one] using inv_mul_cancel₀ hw
  · intro p hp
    have hlp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
    simp only [hs, Nat.cast_one, one_mul, he p, mul_div_cancel_right₀ _ hlp.ne',
      Nat.floor_add_natCast (hu0 p), hT p, if_pos hp, hv p]
  · refine Nat.dvd_prod_pow_of_factorization_le hB (f := κ) fun p => ?_
    rw [hv, hT]
    exact Nat.le_add_left _ _

end
end GPArithmetic

namespace GPArithmetic
open Finset IntermediateField Module Real AdjoinSimple
noncomputable section

variable {Q : Parameters} (D : Data Q)

/-- Assemble the comparison and its reduced field norm. The declared table
has no separate allowance for the auxiliary inverse factors. -/
theorem gp_certificate :
    ∃ (l nt : ℕ) (y : Fin l → D.rows) (δ : ℝ) (W : ℂ)
      (s : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ)) (σ : (ℚ⟮W⟯ →ₐ[ℚ] ℂ) → ℂ ≃+* ℂ)
      (a : ℤ) (b : ℕ) (κ : ℕ →₀ ℕ),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤ l ∧
      δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget ∧ D.GPIndexLe y nt δ ∧
      W ≠ 0 ∧ IsAlgebraic ℚ W ∧
      (∀ τ : ℂ ≃+* ℂ, ‖τ W‖ ≤ ‖τ (gpPplus D)‖ *
        exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
          D.rowDim * D.b + D.m * D.gpLiftArch)) ∧
      (∀ ι : PrimePadicIso, ‖ι.2 W‖ ≤ exp (gpTableCost D nt ι.1.val)) ∧
      (∀ j, j ∈ s) ∧ (∀ j, σ j W = j (gen ℚ W)) ∧
      s.card = finrank ℚ ℚ⟮W⟯ ∧ 0 < s.card ∧ b ≠ 0 ∧ Nat.Coprime a.natAbs b ∧
      (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ) ∧
      (∀ p ∈ κ.support, Nat.Prime p) ∧
      (∀ p : ℕ, p.Prime → κ p = ⌊(s.card : ℝ) * gpTableCost D nt p / log p⌋₊) ∧
      GIGA_GP b κ := by
  classical
  obtain ⟨l, y, hi, hl, ⟨nt, δ, hδ, hI⟩, hV⟩ := D.gp_family_tight
  obtain ⟨B, hB, hv, hIX⟩ := gp_index_den D hI
  obtain ⟨s, σ, κ, hw, hA, hrest⟩ := gp_certificate_finite D (nt := nt) hB hv
  exact ⟨l, nt, y, δ, (B : ℂ)⁻¹, s, σ, 1, B, κ, hi, hl, hδ, hI, hw, hA,
    gp_certificate_arch D hB hi hl hIX hV, hrest⟩

end
end GPArithmetic
