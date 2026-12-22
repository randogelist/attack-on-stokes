import New.Rows.RowVolume
import New.Selmer.TwistForRows
import New.Selmer.RowsExist
import RHRed.AHVRSeven.Spine.A02
import RHRed.AHVRSeven.Spine.A06
import RHRed.AHVRSeven.Spine.A07

/-!
Replace existential budgets at each lift by their pointwise least nonnegative
costs. The construction of the family adapts New/Selmer/FitTwistsExist.lean
from Levent Alpöge with Claude, copyright 2026 Anthropic, PBC. See the compact
project's NOTICE and LICENSE (Apache 2.0).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace RHRed.AHVRSeven

section Least

open Real Module

private theorem exp_bound_inf {S : Set ℝ} (hn : S.Nonempty) {x k : ℝ} (hk : 0 ≤ k)
    (h : ∀ b ∈ S, x ≤ exp (k * b)) : x ≤ exp (k * sInf S) := by
  by_cases hx : 0 < x
  · rcases hk.eq_or_lt with he | hp
    · obtain ⟨b, hb⟩ := hn
      simpa only [← he, zero_mul] using h b hb
    · rw [← log_le_iff_le_exp hx, mul_comm, ← div_le_iff₀ hp]
      apply le_csInf hn
      intro b hb
      rw [div_le_iff₀ hp, mul_comm, log_le_iff_le_exp hx]
      exact h b hb
  · exact (le_of_not_gt hx).trans (exp_pos _).le

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ} {O : AuxPair E r n}
  {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}

private theorem increase_price {a b : ℝ}
    (h : DenominatorLe ι O e₀ Z a) (hab : a ≤ b) : DenominatorLe ι O e₀ Z b := by
  intro d hd y y' hu hv
  apply (h d hd y y' hu hv).trans
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

private theorem inf_price {S : Set ℝ} (hn : S.Nonempty)
    (h : ∀ b ∈ S, DenominatorLe ι O e₀ Z b) : DenominatorLe ι O e₀ Z (sInf S) := by
  intro d hd y y' hu hv
  rw [← mul_assoc]
  refine exp_bound_inf hn (by positivity) ?_
  intro b hb
  rw [mul_assoc]
  exact h b hb d hd y y' hu hv

end Least

open Submodule Data Polynomial Finset Real

section Family

variable {P : Parameters} (D : Data P) (θ : PrimePadicIso → D.MFoldTwist) (j : D.LiftIndex)

def TestsAt (ι : PrimePadicIso) (b : ℝ) : Prop :=
  DenominatorLe ι.2 _ D.e₀ (D.goodLift ((θ ι).powTwist j) j).range b ∧
  ∀ p : D.Pair, ∀ H : p.IsRankOne j,
    DenominatorLe ι.2 _ (tupleIdem _ fun _ ↦ .X - 1)
      (ℂ ∙ (p.lValueData H.1 ((θ ι).powTwist j)).trivialLift) b

def allowed (l : ℕ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∀ ι : PrimePadicIso, ι.1.1 = l → TestsAt D θ j ι b}

noncomputable def intrinsicCost (l : ℕ) : ℝ := sInf (allowed D θ j l)

theorem intrinsic_minimum (l : ℕ) (hn : (allowed D θ j l).Nonempty) :
    IsLeast (allowed D θ j l) (intrinsicCost D θ j l) := by
  have lower : ∀ b ∈ allowed D θ j l, 0 ≤ b := fun _ h ↦ h.1
  refine ⟨⟨le_csInf hn lower, fun ι hι ↦ ⟨?_, fun p hp ↦ ?_⟩⟩,
    fun _ hb ↦ csInf_le ⟨0, lower⟩ hb⟩
  · exact inf_price hn fun _ hb ↦ (hb.2 ι hι).1
  · exact inf_price hn fun _ hb ↦ (hb.2 ι hι).2 p hp

def IntrinsicBudget : Prop :=
  (∀ l, (allowed D θ j l).Nonempty) ∧
  ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum (intrinsicCost D θ j) ≤ D.B₀

/-- A signed witness can be clipped at zero. Apply its budget to the subset
where the witness is nonnegative. -/
theorem budget_of_tests (γ : ℕ → ℝ)
    (h : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → T.sum γ ≤ D.B₀)
    (t : ∀ ι : PrimePadicIso, TestsAt D θ j ι (γ ι.1.1)) : IntrinsicBudget D θ j := by
  have clipped (l : ℕ) : (if 0 ≤ γ l then γ l else 0) ∈ allowed D θ j l := by
    refine ⟨?_, ?_⟩
    · split
      · assumption
      · exact le_rfl
    intro ι he
    have le : γ ι.1.1 ≤ (if 0 ≤ γ l then γ l else 0) := by
      rw [he]
      split <;> linarith
    exact ⟨increase_price (t ι).1 le, fun p hp ↦ increase_price ((t ι).2 p hp) le⟩
  have hn : ∀ l, (allowed D θ j l).Nonempty := fun l ↦ ⟨_, clipped l⟩
  refine ⟨hn, ?_⟩
  intro T hT
  calc
    T.sum (intrinsicCost D θ j) ≤ ∑ l ∈ T, if 0 ≤ γ l then γ l else 0 :=
      sum_le_sum fun l _ ↦ (intrinsic_minimum D θ j l (hn l)).2 (clipped l)
    _ = (T.filter fun l ↦ 0 ≤ γ l).sum γ := by rw [sum_filter]
    _ ≤ _ := h _ fun l hl ↦ hT l (mem_filter.mp hl).1

structure IntrinsicFit : Prop where
  coprime (ι : PrimePadicIso) : Nat.Coprime ι.1.1 (θ ι).levelNorm
  denominators (i : D.LiftIndex) : IntrinsicBudget D θ i
  heights (i : D.LiftIndex) (p : D.Pair) s : p.IsRamified → HeightLe (D.x ^ 999) fun ι ↦
    (p.ratio ((θ ι).powTwist i) s)⁻¹

theorem fit_iff_intrinsic : D.IsFitFamily θ ↔ IntrinsicFit D θ := by
  constructor
  · intro h
    refine ⟨h.coprime, ?_, h.height_le⟩
    intro i
    obtain ⟨γ, b, t⟩ := h.denominator_le i
    exact budget_of_tests D θ i γ b t
  · intro h
    refine ⟨h.coprime, ?_, h.heights⟩
    intro i
    obtain ⟨hn, b⟩ := h.denominators i
    exact ⟨intrinsicCost D θ i, b, fun ι ↦
      (intrinsic_minimum D θ i _ (hn ι.1.1)).1.2 ι rfl⟩

end Family

open Multiset

-- These finite sums depend only on D and the prime set. Check them outside
-- the row and twist construction so they have a separate elaboration budget.
set_option maxHeartbeats 12000000 in
private theorem prime_budgets {P} (D : Data P) (T : Finset ℕ) (hT : ∀ l ∈ T, Nat.Prime l) :
    (∑ l ∈ T, rowBudget D l * log l ≤ D.B₀) ∧
    (∑ l ∈ T, 9 * crudeUnit l D * log l ≤ D.x ^ 999) := by
  have L {a} : ∑ l ∈ T, padicValNat l a * log l ≤ log⁺ a := by grw [log_of_nat_eq_posLog,
    log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ subset_union_right,
    ← T.subset_union_left] <;> simp_all [Nat.factorization_def]
  push_cast [rowBudget, _root_.loss, lambdaLoss, crudeUnit, add_mul, @mul_assoc ℝ,
    sum_add_distrib, ← mul_sum]
  grw [L, sum_le_sum fun _ _ ↦ by grw [mul_comm, log_le_self (by simp)], sum_le_hasSum _ (by simp)
    (hasSum_coe_mul_geometric_of_norm_lt_one (by bound)), L, (A07
    ..).choose_spec.2.1, classNumber_le, L, L, prod_le_prod' (by simp; tauto), prod_const,
    Nat.card_Ioc, tsub_tsub_le_tsub_add, add_tsub_cancel_left]
  push_cast [↓log_of_nat_eq_posLog, sub_half, Nat.cast_natAbs, abs_discr_eq_rootDiscr_pow,
    finrank_eq_two_mul_card_infinitePlace]
  all_goals try exact neg_one_lt_zero.le.trans (Nat.cast_nonneg _)
  exacts [⟨add_halves D.B₀ ▸ add_le_add D.le_of_hasLogBound D.le_of_hasLogBound,
    D.le_of_hasLogBound⟩, D.nat_le_of_hasLogBound, D.algebraMap_mem_cycloField]

set_option maxHeartbeats 12000000 in
/-- A01 with the arbitrary denominator budgets eliminated. -/
theorem A01_intrinsic {P} (D : Data P) : ∃ θ, IntrinsicFit D θ := by
  choose R' F' using fun {ℓ} {_ : ThePrime ℓ} {ι : PadicIso ℓ} (p : {p : D.Pair × D.LiftIndex //
    p.1.IsRankOne p.2}) ↦ exists_row_for_all_twists ι (isApt_rank_one 1 p.2) 1 (fun _ ↦ {0}) 1 (by
    have := (@isFiniteTypeAt_char ℓ _ _ D.E _ _ · 1 Unit _ _ continuous_one (by simp))
    simp_rw [← C_1]
    use! continuous_one <;> simp_all [IsTraceNondeg, Matrix.trace, ← Matrix.ext_iff, IsLabelledAt,
      ↓aroots_X_sub_C, isGoodAt_iff]) (by simp) (by use ?_, ?_, ⟨p.1.2, ?_⟩ <;> simp [← cons_zero,
         countP_cons] <;> grind [Pair.IsRankOne,
    Int.units_natAbs, !(D.nat_lt_of_hasLogBound : 2 * D.h₂ ^ 2 + D.t < D.w _ _)])
  choose R F using fun {ℓ} {_ : ThePrime ℓ} {ι} (a : _ × (D.finite_eigenPart _
    (D.goodForms _)).toFinset) ↦ exists_hasRow_auxPair ι ((Set.Finite.mem_toFinset _).1 a.2.2) a.1
  choose τ H using fun κ : PrimePadicIso ↦ @A06 _ D κ.1 ⟨⟩ ⟨κ.2⟩ _ _
    (·.getRight?.map 0 |> @RowBlockIndex _ 1) _
    (Sum.rec _ _) (Sum.rec (⟨_, F · |>.1⟩) (⟨_, F' · |>.1⟩)) ⌊D.r * rowBudget D κ.1⌋₊.succ
  choose s s' using prime_budgets D
  refine ⟨τ, ?_⟩
  exact ⟨fun κ ↦ (@coprime_q_of_isAuxiliary _ _ _ ⟨⟩ _ (H κ ⟨1, .refl,
    D.nat_le_of_hasLogBound⟩).1.1).1, fun j ↦ budget_of_tests D τ j _ s (fun κ ↦
    have := ThePrime.mk; ⟨A02 _ _ (H ..).1 (D.range_goodLift_le fun q y a c k
      m ↦ dite (y = 0) (by simp [·]) (subset_span ⟨⟨⟨y, a.1⟩, rfl⟩,
      ⟨c, m, isApt_auxPair D _ j k, D.range_tupleIdem_le k⟩, _, D.lifts_auxLift _ a.2, _, _,
      F ⟨j, q, by simpa using mt (D.goodForms_inf_eigenPart_eq_bot (D.hasRigidLabels_spaceW j)
      (D.hasRigidLabels_spaceW ⟨_, D.nat_le_of_hasLogBound, .refl⟩) · |>.le a) ·⟩, by simp [auxPair,
      liftChar, twist_one_spec], (H ..).2.1 (.inl _)⟩)), fun p h ↦ A02 _ _
      (H ..).1 (span_mono (forall_eq.2 ⟨by simp, ⟨_, trivialLift_mem_range_tupleProj_rank_one _ h,
      isApt_rank_one _ h, le_rfl⟩, _, LValueData.auxPair_lifts_trivialLift _, _, _, F' ⟨(p, j),
      h⟩, by simp [twist_one_spec], (H ..).2.1 (.inr _)⟩))⟩), (.of_le s' fun _ ↦ H _ · |>.2.2 · · ·)⟩

/-- A01 in its original form. -/
theorem A01 {P} (D : Data P) : ∃ θ, D.IsFitFamily θ := by
  obtain ⟨θ, hθ⟩ := A01_intrinsic D
  exact ⟨θ, (fit_iff_intrinsic D θ).mpr hθ⟩

end RHRed.AHVRSeven
