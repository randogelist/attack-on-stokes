import RHRed.GIGAGP_E01.Spine.Budget

/-!
GIGA_GP E01 · Arithmetic
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

namespace GPArithmetic
open Finset Real LinearMap Submodule LevelPlaces.LevelForm
noncomputable section

variable {Q : Parameters} (D : Data Q)
variable {b : ℕ} {a : ℤ} {κ : ℕ →₀ ℕ} {W : ℂ} {I : Type*}

/-- At any deficient prime take the rational norm FIRST and use its reduced
denominator. All automorphisms here act on the right of the fixed local map. -/
theorem gp_norm_local (s : Finset I) (σ : I → ℂ ≃+* ℂ) (T : ℕ → ℝ)
    (hb : b ≠ 0) (hcop : Nat.Coprime a.natAbs b)
    (hrel : (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ))
    (hf : ∀ i : PrimePadicIso, ‖i.2 W‖ ≤ exp (T i.1.val))
    {p : ℕ} (h : p ∈ (b.factorization - κ).support) :
    (b.factorization p : ℝ) * log p ≤ s.card * T p := by
  have hp := prime_of_deficit_mem h
  letI : Fact p.Prime := ⟨hp⟩
  let ι : ℂ ≃+* PadicAlgCl p :=
    (exists_ringEquiv_extend (@mk_complex_eq_mk_padicAlgCl ..)
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p))).choose
  let i : PrimePadicIso := ⟨⟨p, hp⟩, ι⟩
  have H := reduced_local_norm hb hcop hrel i (κ := κ) h
  apply exp_le_exp.mp
  change exp ((b.factorization i.1.val : ℝ) * log i.1.val) ≤ exp (s.card * T p)
  rw [← H, map_prod, norm_prod, exp_nat_mul, ← Finset.prod_const]
  exact prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hf ⟨i.1, (σ j).trans i.2⟩

theorem gp_exact (s : Finset I) (σ : I → ℂ ≃+* ℂ) (T : ℕ → ℝ)
    (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p)
    (hcop : Nat.Coprime a.natAbs b) (hrel : (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ))
    (hf : ∀ i : PrimePadicIso, ‖i.2 W‖ ≤ exp (T i.1.val))
    (ht : ∀ p : ℕ, p.Prime → ⌊(s.card : ℝ) * T p / log p⌋₊ ≤ κ p) : GIGA_GP b κ := by
  refine (GIGA_GP_iff hb hκ).mpr ?_
  intro p hp
  by_contra! h
  have hl : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have he := gp_norm_local (κ := κ) s σ T hb hcop hrel hf (p := p) (deficit_mem_iff.mpr h)
  exact (not_le_of_gt h) ((Nat.le_floor ((le_div_iff₀ hl).mpr he)).trans (ht p hp))

/-- The factor 2 n I is an integer before any floors. -/
theorem gp_index_only (nt : ℕ) (s : Finset I) (σ : I → ℂ ≃+* ℂ) (hs : 0 < s.card)
    (hb : b ≠ 0) (hκ : ∀ p ∈ κ.support, Nat.Prime p)
    (hcop : Nat.Coprime a.natAbs b) (hrel : (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ))
    (hf : ∀ i : PrimePadicIso, ‖i.2 W‖ ≤ exp (gpTableCost D nt i.1.val))
    (ht : ∀ p ∈ (b.factorization - κ).support, 2 * s.card * D.gpIndexPower nt p ≤ κ p) :
    log (residual b κ : ℝ) / (s.card : ℝ) ≤
      ∑ p ∈ (b.factorization - κ).support, gpProjection D p := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs
  rw [log_residual_eq_sum hb hκ, Finset.sum_div]
  refine sum_le_sum fun p hp => ?_
  have he := gp_norm_local s σ (gpTableCost D nt) hb hcop hrel hf hp
  have hk : 2 * (s.card : ℝ) * D.gpIndexPower nt p ≤ (κ p : ℝ) := by
    exact_mod_cast ht p hp
  unfold gpTableCost Data.gpIndex at he
  rw [div_le_iff₀ hn]
  linarith only [he, mul_le_mul_of_nonneg_right hk (log_natCast_nonneg p)]

end
end GPArithmetic

namespace GPArithmetic
open Finset IntermediateField Module Real AdjoinSimple
noncomputable section

variable {Q : Parameters} (D : Data Q)

-- New/Selmer/FitTwistsExist.lean L38–54. Here the original budget is summed.
open Data in
lemma gpLoose_sum (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, gpLoose D p ≤ D.B₀ := by
  choose s s' using fun T (hT : ∀ l ∈ T, Nat.Prime l) ↦ show ∑ l ∈ T, rowBudget D l * log l ≤ D.B₀ ∧
      ∑ l ∈ T, 9 * crudeUnit l D * log l ≤ D.x ^ 999 by -- the budgets, summed over the primes
    clear * - hT
    have L {a} : ∑ l ∈ T, padicValNat l a * log l ≤ log⁺ a := by grw [log_of_nat_eq_posLog,
      log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ subset_union_right,
      ← T.subset_union_left] <;> simp_all [Nat.factorization_def]
    push_cast [rowBudget, _root_.loss, lambdaLoss, crudeUnit, add_mul, @mul_assoc ℝ,
      sum_add_distrib, ← mul_sum]
    grw [L, sum_le_sum fun _ _ ↦ by grw [mul_comm, log_le_self (by simp)], sum_le_hasSum _ (by simp)
      (hasSum_coe_mul_geometric_of_norm_lt_one (by bound)), L, (exists_length_shaOdd_le
      ..).choose_spec.2.1, classNumber_le, L, L, prod_le_prod' (by simp; tauto), prod_const,
      Nat.card_Ioc, tsub_tsub_le_tsub_add, add_tsub_cancel_left]
    push_cast [↓log_of_nat_eq_posLog, sub_half, Nat.cast_natAbs, abs_discr_eq_rootDiscr_pow,
      finrank_eq_two_mul_card_infinitePlace]
    all_goals try exact neg_one_lt_zero.le.trans (Nat.cast_nonneg _)
    exacts [⟨add_halves D.B₀ ▸ add_le_add D.le_of_hasLogBound D.le_of_hasLogBound,
      D.le_of_hasLogBound⟩, D.nat_le_of_hasLogBound, D.algebraMap_mem_cycloField]
  exact s S hS

-- The norm uses the full set of embeddings of the generated field.
theorem gp_reduced_norm (W : ℂ) (hW : IsAlgebraic ℚ W) :
    ∃ (s : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ)) (σ : (ℚ⟮W⟯ →ₐ[ℚ] ℂ) → ℂ ≃+* ℂ)
      (a : ℤ) (b : ℕ),
      (∀ j, j ∈ s) ∧ (∀ j, σ j W = j (gen ℚ W)) ∧
      s.card = finrank ℚ ℚ⟮W⟯ ∧ 0 < s.card ∧ b ≠ 0 ∧ Nat.Coprime a.natAbs b ∧
      (∏ j ∈ s, σ j W) * (b : ℂ) = (a : ℂ) := by
  classical
  letI : NumberField ℚ⟮W⟯ := @NumberField.mk _ _ _ (adjoin.finiteDimensional hW.isIntegral)
  let σ : (ℚ⟮W⟯ →ₐ[ℚ] ℂ) → ℂ ≃+* ℂ :=
    fun j => (exists_ringEquiv_extend rfl ℚ⟮W⟯.val j.1).choose
  have hσ (j : ℚ⟮W⟯ →ₐ[ℚ] ℂ) : σ j W = j (gen ℚ W) := by
    have h := (exists_ringEquiv_extend rfl ℚ⟮W⟯.val j.1).choose_spec (gen ℚ W)
    first | exact h | exact h.symm
  let q := Algebra.norm ℚ (gen ℚ W)
  have hp : (∏ j : ℚ⟮W⟯ →ₐ[ℚ] ℂ, σ j W) = algebraMap ℚ ℂ q := by
    dsimp only [q]
    rw [Algebra.norm_eq_prod_embeddings]
    exact Finset.prod_congr rfl fun j _ => hσ j
  have hc : (Finset.univ : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ)).card = finrank ℚ ℚ⟮W⟯ := by
    simp
  have hs : 0 < (Finset.univ : Finset (ℚ⟮W⟯ →ₐ[ℚ] ℂ)).card := by
    rw [hc]
    exact finrank_pos
  refine ⟨univ, σ, q.num, q.den, by simp, hσ, hc, hs, q.den_nz, q.reduced, ?_⟩
  have hq : algebraMap ℚ ℂ q = (q : ℂ) := by simp
  rw [hp, hq, Rat.cast_def]
  exact div_mul_cancel₀ _ (by exact_mod_cast q.den_nz)

lemma gp_rows_bound {l nt : ℕ} {y : Fin l → D.rows} {δ : ℝ} (I : D.GPIndexLe y nt δ)
    (p : ℕ) (hp : p.Prime) :
    gpTableCost D nt p ≤ 2 * δ + (D.rowDim : ℝ) * D.m * ((D.r : ℝ) + D.k) * D.B₀ := by
  have he : D.gpIndex nt p ≤ δ := by simpa using I.1 {p}
  have hg : gpLoose D p ≤ D.B₀ := by simpa using gpLoose_sum D {p} (by simpa using hp)
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hg (by positivity))

/-- The cutoff uses a uniform bound only. No denominator enters it. -/
theorem gp_table_exists (n : ℕ) (T : ℕ → ℝ) {L : ℝ}
    (hu : ∀ p : ℕ, p.Prime → T p ≤ L) :
    ∃ κ : ℕ →₀ ℕ, (∀ p ∈ κ.support, Nat.Prime p) ∧
      ∀ p : ℕ, p.Prime → κ p = ⌊(n : ℝ) * T p / log p⌋₊ := by
  let f : ℕ → ℕ := fun p => if p.Prime then ⌊(n : ℝ) * T p / log p⌋₊ else 0
  let S := (range (⌊exp (n * L)⌋₊ + 1)).filter Nat.Prime
  have h : ∀ p, f p ≠ 0 → p ∈ S := by
    intro p hf
    have hp : p.Prime := by by_contra hn; simp [f, hn] at hf
    have hl := log_pos (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
    have h1 : 1 ≤ ⌊(n : ℝ) * T p / log p⌋₊ := by
      simpa [f, hp] using Nat.one_le_iff_ne_zero.mpr hf
    have hu' : 1 ≤ (n : ℝ) * T p / log p := by
      by_cases hx : 0 ≤ (n : ℝ) * T p / log p
      · have hy : (1 : ℝ) ≤ (⌊(n : ℝ) * T p / log p⌋₊ : ℝ) := by exact_mod_cast h1
        exact hy.trans (Nat.floor_le hx)
      · rw [Nat.floor_of_nonpos (not_le.mp hx).le] at h1
        omega
    rw [le_div_iff₀ hl, one_mul] at hu'
    have hz := hu'.trans (mul_le_mul_of_nonneg_left (hu p hp) (Nat.cast_nonneg n))
    have hle : (p : ℝ) ≤ exp (n * L) := by
      simpa [exp_log (show 0 < (p : ℝ) by exact_mod_cast hp.pos)] using exp_le_exp.mpr hz
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ.mpr (Nat.le_floor hle)), hp⟩
  refine ⟨Finsupp.onFinset S f h, fun p hp => ?_, fun p hp => if_pos hp⟩
  exact (mem_filter.mp (h p (Finsupp.mem_support_iff.mp hp))).2

end
end GPArithmetic
