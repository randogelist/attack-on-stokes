import RHRed.GIGAGP.Spine.Norm
import RHRed.GIGAGP_E01.main

/-! Optional product formula for the first-round scalar and its individual norms. -/

set_option autoImplicit false

namespace GPArithmetic
open Finset Real LinearMap Submodule LevelPlaces.LevelForm
noncomputable section
variable {Q : Parameters} (D : Data Q)

theorem gp_projection_table (n : ℕ) :
    ∃ ρ : ℕ →₀ ℕ, ρ.support ⊆ gpTableSupport D n ∧ (∀ p ∈ ρ.support, Nat.Prime p) ∧
      ∀ p : ℕ, p.Prime → ρ p = ⌊(n : ℝ) * gpUnits D p⌋₊ := by
  obtain ⟨ρ, hs, hp, he⟩ := gp_rounded_table D n 0
  exact ⟨ρ, hs, hp, fun p h => by simp [he p, h, Data.gpIndexPower]⟩

/-- Adding the valuation vector of B gives a specified quotient. -/
theorem gp_cofactor (ρ : ℕ →₀ ℕ) {B : ℕ} (hB : B ≠ 0) :
    C (ρ + B.factorization) = B * C ρ := by
  unfold C
  rw [Finsupp.prod_add_index' (h := fun a k : ℕ => a ^ k) (fun a => pow_zero a)
    (fun a b c => pow_add a b c), Nat.prod_factorization_pow_eq_self hB, mul_comm]

/-- For fixed n the only rounded term is independent of the translate count. -/
theorem gp_floor_split (n nt : ℕ) {p : ℕ} (hp : p.Prime) :
    ⌊(n : ℝ) * gpTableCost D nt p / log p⌋₊ =
      ⌊(n : ℝ) * D.rowDim * D.m * ((D.r : ℝ) + D.k) * (rowBudget D p : ℝ)⌋₊ +
        2 * n * nt * D.gpIndexPower 1 p := by
  have hl : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  let a := (n : ℝ) * D.rowDim * D.m * ((D.r : ℝ) + D.k) * (rowBudget D p : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have e : (n : ℝ) * gpTableCost D nt p / log p =
      a + ((2 * n * nt * D.gpIndexPower 1 p : ℕ) : ℝ) := by
    rw [div_eq_iff hl.ne']
    unfold a gpTableCost gpProjection gpLoose Data.gpIndex Data.gpIndexPower
    push_cast
    ring
  rw [e, Nat.floor_add_natCast ha]

/-- For any table with the prescribed floor, the product has this same cofactor.
The projection table is fixed before the choice of translate count or rows. -/
theorem gp_table_product {n nt B : ℕ} {ρ κ : ℕ →₀ ℕ}
    (hB : B ≠ 0) (hv : ∀ p, B.factorization p = 2 * D.gpIndexPower nt p)
    (hρ : ∀ p ∈ ρ.support, Nat.Prime p)
    (hU : ∀ p : ℕ, p.Prime → ρ p = ⌊(n : ℝ) * gpUnits D p⌋₊)
    (hκ : ∀ p ∈ κ.support, Nat.Prime p)
    (hT : ∀ p : ℕ, p.Prime → κ p = ⌊(n : ℝ) * gpTableCost D nt p / log p⌋₊) :
    κ = ρ + (B ^ n).factorization ∧ C κ = B ^ n * C ρ := by
  have e : κ = ρ + (B ^ n).factorization := by
    apply Finsupp.ext
    intro p
    rw [Finsupp.add_apply]
    by_cases hp : p.Prime
    · have ha : (n : ℝ) * gpUnits D p =
          (n : ℝ) * D.rowDim * D.m * ((D.r : ℝ) + D.k) * (rowBudget D p : ℝ) := by
        unfold gpUnits
        ring
      rw [hT p hp, gp_floor_split D n nt hp, hU p hp, ha, Nat.factorization_pow,
        Finsupp.smul_apply, hv]
      simp only [nsmul_eq_mul, Nat.cast_id, Data.gpIndexPower]
      ring
    · rw [Finsupp.notMem_support_iff.mp (mt (hκ p) hp),
        Finsupp.notMem_support_iff.mp (mt (hρ p) hp),
        Nat.factorization_eq_zero_of_not_prime _ hp, add_zero]
  exact ⟨e, by rw [e]; exact gp_cofactor ρ (pow_ne_zero n hB)⟩

theorem gp_table_at (n nt : ℕ) :
    ∃ κ : ℕ →₀ ℕ, κ.support ⊆ gpTableSupport D n ∧ (∀ p ∈ κ.support, Nat.Prime p) ∧
      ∀ p : ℕ, p.Prime → κ p = ⌊(n : ℝ) * gpTableCost D nt p / log p⌋₊ := by
  obtain ⟨κ, hS, hκ, hT⟩ := gp_rounded_table D n (n * nt)
  refine ⟨κ, hS, hκ, fun p hp => ?_⟩
  rw [hT, if_pos hp, gp_floor_split D n nt hp]
  simp only [gpUnits, Data.gpIndexPower, one_mul, mul_assoc]

lemma gpProjection_nonneg (p : ℕ) : 0 ≤ gpProjection D p := by
  unfold gpProjection gpLoose
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (log_natCast_nonneg p))

/-- Both volume heights refer to the same twists. The product formula
is applied after squaring, without taking any signed local square roots. -/
theorem gp_balance_at {l : ℕ} {y : Fin l → D.rows} {δ : ℝ}
    (hi : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ l)
    (I : D.IndexLe y δ)
    (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
      exp (l * (D.mainHeight - D.m * D.remainder + (D.x ^ 99 + 5 * D.budget)))) :
    -(2 * δ) ≤
      l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
      D.rowDim * D.b - D.rowDim * D.mainHeight +
      D.rowDim * (D.m * (2 * (D.r : ℝ) + 3 * D.k) * D.B₀) := by
  obtain ⟨θ, o⟩ := exists_isFitFamily D
  obtain ⟨_, _, Z⟩ := D.volume_iota_eq_prod_liftVolume
  have hd := Data.heightLe_volume_rows hi hn I hV o
  have h0 : (0 : ℝ) ≤ 2 * (_ + _ + _) + _ :=
    (((hd.pow 2).mul (Data.gp_tight_volume_sq o)).mono le_rfl
      (by simp [field]; simp [(Z _).1])).nonneg
  unfold Data.mainHeight at h0 ⊢
  apply sub_nonneg.mp
  refine (add_nonneg (sub_nonneg.mpr (gp_reserve D hn))
    (div_nonneg h0 (by norm_num : (0 : ℝ) ≤ 2))).trans_eq ?_
  try push_cast
  ring

/-- Translate the forced prime product back to the original bound. -/
lemma gp_arch_bridge (l : ℕ) (σ : ℂ ≃+* ℂ) :
    exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
      D.rowDim * D.b - D.rowDim * D.mainHeight +
      D.rowDim * (D.m * (2 * (D.r : ℝ) + 3 * D.k) * D.B₀)) ≤
    ‖σ (gpPplus D)‖ * exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
      D.rowDim * D.b + D.m * D.gpLiftArch) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (gp_forced_arch D σ) (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  unfold Data.mainHeight Data.gpLiftArch
  apply le_of_eq
  try push_cast
  ring

def gpTotal (nt : ℕ) : ℝ := ∑ p ∈ gpIndexSet D, D.gpIndex nt p

/-- Use the exact finite cost when passing to the upstream volume inequality. -/
lemma gp_index_total {l nt : ℕ} {y : Fin l → D.rows} {δ : ℝ}
    (h : D.GPIndexLe y nt δ) : D.IndexLe y (gpTotal D nt) := by
  unfold gpTotal
  refine ⟨D.gpIndex nt, fun U => ?_, h.2⟩
  calc
    _ ≤ ∑ p ∈ U ∪ gpIndexSet D, D.gpIndex nt p :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p))
    _ = _ := (sum_subset (f := D.gpIndex nt) subset_union_right (fun p _ hp => by
      simp only [Data.gpIndex, gpIndexPower_off D nt p hp, Nat.cast_zero, zero_mul])).symm

def gpIndexProduct (nt : ℕ) : ℂ :=
  ∏ p ∈ gpIndexSet D, (p : ℂ) ^ D.gpIndexPower nt p

def gpIndexScalar (nt : ℕ) : ℂ := ((gpIndexProduct D nt) ^ 2)⁻¹

lemma gpIndexScalar_ne (nt : ℕ) : gpIndexScalar D nt ≠ 0 := by
  unfold gpIndexScalar gpIndexProduct
  refine inv_ne_zero (pow_ne_zero _ (prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ ?_))
  exact_mod_cast (gpIndexSet_prime D hp).ne_zero

lemma gpIndexScalar_arch (nt : ℕ) (σ : ℂ ≃+* ℂ) :
    ‖σ (gpIndexScalar D nt)‖ = exp (-(2 * gpTotal D nt)) := by
  have h : ‖σ (gpIndexProduct D nt)‖ = exp (gpTotal D nt) := by
    rw [gpIndexProduct, map_prod, norm_prod, gpTotal, exp_sum]
    refine prod_congr rfl fun p hp => ?_
    have hpos : (0 : ℝ) < p := by exact_mod_cast (gpIndexSet_prime D hp).pos
    rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast, Data.gpIndex, exp_nat_mul,
      exp_log hpos]
  rw [gpIndexScalar, map_inv₀, map_pow, norm_inv, norm_pow, h, exp_neg, two_mul, exp_add, sq]

lemma gpIndexScalar_local (nt : ℕ) (i : PrimePadicIso) :
    ‖i.2 (gpIndexScalar D nt)‖ = exp (2 * D.gpIndex nt i.1.val) := by
  have hp := i.1.property
  have hpos : (0 : ℝ) < i.1.val := by exact_mod_cast hp.pos
  have h : ‖i.2 (gpIndexProduct D nt)‖ = exp (-(D.gpIndex nt i.1.val)) := by
    rw [gpIndexProduct, map_prod, norm_prod, prod_eq_single i.1.val]
    · rw [map_pow, norm_pow, nat_local_norm i hp.ne_zero, hp.factorization_self, pow_one,
        inv_pow, Data.gpIndex, exp_neg, exp_nat_mul, exp_log hpos]
    · intro p hmem hn
      have hp' := gpIndexSet_prime D hmem
      have hnd : ¬ i.1.val ∣ p :=
        fun hd => hn ((Nat.prime_dvd_prime_iff_eq hp hp').mp hd).symm
      rw [map_pow, norm_pow, nat_local_norm i hp'.ne_zero,
        Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero, inv_one, one_pow]
    · intro hout
      simp [gpIndexPower_off D nt _ hout]
  rw [gpIndexScalar, map_inv₀, map_pow, norm_inv, norm_pow, h, exp_neg, inv_pow,
    inv_inv, two_mul, exp_add, sq]

theorem gp_balance {l nt : ℕ} {y : Fin l → D.rows} {δ : ℝ}
    (hi : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ l)
    (I : D.GPIndexLe y nt δ)
    (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤
      exp (l * (D.mainHeight - D.m * D.remainder + (D.x ^ 99 + 5 * D.budget)))) :
    -(2 * gpTotal D nt) ≤
      l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
      D.rowDim * D.b - D.rowDim * D.mainHeight +
      D.rowDim * (D.m * (2 * (D.r : ℝ) + 3 * D.k) * D.B₀) := by
  exact gp_balance_at D hi hn (gp_index_total D I) hV

/-- Every denominator with the new valuation formula recovers the first
construction's exact scalar, including the case of empty support. -/
theorem gp_index_den_eq {B nt : ℕ} (hB : B ≠ 0)
    (hv : ∀ p, B.factorization p = 2 * D.gpIndexPower nt p) :
    (B : ℂ)⁻¹ = gpIndexScalar D nt := by
  have hsub : B.factorization.support ⊆ gpIndexSet D := by
    intro p hp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hp) (by rw [hv, gpIndexPower_off D nt p hn, mul_zero])
  have e := Nat.prod_factorization_pow_eq_self hB
  rw [Finsupp.prod_of_support_subset _ hsub (fun (p n : ℕ) => p ^ n) (by simp)] at e
  unfold gpIndexScalar gpIndexProduct
  rw [← e, Nat.cast_prod, ← Finset.prod_pow]
  apply congrArg Inv.inv
  refine prod_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, hv, mul_comm 2, pow_mul]

theorem gp_rows (D : Data Q) :
    ∃ (l nt : ℕ) (y : Fin l → D.rows) (δ : ℝ) (W : ℂ),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤ l ∧
      δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget ∧ D.GPIndexLe y nt δ ∧
      W ≠ 0 ∧ IsAlgebraic ℚ W ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ W‖ ≤ ‖σ (gpPplus D)‖ *
        exp (l * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
          D.rowDim * D.b + D.m * D.gpLiftArch)) ∧
      ∀ ι : PrimePadicIso, ‖ι.2 W‖ ≤ exp (gpTableCost D nt ι.1.val) := by
  obtain ⟨l, nt, y, δ, W, _, _, _, _, _, hi, hl, hδ, hI, hw, hA, ha, hf, _⟩ :=
    gp_certificate D
  exact ⟨l, nt, y, δ, W, hi, hl, hδ, hI, hw, hA, ha, hf⟩

end
end GPArithmetic
