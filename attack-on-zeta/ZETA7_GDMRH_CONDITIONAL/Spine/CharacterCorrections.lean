import ZETA7_GDMRH_CONDITIONAL.Spine.PrimitiveCharacterCore

/-! Compatibility wrapper retaining the real-axis Euler majorants.
The full-complex GDMRHCP root does not import these estimates.
All original public theorem names remain available. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology

namespace Zeta7GDMRH

def primitiveEulerBlock {L q : ℕ} [NeZero q] (a : ZMod q)
    (p : ℕ) (σ : ℝ) : ℂ :=
  ∑' v : ℕ, ((Real.log p * ((p : ℝ) ^ (-σ)) ^ (v + 1) : ℝ) : ℂ) *
    primitiveGaussAggregate (L := L) a (p ^ (v + 1))

theorem primitiveEulerBlock_norm_le {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (hc : L.Coprime q) (a : ZMod q)
    (p : ℕ) (hp : p.Prime) (σ : ℝ) (hσ : 1 ≤ σ) :
    ‖primitiveEulerBlock (L := L) a p σ‖ ≤ 2 * (L.totient : ℝ) := by
  let r : ℝ := (p : ℝ) ^ (-σ)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hr0 : 0 ≤ r := Real.rpow_nonneg hp0.le _
  have hrinv : r ≤ (p : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hrhalf : r ≤ 1 / 2 := by
    apply hrinv.trans
    rw [← one_div, div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hlogr : Real.log (p : ℝ) * r ≤ 1 := by
    calc
      _ ≤ (p : ℝ) * r := mul_le_mul_of_nonneg_right (Real.log_le_self hp0.le) hr0
      _ ≤ (p : ℝ) * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hrinv hp0.le
      _ = 1 := mul_inv_cancel₀ hp0.ne'
  have hpoint (v : ℕ) :
      ‖((Real.log p * ((p : ℝ) ^ (-σ)) ^ (v + 1) : ℝ) : ℂ) *
        primitiveGaussAggregate (L := L) a (p ^ (v + 1))‖ ≤
        (L.totient : ℝ) * (1 / 2 : ℝ) ^ v := by
    change ‖((Real.log p * r ^ (v + 1) : ℝ) : ℂ) *
      primitiveGaussAggregate (L := L) a (p ^ (v + 1))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hlog0 (pow_nonneg hr0 _)), pow_succ]
    have hv : r ^ v ≤ (1 / 2 : ℝ) ^ v := pow_le_pow_left₀ hr0 hrhalf _
    calc
      _ = (Real.log p * r) * r ^ v *
          ‖primitiveGaussAggregate (L := L) a (p ^ (v + 1))‖ := by ring
      _ ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ v * (L.totient : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul hlogr hv (pow_nonneg hr0 _) zero_le_one
        · exact primitiveGaussAggregate_norm_le_totient hc a _
        · exact norm_nonneg _
        · positivity
      _ = _ := by ring
  have hg := summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hb := tsum_of_norm_bounded (hg.mul_left (L.totient : ℝ)).hasSum hpoint
  rw [tsum_mul_left, tsum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)] at hb
  unfold primitiveEulerBlock
  convert hb using 1 <;> ring

def primitiveEulerCorrection {L q : ℕ} [NeZero q] (a : ZMod q) (σ : ℝ) : ℂ :=
  ∑ p ∈ (L * q).primeFactors, primitiveEulerBlock (L := L) a p σ

theorem primitiveEulerCorrection_norm_le {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (hc : L.Coprime q) (a : ZMod q) (σ : ℝ) (hσ : 1 ≤ σ) :
    ‖primitiveEulerCorrection (L := L) a σ‖ ≤
      ((L.primeFactors.card : ℝ) + 1) * (2 * (L.totient : ℝ)) := by
  have hp : q.Prime := Fact.out
  have hn : (L * q).primeFactors.card ≤ L.primeFactors.card + 1 := by
    rw [Nat.primeFactors_mul (NeZero.ne L) (NeZero.ne q), hp.primeFactors]
    simpa using Finset.card_union_le L.primeFactors ({q} : Finset ℕ)
  unfold primitiveEulerCorrection
  calc
    _ ≤ ∑ p ∈ (L * q).primeFactors, ‖primitiveEulerBlock (L := L) a p σ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _p ∈ (L * q).primeFactors, 2 * (L.totient : ℝ) :=
      Finset.sum_le_sum fun p hm =>
        primitiveEulerBlock_norm_le hc a p (Nat.prime_of_mem_primeFactors hm) σ hσ
    _ = ((L * q).primeFactors.card : ℝ) * (2 * (L.totient : ℝ)) := by
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

#check conductor_product_of_coprime
#print axioms conductor_product_of_coprime
#check kingsJoined_primitive_eval_nat
#print axioms kingsJoined_primitive_eval_nat
#check primitiveGaussAggregate_eq
#print axioms primitiveGaussAggregate_eq
#check primitiveGaussAggregate_norm_le_totient
#print axioms primitiveGaussAggregate_norm_le_totient
#check primitiveEulerCorrection_norm_le
#print axioms primitiveEulerCorrection_norm_le

end Zeta7GDMRH
