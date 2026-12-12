import ZETA7_GDMRH_CONDITIONAL.Spine.CenteredComparison
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Group

/-!
Independent conductor arithmetic and uniform primitive Gauss aggregation.
All results here are unconditional. Identification of the literal Euler
series with the logarithmic derivative of the omitted factor product
is a separate analytical obligation.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology

namespace Zeta7GDMRH

theorem conductor_product_of_coprime {m : ℕ}
    (χ θ : DirichletCharacter ℂ m)
    (hc : Nat.Coprime χ.conductor θ.conductor) :
    (χ * θ).conductor = χ.conductor * θ.conductor := by
  apply dvd_antisymm
  · rw [← hc.lcm_eq_mul]
    exact DirichletCharacter.conductor_mul_dvd_lcm_conductor χ θ
  · have hl := DirichletCharacter.conductor_mul_dvd_lcm_conductor
        (χ * θ) θ⁻¹
    rw [show (χ * θ) * θ⁻¹ = χ by group,
      DirichletCharacter.conductor_inv] at hl
    have hr := DirichletCharacter.conductor_mul_dvd_lcm_conductor
        (χ * θ) χ⁻¹
    rw [show (χ * θ) * χ⁻¹ = θ by group,
      DirichletCharacter.conductor_inv] at hr
    exact hc.mul_dvd_of_dvd_of_dvd
      (hc.dvd_of_dvd_mul_right (hl.trans (Nat.lcm_dvd_mul _ _)))
      (hc.symm.dvd_of_dvd_mul_right (hr.trans (Nat.lcm_dvd_mul _ _)))

theorem kingsJoined_conductor {L q : ℕ} [NeZero L] [NeZero q]
    (η : DirichletCharacter ℂ L) (ψ : DirichletCharacter ℂ q)
    (hc : L.Coprime q) :
    (kingsJoinedCharacter η ψ).conductor = η.conductor * ψ.conductor := by
  letI : NeZero (L * q) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne q)⟩
  let η' := DirichletCharacter.changeLevel (show L ∣ L * q from ⟨q, rfl⟩) η
  let ψ' := DirichletCharacter.changeLevel
    (show q ∣ L * q from ⟨L, Nat.mul_comm L q⟩) ψ
  have hη : η'.conductor = η.conductor :=
    DirichletCharacter.conductor_changeLevel η _
  have hψ : ψ'.conductor = ψ.conductor :=
    DirichletCharacter.conductor_changeLevel ψ _
  have hc' : η'.conductor.Coprime ψ'.conductor := by
    rw [hη, hψ]
    exact hc.of_dvd η.conductor_dvd_level ψ.conductor_dvd_level
  change (η' * ψ').conductor = _
  rw [conductor_product_of_coprime η' ψ' hc', hη, hψ]

private theorem changeLevel_eval_nat {m d : ℕ} (χ : DirichletCharacter ℂ d)
    (hd : d ∣ m) (n : ℕ) (hn : n.Coprime m) :
    (DirichletCharacter.changeLevel hd χ) (n : ZMod m) = χ (n : ZMod d) := by
  simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast] using
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ hd (ZMod.unitOfCoprime n hn)

private theorem primitive_eval_nat_of_coprime {m : ℕ}
    (χ : DirichletCharacter ℂ m) (n : ℕ) (hn : n.Coprime m) :
    χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod m) := by
  calc
    _ = (DirichletCharacter.changeLevel χ.conductor_dvd_level
          χ.primitiveCharacter) (n : ZMod m) :=
      (changeLevel_eval_nat χ.primitiveCharacter χ.conductor_dvd_level n hn).symm
    _ = _ := by rw [DirichletCharacter.changeLevel_primitiveCharacter]

private theorem primitive_eval_nat_of_conductor_eq {m : ℕ}
    (χ : DirichletCharacter ℂ m) (hc : χ.conductor = m) (n : ℕ) :
    χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod m) := by
  by_cases hn : n.Coprime m
  · exact primitive_eval_nat_of_coprime χ n hn
  · have hn' : ¬ n.Coprime χ.conductor := by simpa only [hc] using hn
    rw [χ.primitiveCharacter.map_nonunit
          ((ZMod.isUnit_iff_coprime n χ.conductor).not.mpr hn'),
      χ.map_nonunit ((ZMod.isUnit_iff_coprime n m).not.mpr hn)]

theorem kingsJoined_eval_nat {L q : ℕ}
    (η : DirichletCharacter ℂ L) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    kingsJoinedCharacter η ψ (n : ZMod (L * q)) =
      η (n : ZMod L) * ψ (n : ZMod q) := by
  by_cases hn : n.Coprime (L * q)
  · rw [kingsJoinedCharacter, MulChar.mul_apply,
      changeLevel_eval_nat η _ n hn, changeLevel_eval_nat ψ _ n hn]
  · rw [(kingsJoinedCharacter η ψ).map_nonunit
        ((ZMod.isUnit_iff_coprime n (L * q)).not.mpr hn)]
    by_cases hL : n.Coprime L
    · have hq : ¬ n.Coprime q := fun h =>
        hn (hL.mul_right h)
      rw [ψ.map_nonunit ((ZMod.isUnit_iff_coprime n q).not.mpr hq), mul_zero]
    · rw [η.map_nonunit ((ZMod.isUnit_iff_coprime n L).not.mpr hL), zero_mul]

theorem kingsJoined_primitive_eval_nat {L q : ℕ} [NeZero L] [NeZero q]
    (η : DirichletCharacter ℂ L) (ψ : DirichletCharacter ℂ q)
    (hc : L.Coprime q) (n : ℕ) :
    (kingsJoinedCharacter η ψ).primitiveCharacter
        (n : ZMod (kingsJoinedCharacter η ψ).conductor) =
      η.primitiveCharacter (n : ZMod η.conductor) *
        ψ.primitiveCharacter (n : ZMod ψ.conductor) := by
  letI : NeZero (L * q) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne q)⟩
  letI : NeZero η.conductor := ⟨η.conductor_ne_zero⟩
  letI : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  let d := η.conductor * ψ.conductor
  let P := kingsJoinedCharacter η.primitiveCharacter ψ.primitiveCharacter
  have hd : d ∣ L * q := mul_dvd_mul η.conductor_dvd_level ψ.conductor_dvd_level
  have hc' : η.conductor.Coprime ψ.conductor :=
    hc.of_dvd η.conductor_dvd_level ψ.conductor_dvd_level
  have hP : P.conductor = d := by
    dsimp only [P, d]
    rw [kingsJoined_conductor _ _ hc',
      (DirichletCharacter.isPrimitive_def _).mp η.primitiveCharacter_isPrimitive,
      (DirichletCharacter.isPrimitive_def _).mp ψ.primitiveCharacter_isPrimitive]
  have hη : DirichletCharacter.changeLevel hd
      (DirichletCharacter.changeLevel (show η.conductor ∣ d from ⟨ψ.conductor, rfl⟩)
        η.primitiveCharacter) =
      DirichletCharacter.changeLevel (show L ∣ L * q from ⟨q, rfl⟩) η := by
    rw [← DirichletCharacter.changeLevel_trans]
    rw [η.primitiveCharacter.changeLevel_trans η.conductor_dvd_level
      (show L ∣ L * q from ⟨q, rfl⟩),
      DirichletCharacter.changeLevel_primitiveCharacter]
  have hψ : DirichletCharacter.changeLevel hd
      (DirichletCharacter.changeLevel
        (show ψ.conductor ∣ d from ⟨η.conductor, Nat.mul_comm _ _⟩)
        ψ.primitiveCharacter) =
      DirichletCharacter.changeLevel (show q ∣ L * q from ⟨L, Nat.mul_comm L q⟩) ψ := by
    rw [← DirichletCharacter.changeLevel_trans]
    rw [ψ.primitiveCharacter.changeLevel_trans ψ.conductor_dvd_level
      (show q ∣ L * q from ⟨L, Nat.mul_comm L q⟩),
      DirichletCharacter.changeLevel_primitiveCharacter]
  have hlift : DirichletCharacter.changeLevel hd P = kingsJoinedCharacter η ψ := by
    dsimp only [P, kingsJoinedCharacter]
    rw [map_mul, hη, hψ]
  calc
    _ = (DirichletCharacter.changeLevel hd P).primitiveCharacter
          (n : ZMod (DirichletCharacter.changeLevel hd P).conductor) :=
      congrArg (fun χ : DirichletCharacter ℂ (L * q) =>
        χ.primitiveCharacter (n : ZMod χ.conductor)) hlift.symm
    _ = P.primitiveCharacter (n : ZMod P.conductor) := by
      simpa only [Int.cast_natCast] using
        DirichletCharacter.primitiveCharacter_changeLevel_apply hd P (n : ℤ)
    _ = P (n : ZMod d) := primitive_eval_nat_of_conductor_eq P hP n
    _ = _ := kingsJoined_eval_nat η.primitiveCharacter ψ.primitiveCharacter n

theorem kingsFieldPhase_norm_one {q : ℕ} [NeZero q] (a b : ZMod q) :
    ‖kingsFieldPhase a b‖ = 1 := by
  unfold kingsFieldPhase
  exact AddChar.norm_apply _ _

theorem kingsGaussCoefficient_norm_le_one {q : ℕ} [NeZero q] [Fact q.Prime]
    (a : ZMod q) (ψ : DirichletCharacter ℂ q) :
    ‖kingsGaussCoefficient a ψ‖ ≤ 1 := by
  classical
  have hp : q.Prime := Fact.out
  let S : Finset (ZMod q) := Finset.univ.erase 0
  have hc : ‖(q : ℂ) - 1‖ = ((q - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hp.one_le, Complex.norm_natCast]
  have hcpos : 0 < ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt)
  change ‖(∑ u ∈ S, kingsFieldPhase a u * ψ u⁻¹) / ((q : ℂ) - 1)‖ ≤ 1
  rw [norm_div, hc]
  apply (div_le_iff₀ hcpos).mpr
  rw [one_mul]
  calc
    _ ≤ ∑ u ∈ S, ‖kingsFieldPhase a u * ψ u⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_mul, kingsFieldPhase_norm_one, one_mul]
      exact ψ.norm_le_one _
    _ = ((q - 1 : ℕ) : ℝ) := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)), ZMod.card]

private theorem primitive_principal_eval_nat {q : ℕ} [NeZero q] (n : ℕ) :
    (1 : DirichletCharacter ℂ q).primitiveCharacter
      (n : ZMod (1 : DirichletCharacter ℂ q).conductor) = 1 := by
  have hu : IsUnit (n : ZMod (1 : DirichletCharacter ℂ q).conductor) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    rw [DirichletCharacter.conductor_one]
    exact Nat.coprime_one_right n
  rw [DirichletCharacter.primitiveCharacter_one, MulChar.one_apply hu]

private theorem prime_primitive_nonprincipal_eval_zero {q : ℕ} [NeZero q]
    (hp : q.Prime) (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1)
    (n : ℕ) (hn : q ∣ n) :
    ψ.primitiveCharacter (n : ZMod ψ.conductor) = 0 := by
  have hc : ψ.conductor = q := by
    rcases (Nat.dvd_prime hp).mp ψ.conductor_dvd_level with h | h
    · exact (hψ ((DirichletCharacter.eq_one_iff_conductor_eq_one ψ).mpr h)).elim
    · exact h
  apply ψ.primitiveCharacter.map_nonunit
  rw [ZMod.isUnit_iff_coprime, hc, Nat.coprime_comm,
    hp.coprime_iff_not_dvd]
  exact not_not.mpr hn

theorem primitiveGauss_inversion_nat {q : ℕ} [NeZero q] [Fact q.Prime]
    (a : ZMod q) (n : ℕ) :
    (∑ ψ : DirichletCharacter ℂ q, kingsGaussCoefficient a ψ *
      ψ.primitiveCharacter (n : ZMod ψ.conductor)) =
      if (n : ZMod q) = 0 then kingsGaussCoefficient a 1
        else kingsFieldPhase a (n : ZMod q) := by
  classical
  have hp : q.Prime := Fact.out
  by_cases hn : (n : ZMod q) = 0
  · have hdiv : q ∣ n := (ZMod.natCast_eq_zero_iff n q).mp hn
    rw [if_pos hn]
    calc
      _ = ∑ ψ : DirichletCharacter ℂ q,
          if ψ = 1 then kingsGaussCoefficient a 1 else 0 := by
        apply Finset.sum_congr rfl
        intro ψ _
        by_cases h : ψ = 1
        · subst ψ
          rw [if_pos rfl, primitive_principal_eval_nat, mul_one]
        · rw [if_neg h, prime_primitive_nonprincipal_eval_zero hp ψ h n hdiv,
            mul_zero]
      _ = _ := by simp
  · have hdiv : ¬ q ∣ n := fun h => hn ((ZMod.natCast_eq_zero_iff n q).mpr h)
    have hcop : n.Coprime q := (hp.coprime_iff_not_dvd.mpr hdiv).symm
    simp_rw [primitive_eval_nat_of_coprime _ n hcop]
    simp only [kingsGauss_inversion, if_neg hn]

def primitiveGaussAggregate {L q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) : ℂ :=
  ∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
    kingsGaussCoefficient a ψ *
      (kingsJoinedCharacter η ψ).primitiveCharacter
        (n : ZMod (kingsJoinedCharacter η ψ).conductor)

theorem primitiveGaussAggregate_eq {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (hc : L.Coprime q) (a : ZMod q) (n : ℕ) :
    primitiveGaussAggregate (L := L) a n =
      (∑ η : DirichletCharacter ℂ L,
        η.primitiveCharacter (n : ZMod η.conductor)) *
      (if (n : ZMod q) = 0 then kingsGaussCoefficient a 1
        else kingsFieldPhase a (n : ZMod q)) := by
  classical
  unfold primitiveGaussAggregate
  calc
    _ = ∑ η : DirichletCharacter ℂ L,
        η.primitiveCharacter (n : ZMod η.conductor) *
        (∑ ψ : DirichletCharacter ℂ q, kingsGaussCoefficient a ψ *
          ψ.primitiveCharacter (n : ZMod ψ.conductor)) := by
      apply Finset.sum_congr rfl
      intro η _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      rw [kingsJoined_primitive_eval_nat η ψ hc n]
      ring
    _ = _ := by rw [← Finset.sum_mul, primitiveGauss_inversion_nat]

theorem primitiveGaussAggregate_norm_le_totient {L q : ℕ}
    [NeZero L] [NeZero q] [Fact q.Prime]
    (hc : L.Coprime q) (a : ZMod q) (n : ℕ) :
    ‖primitiveGaussAggregate (L := L) a n‖ ≤ (L.totient : ℝ) := by
  classical
  have hcard : Fintype.card (DirichletCharacter ℂ L) = L.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ L
  have hη : ‖∑ η : DirichletCharacter ℂ L,
      η.primitiveCharacter (n : ZMod η.conductor)‖ ≤ (L.totient : ℝ) := by
    calc
      _ ≤ ∑ η : DirichletCharacter ℂ L,
          ‖η.primitiveCharacter (n : ZMod η.conductor)‖ := norm_sum_le _ _
      _ ≤ ∑ _η : DirichletCharacter ℂ L, (1 : ℝ) :=
        Finset.sum_le_sum fun η _ => η.primitiveCharacter.norm_le_one _
      _ = _ := by simp [hcard]
  have hψ : ‖if (n : ZMod q) = 0 then kingsGaussCoefficient a 1
        else kingsFieldPhase a (n : ZMod q)‖ ≤ 1 := by
    split_ifs
    · exact kingsGaussCoefficient_norm_le_one a 1
    · rw [kingsFieldPhase_norm_one]
  rw [primitiveGaussAggregate_eq hc, norm_mul]
  simpa only [mul_one] using
    mul_le_mul hη hψ (norm_nonneg _) (Nat.cast_nonneg L.totient)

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
