import ZETA7_GDMRH_CONDITIONAL.Spine.CenteredComparison
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Group

/-!
BX-04: finite conductor arithmetic and uniform primitive Gauss aggregation.
The earlier real Euler-block estimates remain in CharacterCorrections,
which imports this core and preserves its original public import surface.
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
    have hcancel : (χ * θ) * χ⁻¹ = θ := by
      calc
        (χ * θ) * χ⁻¹ = (θ * χ) * χ⁻¹ := by rw [mul_comm χ θ]
        _ = θ := by simp [mul_assoc]
    rw [hcancel, DirichletCharacter.conductor_inv] at hr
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
  simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast (R := ZMod d) hd] using
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ hd (ZMod.unitOfCoprime n hn)

theorem primitive_eval_nat_of_coprime {m : ℕ}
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
  have hcast : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have hc : ‖(q : ℂ) - 1‖ = ((q - 1 : ℕ) : ℝ) := by
    rw [← hcast, Complex.norm_natCast]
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
    · have hp1 : ψ = 1 ↔ ψ.conductor = 1 :=
        DirichletCharacter.eq_one_iff_conductor_eq_one
      exact (hψ (hp1.mpr h)).elim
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
    · exact (kingsFieldPhase_norm_one a (n : ZMod q)).le
  rw [primitiveGaussAggregate_eq hc, norm_mul]
  simpa only [mul_one] using
    mul_le_mul hη hψ (norm_nonneg _) (Nat.cast_nonneg L.totient)

end Zeta7GDMRH
