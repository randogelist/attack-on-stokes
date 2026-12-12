import ZETA7_GDMRH_CONDITIONAL.Spine.PrimitiveCharacterCore
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
BX-06: the exact full-complex correction from the primitive Mangoldt
aggregate to the prime-only KINGS series. The nonprime majorant is
summable for every real delta > 1/2. The exceptional primes are retained.
No derivative of an imprimitive Euler product is needed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Finset
open scoped BigOperators Topology

namespace Zeta7GDMRH
open LanglandsAssembly.AHVRPNTSharpCutoff

def cpMangoldtWeight (n : ℕ) (δ : ℝ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ δ

theorem cpMangoldtWeight_nonneg (n : ℕ) (δ : ℝ) :
    0 ≤ cpMangoldtWeight n δ :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) δ)

theorem cpMangoldtWeight_summable (δ : ℝ) (hδ : 1 < δ) :
    Summable (fun n : ℕ => cpMangoldtWeight n δ) := by
  have hb : LSeriesSummable
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (δ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt
      (show 1 < (δ : ℂ).re by simpa using hδ)
  change Summable (LSeries.term
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (δ : ℂ)) at hb
  apply hb.norm.congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [cpMangoldtWeight]
  · rw [LSeries.norm_term_eq, if_neg hn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.ofReal_re,
      cpMangoldtWeight]

def cpNonprimeWeight (δ : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then 0 else cpMangoldtWeight n δ

theorem cpNonprimeWeight_nonneg (δ : ℝ) (n : ℕ) :
    0 ≤ cpNonprimeWeight δ n := by
  unfold cpNonprimeWeight
  split_ifs
  · exact le_rfl
  · exact cpMangoldtWeight_nonneg n δ

private theorem cp_primePower_weight (p : Nat.Primes) (k : ℕ) (δ : ℝ) :
    cpNonprimeWeight δ ((p : ℕ) ^ (k + 2)) =
      cpMangoldtWeight (p : ℕ) (2 * δ) * ((p : ℝ) ^ (-δ)) ^ k := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hnp : ¬ ((p : ℕ) ^ (k + 2)).Prime :=
    Nat.Prime.not_prime_pow' (by omega)
  have he : (((p : ℝ) ^ (k + 2)) : ℝ) ^ δ =
      ((p : ℝ) ^ δ) ^ (k + 2) := by
    calc
      _ = (p : ℝ) ^ (((k + 2 : ℕ) : ℝ) * δ) :=
        (Real.rpow_natCast_mul hp0.le (k + 2) δ).symm
      _ = (p : ℝ) ^ (δ * ((k + 2 : ℕ) : ℝ)) := by rw [mul_comm]
      _ = _ := Real.rpow_mul_natCast hp0.le δ (k + 2)
  have he2 : (p : ℝ) ^ (2 * δ) = ((p : ℝ) ^ δ) ^ 2 := by
    rw [mul_comm (2 : ℝ) δ]
    simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hp0.le δ 2
  rw [cpNonprimeWeight, if_neg hnp, cpMangoldtWeight, cpMangoldtWeight,
    ArithmeticFunction.vonMangoldt_apply_pow (show k + 2 ≠ 0 by omega),
    ArithmeticFunction.vonMangoldt_apply_prime p.prop, Nat.cast_pow, he, he2,
    Real.rpow_neg hp0.le]
  have hne : (p : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hp0 δ).ne'
  rw [pow_add, inv_pow]
  field_simp [hne, pow_ne_zero k hne] <;> ring

set_option maxHeartbeats 1500000 in
/-- The nonprime Mangoldt majorant on the full half-plane, extending
Mathlib's residueClass nonprime summability argument at exponent 1.
The prime-power equivalence and zero first layer are exact. -/
theorem cpNonprimeWeight_summable (δ : ℝ) (hδ : 1 / 2 < δ) :
    Summable (cpNonprimeWeight δ) := by
  let r : ℝ := (2 : ℝ) ^ (-δ)
  have hdpos : 0 < δ := by linarith
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := by
    dsimp [r]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hbase : Summable (fun p : Nat.Primes =>
      cpMangoldtWeight (p : ℕ) (2 * δ)) :=
    (cpMangoldtWeight_summable (2 * δ) (by linarith)).subtype _
  have hg : Summable (fun k : ℕ => r ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  have hm : Summable (fun pk : Nat.Primes × ℕ =>
      cpMangoldtWeight (pk.1 : ℕ) (2 * δ) * r ^ pk.2) := by
    refine (summable_prod_of_nonneg
      (f := fun pk : Nat.Primes × ℕ =>
        cpMangoldtWeight (pk.1 : ℕ) (2 * δ) * r ^ pk.2)
      (fun pk => mul_nonneg (cpMangoldtWeight_nonneg (pk.1 : ℕ) (2 * δ))
        (pow_nonneg hr0 pk.2))).mpr ⟨?_, ?_⟩
    · intro p
      exact hg.mul_left (cpMangoldtWeight (p : ℕ) (2 * δ))
    · change Summable (fun p : Nat.Primes =>
        ∑' k : ℕ, cpMangoldtWeight (p : ℕ) (2 * δ) * r ^ k)
      simp_rw [tsum_mul_left]
      exact hbase.mul_right (∑' k : ℕ, r ^ k)
  have hshift : Summable (fun pk : Nat.Primes × ℕ =>
      cpNonprimeWeight δ ((pk.1 : ℕ) ^ (pk.2 + 2))) := by
    apply hm.of_nonneg_of_le (fun pk => cpNonprimeWeight_nonneg δ _)
    intro pk
    rw [cp_primePower_weight]
    apply mul_le_mul_of_nonneg_left _ (cpMangoldtWeight_nonneg _ _)
    have hp2 : (2 : ℝ) ≤ pk.1 := by exact_mod_cast pk.1.prop.two_le
    exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2)
        hp2 (by linarith : -δ ≤ 0)) _
  let F' : Nat.Primes × ℕ → ℝ :=
    fun pk => cpNonprimeWeight δ ((pk.1 : ℕ) ^ (pk.2 + 1))
  have hF0 (p : Nat.Primes) : F' (p, 0) = 0 := by
    simp [F', cpNonprimeWeight, p.prop]
  have hF1 : (fun pk : Nat.Primes × ℕ =>
      cpNonprimeWeight δ ((pk.1 : ℕ) ^ (pk.2 + 2))) =
      F' ∘ Prod.map _root_.id (· + 1) := by
    funext pk
    rfl
  have hshift' : Summable (F' ∘ Prod.map _root_.id (· + 1)) := by
    rw [← hF1]
    exact hshift
  have hF : Summable F' := by
    refine (Function.Injective.summable_iff ?_ fun u hu => ?_).mp hshift'
    · exact Function.Injective.prodMap (fun ⦃a b⦄ h => h) (add_left_injective 1)
    · simp only [Set.range_prodMap, Set.range_id, Set.mem_prod, Set.mem_univ,
        Set.mem_range, Nat.exists_add_one_eq, true_and, not_lt, nonpos_iff_eq_zero] at hu
      rw [← hF0 u.1, ← hu]
  have hsub : Summable (fun n : {n : ℕ // IsPrimePow n} =>
      cpNonprimeWeight δ n.val) := by
    have he : (fun n : {n : ℕ // IsPrimePow n} => cpNonprimeWeight δ n.val) =
        F' ∘ ⇑Nat.Primes.prodNatEquiv.symm := by
      refine (Equiv.eq_comp_symm Nat.Primes.prodNatEquiv _ F').mpr ?_
      funext pk
      rfl
    rw [he]
    exact (Nat.Primes.prodNatEquiv.symm.summable_iff (f := F')).mpr hF
  let S : Set ℕ := {n | IsPrimePow n}
  have hsub' : Summable ((cpNonprimeWeight δ) ∘ (Subtype.val : S → ℕ)) := hsub
  have hind : Summable (S.indicator (cpNonprimeWeight δ)) :=
    (summable_subtype_iff_indicator (s := S) (f := cpNonprimeWeight δ)).mp hsub'
  apply hind.congr
  intro n
  apply Set.indicator_apply_eq_self.mpr
  intro hn
  have hz : ArithmeticFunction.vonMangoldt n = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (show ¬ IsPrimePow n from hn)
  simp [cpNonprimeWeight, cpMangoldtWeight, hz]

def cpPrimeCoeff (L q : ℕ) (a : ℤ) (n : ℕ) : ℂ :=
  (L.totient : ℂ) * (progressionPrimeWeight L n : ℂ) *
    phaseAt 3 n ((a : ℝ) / (q : ℝ))

def cpPrimitiveCoeff {L q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) : ℂ :=
  primitiveGaussAggregate (L := L) a n * (ArithmeticFunction.vonMangoldt n : ℂ)

def cpPrimeSeries (L q : ℕ) (a : ℤ) (s : ℂ) : ℂ :=
  LSeries (cpPrimeCoeff L q a) s

def cpPrimitiveSeries {L q : ℕ} [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  LSeries (cpPrimitiveCoeff (L := L) a) s

def cpCorrectionCoeff (L q : ℕ) [NeZero q] (a : ℤ) : ℕ → ℂ :=
  cpPrimitiveCoeff (L := L) (a : ZMod q) - cpPrimeCoeff L q a

def cpCorrection (L q : ℕ) [NeZero q] (a : ℤ) (s : ℂ) : ℂ :=
  LSeries (cpCorrectionCoeff L q a) s

theorem cpPrimeCoeff_norm_le (L q : ℕ) (a : ℤ) (n : ℕ) :
    ‖cpPrimeCoeff L q a n‖ ≤ (L.totient : ℝ) * ArithmeticFunction.vonMangoldt n := by
  unfold cpPrimeCoeff
  rw [norm_mul, norm_mul, phaseAt_norm, mul_one, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (progressionPrimeWeight_nonneg L n)]
  exact mul_le_mul_of_nonneg_left (progressionPrimeWeight_le L n) (Nat.cast_nonneg _)

theorem cpPrimitiveCoeff_norm_le {L q : ℕ} [NeZero L] [NeZero q] [Fact q.Prime]
    (hc : L.Coprime q) (a : ZMod q) (n : ℕ) :
    ‖cpPrimitiveCoeff (L := L) a n‖ ≤ (L.totient : ℝ) * ArithmeticFunction.vonMangoldt n := by
  rw [cpPrimitiveCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_mul_of_nonneg_right
    (primitiveGaussAggregate_norm_le_totient hc a n)
    ArithmeticFunction.vonMangoldt_nonneg

/-- On a prime not dividing the joined level, the coefficients agree
exactly, including the actual rational phase and progression selector. -/
theorem cp_coeff_eq_of_prime_outside {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (hc : L.Coprime q) (a : ℤ) (n : ℕ)
    (hp : n.Prime) (hout : n ∉ (L * q).primeFactors) :
    cpPrimitiveCoeff (L := L) (a : ZMod q) n = cpPrimeCoeff L q a n := by
  have hn : n.Coprime (L * q) := by
    apply (hp.coprime_iff_not_dvd).mpr
    intro hd
    exact hout (hp.mem_primeFactors hd (Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne q)))
  have hnL : n.Coprime L := hn.of_dvd_right (dvd_mul_right L q)
  have hnq : n.Coprime q := hn.of_dvd_right (dvd_mul_left q L)
  have hq : (n : ZMod q) ≠ 0 := by
    intro hz
    have hprime : q.Prime := Fact.out
    exact (hprime.coprime_iff_not_dvd.mp hnq.symm)
      ((ZMod.natCast_eq_zero_iff n q).mp hz)
  have hsum : (∑ η : DirichletCharacter ℂ L,
      η.primitiveCharacter (n : ZMod η.conductor)) =
      if (n : ZMod L) = 1 then (L.totient : ℂ) else 0 := by
    calc
      _ = ∑ η : DirichletCharacter ℂ L, η (n : ZMod L) := by
        apply Finset.sum_congr rfl
        intro η _
        exact primitive_eval_nat_of_coprime η n hnL
      _ = _ := DirichletCharacter.sum_characters_eq ℂ _
  rw [cpPrimitiveCoeff, primitiveGaussAggregate_eq hc, hsum, if_neg hq,
    kingsFieldPhase_eq_phaseAt a n hp.pos, cpPrimeCoeff,
    progressionPrimeWeight_eq_conjunction]
  by_cases h : (n : ZMod L) = 1 <;> simp [hp, h] <;> ring

theorem cpCorrectionCoeff_norm_le {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (hc : L.Coprime q) (a : ℤ) (n : ℕ) :
    ‖cpCorrectionCoeff L q a n‖ ≤
      if n.Prime then
        if n ∈ (L * q).primeFactors then
          2 * (L.totient : ℝ) * ArithmeticFunction.vonMangoldt n else 0
      else (L.totient : ℝ) * ArithmeticFunction.vonMangoldt n := by
  classical
  by_cases hp : n.Prime
  · rw [if_pos hp]
    by_cases hm : n ∈ (L * q).primeFactors
    · rw [if_pos hm]
      change ‖cpPrimitiveCoeff (L := L) (a : ZMod q) n - cpPrimeCoeff L q a n‖ ≤ _
      exact (norm_sub_le _ _).trans (by
        linarith [cpPrimitiveCoeff_norm_le hc (a : ZMod q) n,
          cpPrimeCoeff_norm_le L q a n])
    · rw [if_neg hm]
      simp only [cpCorrectionCoeff, Pi.sub_apply, cp_coeff_eq_of_prime_outside hc a n hp hm,
        sub_self, norm_zero, le_refl]
  · rw [if_neg hp]
    have hz : cpPrimeCoeff L q a n = 0 := by
      simp [cpPrimeCoeff, progressionPrimeWeight, hp]
    simpa only [cpCorrectionCoeff, Pi.sub_apply, hz, sub_zero] using
      cpPrimitiveCoeff_norm_le hc (a : ZMod q) n

def cpCorrectionEnvelope (L q : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  (L.totient : ℝ) *
    (cpNonprimeWeight δ n + if n ∈ (L * q).primeFactors then 2 / δ else 0)

theorem cpCorrectionEnvelope_nonneg (L q : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) : 0 ≤ cpCorrectionEnvelope L q δ n := by
  unfold cpCorrectionEnvelope
  apply mul_nonneg (Nat.cast_nonneg _)
  apply add_nonneg (cpNonprimeWeight_nonneg δ n)
  split_ifs <;> positivity

theorem cpCorrectionEnvelope_summable (L q : ℕ) (δ : ℝ) (hδ : 1 / 2 < δ) :
    Summable (cpCorrectionEnvelope L q δ) := by
  have hf : Summable (fun n : ℕ =>
      if n ∈ (L * q).primeFactors then (2 / δ : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := (L * q).primeFactors)
      (fun n hn => if_neg hn)
  exact ((cpNonprimeWeight_summable δ hδ).add hf).mul_left _

private theorem cpMangoldtWeight_le_inv (n : ℕ) (hn : 0 < n)
    (δ : ℝ) (hδ : 0 < δ) : cpMangoldtWeight n δ ≤ 1 / δ := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn0 _
  unfold cpMangoldtWeight
  apply (div_le_div_iff₀ hpow hδ).mpr
  rw [one_mul]
  have hl := ArithmeticFunction.vonMangoldt_le_log (n := n)
  have hlog := Real.log_le_rpow_div hn0.le hδ
  have hm := (le_div_iff₀ hδ).mp hlog
  exact (mul_le_mul_of_nonneg_right hl hδ.le).trans hm

private theorem cp_term_norm_le_weight {c : ℕ → ℂ} {n : ℕ} (hn : 0 < n)
    {s : ℂ} {δ : ℝ} (hs : δ ≤ s.re) :
    ‖LSeries.term c s n‖ ≤ ‖c n‖ / (n : ℝ) ^ δ := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [LSeries.norm_term_eq, if_neg hn.ne']
  exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hn0 _)
    (Real.rpow_le_rpow_of_exponent_le hn1 hs)

theorem cpCorrectionTerm_norm_le {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (hc : L.Coprime q) (a : ℤ) (δ : ℝ) (hδ : 0 < δ)
    (s : ℂ) (hs : δ ≤ s.re) (n : ℕ) :
    ‖LSeries.term (cpCorrectionCoeff L q a) s n‖ ≤ cpCorrectionEnvelope L q δ n := by
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term_zero, norm_zero]
    exact cpCorrectionEnvelope_nonneg L q δ hδ 0
  · have hnpos := Nat.pos_of_ne_zero hn
    have hden : 0 ≤ (n : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg n) δ
    apply (cp_term_norm_le_weight hnpos hs).trans
    have hb := cpCorrectionCoeff_norm_le hc a n
    by_cases hp : n.Prime
    · rw [if_pos hp] at hb
      by_cases hm : n ∈ (L * q).primeFactors
      · rw [if_pos hm] at hb
        calc
          _ ≤ (2 * (L.totient : ℝ) * ArithmeticFunction.vonMangoldt n) /
                (n : ℝ) ^ δ := div_le_div_of_nonneg_right hb hden
          _ = (L.totient : ℝ) * (2 * cpMangoldtWeight n δ) := by
            unfold cpMangoldtWeight
            ring
          _ ≤ cpCorrectionEnvelope L q δ n := by
            unfold cpCorrectionEnvelope cpNonprimeWeight
            rw [if_pos hp, if_pos hm, zero_add]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            have hh := mul_le_mul_of_nonneg_left (cpMangoldtWeight_le_inv n hnpos δ hδ)
              (by norm_num : (0 : ℝ) ≤ 2)
            simpa only [mul_one_div] using hh
      · rw [if_neg hm] at hb
        have hzero : cpCorrectionCoeff L q a n = 0 :=
          norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
        rw [hzero, norm_zero, zero_div]
        exact cpCorrectionEnvelope_nonneg L q δ hδ n
    · rw [if_neg hp] at hb
      calc
        _ ≤ ((L.totient : ℝ) * ArithmeticFunction.vonMangoldt n) /
            (n : ℝ) ^ δ := div_le_div_of_nonneg_right hb hden
        _ = (L.totient : ℝ) * cpMangoldtWeight n δ := by unfold cpMangoldtWeight; ring
        _ ≤ cpCorrectionEnvelope L q δ n := by
          unfold cpCorrectionEnvelope cpNonprimeWeight
          rw [if_neg hp]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply le_add_of_nonneg_right
          split_ifs <;> positivity

private theorem cp_LSeries_term_entire (c : ℕ → ℂ) (n : ℕ) :
    Differentiable ℂ (fun s : ℂ => LSeries.term c s n) := by
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact differentiable_const _
  · have hz : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have he : (fun s : ℂ => LSeries.term c s n) =
        (fun s : ℂ => c n * (n : ℂ) ^ (-s)) := by
      funext s
      rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
    rw [he]
    exact (differentiable_id.neg.const_cpow (.inl hz)).const_mul _

theorem cpCorrection_differentiableOn {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (hc : L.Coprime q) (a : ℤ) :
    DifferentiableOn ℂ (cpCorrection L q a) rightDomain := by
  intro s hs
  have hs' : (1 / 2 : ℝ) < s.re := hs
  let δ : ℝ := (s.re + 1 / 2) / 2
  have hd : 1 / 2 < δ := by dsimp [δ]; linarith
  let U : Set ℂ := {z | δ < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : s ∈ U := by change δ < s.re; dsimp [δ]; linarith
  have hlocal : DifferentiableOn ℂ (cpCorrection L q a) U := by
    unfold cpCorrection LSeries
    apply Complex.differentiableOn_tsum_of_summable_norm
      (cpCorrectionEnvelope_summable L q δ hd)
    · intro n
      exact (cp_LSeries_term_entire (cpCorrectionCoeff L q a) n).differentiableOn
    · exact ho
    · intro n z hz
      exact cpCorrectionTerm_norm_le hc a δ (by linarith) z
        (le_of_lt (show δ < z.re from hz)) n
  exact (hlocal.differentiableAt (ho.mem_nhds hm)).differentiableWithinAt

def cpCorrectionBound (L : ℕ) (δ : ℝ) : ℝ :=
  (L.totient : ℝ) *
    ((∑' n, cpNonprimeWeight δ n) + ((L.primeFactors.card : ℝ) + 1) * (2 / δ))

theorem cpCorrectionBound_nonneg (L : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ cpCorrectionBound L δ := by
  unfold cpCorrectionBound
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (tsum_nonneg (cpNonprimeWeight_nonneg δ)) (by positivity))

theorem cpCorrection_norm_le {L q : ℕ} [NeZero L] [NeZero q] [Fact q.Prime]
    (hc : L.Coprime q) (a : ℤ) (δ : ℝ) (hδ : 1 / 2 < δ)
    (s : ℂ) (hs : δ ≤ s.re) :
    ‖cpCorrection L q a s‖ ≤ cpCorrectionBound L δ := by
  have hb := tsum_of_norm_bounded
    (cpCorrectionEnvelope_summable L q δ hδ).hasSum
    (cpCorrectionTerm_norm_le hc a δ (by linarith) s hs)
  have hf : Summable (fun n : ℕ =>
      if n ∈ (L * q).primeFactors then (2 / δ : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := (L * q).primeFactors)
      (fun n hn => if_neg hn)
  have he : (∑' n : ℕ, if n ∈ (L * q).primeFactors then (2 / δ : ℝ) else 0) =
      ((L * q).primeFactors.card : ℝ) * (2 / δ) := by
    rw [tsum_eq_sum (s := (L * q).primeFactors) (fun n hn => if_neg hn)]
    calc
      _ = ∑ n ∈ (L * q).primeFactors, (2 / δ : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact if_pos hn
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hp : q.Prime := Fact.out
  have hn : (L * q).primeFactors.card ≤ L.primeFactors.card + 1 := by
    rw [Nat.primeFactors_mul (NeZero.ne L) (NeZero.ne q), hp.primeFactors]
    simpa using Finset.card_union_le L.primeFactors ({q} : Finset ℕ)
  unfold cpCorrection LSeries
  apply hb.trans
  change (∑' n : ℕ, (L.totient : ℝ) *
      (cpNonprimeWeight δ n + if n ∈ (L * q).primeFactors then 2 / δ else 0)) ≤
      cpCorrectionBound L δ
  rw [tsum_mul_left, (cpNonprimeWeight_summable δ hδ).tsum_add hf,
    he, cpCorrectionBound]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

private theorem cp_LSeries_norm_bound {c : ℕ → ℂ} {M : ℝ}
    (_hM : 0 ≤ M) (hc : ∀ n : ℕ, ‖c n‖ ≤ M * ArithmeticFunction.vonMangoldt n)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable c s ∧ ‖LSeries c s‖ ≤ M * ∑' n, cpMangoldtWeight n s.re := by
  have hb := (cpMangoldtWeight_summable s.re hs).mul_left M
  have hp : ∀ n, ‖LSeries.term c s n‖ ≤ M * cpMangoldtWeight n s.re := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [cpMangoldtWeight]
    · rw [LSeries.norm_term_eq, if_neg hn, cpMangoldtWeight, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hc n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨hb.of_norm_bounded hp, ?_⟩
  unfold LSeries
  rw [← tsum_mul_left]
  exact tsum_of_norm_bounded hb.hasSum hp

theorem cpPrimitiveSeries_summable_bound {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (hc : L.Coprime q) (a : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (cpPrimitiveCoeff (L := L) a) s ∧
      ‖cpPrimitiveSeries (L := L) a s‖ ≤
        (L.totient : ℝ) * ∑' n, cpMangoldtWeight n s.re :=
  cp_LSeries_norm_bound (Nat.cast_nonneg _) (cpPrimitiveCoeff_norm_le hc a) hs

theorem cpPrimeSeries_summable (L q : ℕ) (a : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (cpPrimeCoeff L q a) s :=
  (cp_LSeries_norm_bound (Nat.cast_nonneg _) (cpPrimeCoeff_norm_le L q a) hs).1

theorem cpCorrection_eq_sub {L q : ℕ} [NeZero L] [NeZero q] [Fact q.Prime]
    (hc : L.Coprime q) (a : ℤ) {s : ℂ} (hs : 1 < s.re) :
    cpCorrection L q a s = cpPrimitiveSeries (L := L) (a : ZMod q) s -
      cpPrimeSeries L q a s := by
  unfold cpCorrection cpCorrectionCoeff cpPrimitiveSeries cpPrimeSeries
  exact LSeries_sub (cpPrimitiveSeries_summable_bound hc (a : ZMod q) hs).1
    (cpPrimeSeries_summable L q a hs)

theorem cpPrimeSeries_eq_rational (L q : ℕ) (a : ℤ) (σ : ℝ) :
    cpPrimeSeries L q a (σ : ℂ) =
      rationalPhasePrimeSeries 3 L ((a : ℝ) / (q : ℝ)) σ := by
  unfold cpPrimeSeries LSeries rationalPhasePrimeSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [primeTerm, progressionPrimeWeight]
  · have hpow : (((n : ℝ) ^ σ : ℝ) : ℂ) = (n : ℂ) ^ (σ : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [LSeries.term_of_ne_zero hn, cpPrimeCoeff, primeTerm, Complex.ofReal_div, hpow]
    ring

/-- Exact finite character aggregation of the ordinary primitive
Dirichlet logarithmic derivative, using actual LSeries linearity. -/
theorem cpPrimitiveSeries_eq_characterSum {L q : ℕ} [NeZero q]
    (a : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    cpPrimitiveSeries (L := L) a s =
      ∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
        kingsGaussCoefficient a ψ *
          LSeries (twistCoeff (kingsJoinedCharacter η ψ).primitiveCharacter) s := by
  classical
  let f (η : DirichletCharacter ℂ L) (ψ : DirichletCharacter ℂ q) : ℕ → ℂ :=
    kingsGaussCoefficient a ψ • twistCoeff (kingsJoinedCharacter η ψ).primitiveCharacter
  have hf (η : DirichletCharacter ℂ L) (ψ : DirichletCharacter ℂ q) :
      LSeriesSummable (f η ψ) s :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt
      (kingsJoinedCharacter η ψ).primitiveCharacter hs).smul _
  have he : cpPrimitiveCoeff (L := L) a = ∑ η, ∑ ψ, f η ψ := by
    funext n
    simp only [cpPrimitiveCoeff, primitiveGaussAggregate, Finset.sum_mul,
      Finset.sum_apply, f, Pi.smul_apply, smul_eq_mul, twistCoeff, mul_assoc]
  have hinner (η : DirichletCharacter ℂ L) :
      LSeriesSummable (∑ ψ : DirichletCharacter ℂ q, f η ψ) s :=
    LSeriesSummable.sum (fun ψ _ => hf η ψ)
  unfold cpPrimitiveSeries
  rw [he, LSeries_sum (fun η _ => hinner η)]
  apply Finset.sum_congr rfl
  intro η _
  rw [LSeries_sum (fun ψ _ => hf η ψ)]
  apply Finset.sum_congr rfl
  intro ψ _
  exact LSeries_smul (twistCoeff (kingsJoinedCharacter η ψ).primitiveCharacter)
    (kingsGaussCoefficient a ψ) s

end Zeta7GDMRH
