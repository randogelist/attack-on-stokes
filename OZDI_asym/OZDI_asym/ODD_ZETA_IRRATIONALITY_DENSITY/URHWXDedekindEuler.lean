import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# WX-02. Prime-ideal factors of the trivial character

Work in the half-plane of absolute convergence throughout. Grouping by
norm recovers the ideal-counting series. Removing the multiples of each
prime in a finite set and then exhausting the primes gives the complex
Euler product. No represented Hecke family or zero law enters here.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02

open Filter NumberField IsDedekindDomain
open scoped Topology Classical

abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

private def counts (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

variable {K : Type} [Field K] [NumberField K] {s : ℂ}

/-- Nonvanishing of the residue gives summable points arbitrarily close
to one from the right, since a divergent L-series is totalized to zero. -/
private theorem counts_summable (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    LSeriesSummable (counts K) s := by
  have hr : (dedekindZeta_residue K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)
  obtain ⟨t, hne, _, hle⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne hr).and
    (Ioc_mem_nhdsGT hs)).exists
  have ht : LSeriesSummable (counts K) (t : ℂ) := by
    by_contra hn
    exact (right_ne_zero_of_mul hne) (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
  exact ht.of_re_le_re hle

def idealTerm (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (Ideal.absNorm I : ℂ) ^ (-s)

/-- The zero ideal contributes zero when Re s > 1. -/
theorem ideal_sum (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    HasSum (idealTerm (K := K) s) (dedekindZeta K s) := by
  have he (n : ℕ) (I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) :
      idealTerm s I.val = ((n : ℂ) ^ s)⁻¹ := by
    rw [idealTerm, I.property, Complex.cpow_neg]
  have hnorm : Summable (fun I : Ideal (𝓞 K) => ‖idealTerm s I‖) := by
    refine (summable_partition (s := fun n => {I : Ideal (𝓞 K) | Ideal.absNorm I = n})
      (fun I => norm_nonneg (idealTerm s I)) (by simp)).mpr ⟨?_, ?_⟩
    · intro n
      exact (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).summable
        (fun I => ‖idealTerm s I‖)
    · have h : Summable (LSeries.term (counts K) s) := counts_summable K hs
      refine h.norm.congr fun n => ?_
      change ‖LSeries.term (counts K) s n‖ =
        ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, ‖idealTerm s I.val‖
      rw [tsum_congr (fun I => congrArg (fun z : ℂ => ‖z‖) (he n I)), tsum_const,
        nsmul_eq_mul, LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs),
        div_eq_mul_inv, norm_mul, counts, Complex.norm_natCast]
  have h := hnorm.of_norm
  have hg : LSeriesHasSum (counts K) s (∑' I : Ideal (𝓞 K), idealTerm s I) := by
    refine (h.hasSum.tsum_fiberwise (fun I => Ideal.absNorm I)).congr_fun fun n => ?_
    change LSeries.term (counts K) s n =
      ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, idealTerm s I.val
    rw [tsum_congr (he n), tsum_const, nsmul_eq_mul,
      LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs), div_eq_mul_inv, counts]
  exact h.hasSum_iff.mpr hg.LSeries_eq.symm

/-- Polynomial in the local inverse norms for the omitted prime ideals. -/
def correction (Q : Finset (Place K)) (s : ℂ) : ℂ :=
  ∏ v ∈ Q, (1 - idealTerm s v.asIdeal)

private def sift (Q : Finset (Place K)) (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ v ∈ Q, ¬ v.asIdeal ∣ I then idealTerm s I else 0

private theorem sift_mul {Q : Finset (Place K)} {v : Place K} (hv : v ∉ Q)
    (s : ℂ) (I : Ideal (𝓞 K)) :
    sift Q s (v.asIdeal * I) = idealTerm s v.asIdeal * sift Q s I := by
  have ha : (∀ w ∈ Q, ¬ w.asIdeal ∣ v.asIdeal * I) ↔ (∀ w ∈ Q, ¬ w.asIdeal ∣ I) := by
    constructor
    · exact fun h w hw hd => h w hw (dvd_mul_of_dvd_right hd _)
    · intro h w hw
      refine w.prime.not_dvd_mul ?_ (h w hw)
      intro hd
      have he := HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq w.prime v.prime).mp hd)
      exact hv (he ▸ hw)
  simp only [sift, ha, idealTerm, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    mul_ite, mul_zero]

/-- For a new prime v, multiplication by v bijects the old summation
domain onto the terms removed in this step. -/
private theorem sift_sum (Q : Finset (Place K)) (hs : 1 < s.re) :
    HasSum (sift Q s) (correction Q s * dedekindZeta K s) := by
  induction Q using Finset.induction_on with
  | empty =>
    have he : sift (∅ : Finset (Place K)) s = idealTerm s := by
      funext I
      simp [sift]
    simpa [he, correction] using ideal_sum K hs
  | @insert v Q hv ih =>
    let hit := fun I : Ideal (𝓞 K) => if v.asIdeal ∣ I then sift Q s I else 0
    have hh : HasSum hit (idealTerm s v.asIdeal * (correction Q s * dedekindZeta K s)) := by
      have hout : ∀ I ∉ Set.range (v.asIdeal * ·), hit I = 0 := by
        intro I hI
        exact if_neg fun ⟨J, hJ⟩ => hI ⟨J, hJ.symm⟩
      apply ((mul_right_injective₀ v.prime.ne_zero).hasSum_iff hout).mp
      refine (ih.mul_left (idealTerm s v.asIdeal)).congr_fun fun I => ?_
      rw [Function.comp_apply, show hit (v.asIdeal * I) = sift Q s (v.asIdeal * I) from
        if_pos (dvd_mul_right _ _), sift_mul hv]
    have hc : correction (insert v Q) s = (1 - idealTerm s v.asIdeal) * correction Q s :=
      Finset.prod_insert hv
    rw [hc, mul_assoc, one_sub_mul]
    refine (ih.sub hh).congr_fun fun I => ?_
    by_cases h : v.asIdeal ∣ I <;> simp [hit, sift, h]

/-- Every proper ideal is eventually removed. The unit ideal contributes one. -/
private theorem sift_limit (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    Tendsto (fun Q : Finset (Place K) => correction Q s * dedekindZeta K s) atTop (𝓝 1) := by
  have hlim (I : Ideal (𝓞 K)) : Tendsto (fun Q : Finset (Place K) => sift Q s I) atTop
      (𝓝 (if I = 1 then (1 : ℂ) else 0)) := by
    by_cases hI : I = 1
    · subst I
      refine tendsto_atTop_of_eventually_const (i₀ := ∅) fun Q _ => ?_
      have ha : ∀ v ∈ Q, ¬ v.asIdeal ∣ (1 : Ideal (𝓞 K)) := fun v _ => v.prime.not_dvd_one
      rw [sift, if_pos ha]
      simp [idealTerm]
    · obtain ⟨v, hv⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists
        (RingOfIntegers.not_isField K) I).mp (by rwa [← Ideal.one_eq_top])
      refine tendsto_atTop_of_eventually_const (i₀ := {v}) fun Q hQ => ?_
      have hn : ¬ ∀ w ∈ Q, ¬ w.asIdeal ∣ I :=
        fun h => h v (hQ (Finset.mem_singleton_self v)) (Ideal.dvd_iff_le.mpr hv)
      simp only [sift, if_neg hn, if_neg hI]
  have ht := tendsto_tsum_of_dominated_convergence (f := fun Q I => sift Q s I)
    (g := fun I => if I = 1 then (1 : ℂ) else 0)
    (ideal_sum K hs).summable.norm hlim
    (Eventually.of_forall fun Q I => by unfold sift; split <;> simp)
  rw [tsum_ite_eq] at ht
  exact ht.congr fun Q => (sift_sum Q hs).tsum_eq

theorem zeta_ne_zero (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    dedekindZeta K s ≠ 0 := by
  obtain ⟨Q, hQ⟩ := ((sift_limit K hs).eventually_ne one_ne_zero).exists
  exact right_ne_zero_of_mul hQ

/-- Complex Euler product over all nonzero prime ideals of the represented field. -/
theorem full_euler (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    HasProd (fun v : Place K => (1 - idealTerm s v.asIdeal)⁻¹) (dedekindZeta K s) := by
  have ht := sift_limit K hs
  have hz := zeta_ne_zero K hs
  have h := (tendsto_const_nhds (x := dedekindZeta K s)).div ht one_ne_zero
  rw [div_one] at h
  refine h.congr fun T => ?_
  rw [Pi.div_apply, div_mul_eq_div_div_swap, div_self hz, one_div, Finset.prod_inv_distrib,
    correction]

private theorem norm_gt_one (v : Place K) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have h1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  omega

private theorem local_ne_zero (v : Place K) (hs : 0 < s.re) :
    1 - idealTerm s v.asIdeal ≠ 0 := by
  have h : ‖idealTerm s v.asIdeal‖ < 1 := by
    rw [idealTerm, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans (norm_gt_one v)),
      Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast norm_gt_one v) (neg_lt_zero.mpr hs)
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

theorem correction_ne_zero (Q : Finset (Place K)) (hs : 0 < s.re) :
    correction Q s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ => local_ne_zero v hs

theorem correction_entire (Q : Finset (Place K)) : Differentiable ℂ (correction Q) := by
  unfold correction
  refine Differentiable.fun_finsetProd ?_
  intro v _
  have hn : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (zero_lt_one.trans (norm_gt_one v)).ne'
  intro z
  exact (differentiableAt_const _).sub (differentiableAt_id.neg.const_cpow (Or.inl hn))

/-- At an omitted place the factor is one. The empty set is the primitive
trivial character, with all finite Euler factors retained. -/
def localFactor (Q : Finset (Place K)) (s : ℂ) (v : Place K) : ℂ :=
  if v ∈ Q then 1 else (1 - idealTerm s v.asIdeal)⁻¹

theorem trivial_euler (Q : Finset (Place K)) (hs : 1 < s.re) :
    HasProd (localFactor Q s) (dedekindZeta K s * correction Q s) := by
  have ht := (full_euler K hs).congr_cofinite₀ (s := Q) (g := localFactor Q s)
    (fun v _ => inv_ne_zero (local_ne_zero v (zero_lt_one.trans hs)))
    (fun v hv => (if_neg hv).symm)
  have hQ : ∏ v ∈ Q, localFactor Q s v = 1 :=
    Finset.prod_eq_one fun _ hv => if_pos hv
  rw [hQ, one_div, Finset.prod_inv_distrib, inv_inv] at ht
  exact ht

/-- A degree-one coefficient at each retained prime, independent of s. -/
def twistedFactor (Q : Finset (Place K)) (a : Place K → ℂ) (s : ℂ) (v : Place K) : ℂ :=
  if v ∈ Q then 1 else (1 - a v * idealTerm s v.asIdeal)⁻¹

/-- Attainment of the nonzero majorant forces equality at every place.
Compare finite products containing i, then pass to the limit. -/
private theorem norm_at_place {ι : Type} {f g : ι → ℂ} {x y : ℂ}
    (hf : HasProd f x) (hg : HasProd g y) (hle : ∀ i, ‖f i‖ ≤ ‖g i‖)
    (he : ‖x‖ = ‖y‖) (hy : y ≠ 0) (i : ι) : ‖f i‖ = ‖g i‖ := by
  classical
  have hf' : Tendsto (fun T : Finset ι => ∏ j ∈ T, ‖f j‖) atTop (𝓝 ‖x‖) := hf.norm
  have hg' : Tendsto (fun T : Finset ι => ∏ j ∈ T, ‖g j‖) atTop (𝓝 ‖y‖) := hg.norm
  have hb : ‖x‖ * ‖g i‖ ≤ ‖y‖ * ‖f i‖ := by
    refine le_of_tendsto_of_tendsto (hf'.mul_const _) (hg'.mul_const _) ?_
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with T hi
    have hm : i ∈ T := hi (Finset.mem_singleton_self _)
    rw [← Finset.mul_prod_erase T (fun j => ‖f j‖) hm,
        ← Finset.mul_prod_erase T (fun j => ‖g j‖) hm]
    have ht : (∏ j ∈ T.erase i, ‖f j‖) ≤ ∏ j ∈ T.erase i, ‖g j‖ :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hle j)
    calc
      _ = (‖f i‖ * ‖g i‖) * ∏ j ∈ T.erase i, ‖f j‖ := by ac_rfl
      _ ≤ (‖f i‖ * ‖g i‖) * ∏ j ∈ T.erase i, ‖g j‖ :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ac_rfl
  rw [he] at hb
  exact le_antisymm (hle i) ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr hy)).mp hb)

private theorem local_bound {z : ℂ} (hz : ‖z‖ ≤ 1) {r : ℝ} (hr : 0 < r) (ht : r < 1) :
    ‖(1 - z * (r : ℂ))⁻¹‖ ≤ ‖(1 - (r : ℂ))⁻¹‖ ∧
    (‖(1 - z * (r : ℂ))⁻¹‖ = ‖(1 - (r : ℂ))⁻¹‖ → z = 1) := by
  have h0 : ‖1 - (r : ℂ)‖ = 1 - r := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht)]
  have h1 : 1 - z.re * r ≤ ‖1 - z * (r : ℂ)‖ := by
    simpa using (1 - z * (r : ℂ)).re_le_norm
  have h2 : z.re * r ≤ 1 * r := mul_le_mul_of_nonneg_right (z.re_le_norm.trans hz) hr.le
  simp only [norm_inv, h0]
  refine ⟨inv_anti₀ (sub_pos.mpr ht) (by linarith), fun he => ?_⟩
  have he' := inv_injective he
  have h3 : z.re = 1 := mul_right_cancel₀ hr.ne' (by linarith)
  have h4 := z.sq_norm_sub_sq_re
  rw [h3] at h4
  apply Complex.ext
  · exact h3
  · rw [Complex.one_im]
    apply sq_eq_zero_iff.mp
    refine le_antisymm ?_ (sq_nonneg _)
    rw [← h4]
    exact sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg z) zero_le_one).mpr hz)

/-- The modulus at 2 suffices. No comparison at a strip zero is assumed. -/
theorem one_value {Q : Finset (Place K)} {a : Place K → ℂ} {x : ℂ}
    (ha : ∀ v ∉ Q, ‖a v‖ ≤ 1) (hp : HasProd (twistedFactor Q a 2) x)
    (he : ‖x‖ = ‖dedekindZeta K 2 * correction Q 2‖) :
    ∀ s : ℂ, twistedFactor Q a s = localFactor Q s := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hy := mul_ne_zero (zeta_ne_zero K hs) (correction_ne_zero Q (zero_lt_one.trans hs))
  have hb (v : Place K) : ‖twistedFactor Q a 2 v‖ ≤ ‖localFactor Q 2 v‖ ∧
      (‖twistedFactor Q a 2 v‖ = ‖localFactor Q 2 v‖ →
        ∀ s, twistedFactor Q a s v = localFactor Q s v) := by
    by_cases hv : v ∈ Q
    · simp [twistedFactor, localFactor, hv]
    have hn : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast norm_gt_one v
    have hr : 1 < (Ideal.absNorm v.asIdeal : ℝ) ^ 2 := one_lt_pow₀ hn (by decide)
    have ht : idealTerm 2 v.asIdeal = (↑(((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹) : ℂ) := by
      rw [idealTerm, Complex.cpow_neg, Complex.cpow_two, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_natCast]
    obtain ⟨hle, heq⟩ := local_bound (ha v hv) (inv_pos.mpr (zero_lt_one.trans hr))
      (inv_lt_one_of_one_lt₀ hr)
    simp only [twistedFactor, localFactor, if_neg hv, ht]
    exact ⟨hle, fun h s => by rw [heq h, one_mul]⟩
  have hm := norm_at_place hp (trivial_euler Q hs) (fun v => (hb v).1) he hy
  exact fun s => funext fun v => (hb v).2 (hm v) s

#print axioms ideal_sum
#print axioms zeta_ne_zero
#print axioms full_euler
#print axioms correction_entire
#print axioms correction_ne_zero
#print axioms trivial_euler
#print axioms one_value

end Secondgen.Admission.OddURH.WX02

end
