/- Modified for KTheta6N. Local import names are scoped to this package. See NOTICE.md. -/
import KTheta6N.Spine.KTHETA_WEIGHT5_REPRODUCIBLE_CLOSURE
import KTheta6N.Spine.Apery_Positivity

/- Portions of the interpolation and strict Gram arguments below adapt
mo271/Zeta5, Apery/PartialFractions.lean and Apery/Positivity.lean,
commit 7fe736760f4b96bfdb4334b68e3b3124ecbe10b0, Apache-2.0.
The retained poles, numerator, residue, scale and size are those of FIX9. -/
open Polynomial MeasureTheory Set Finset
open scoped Matrix BigOperators
noncomputable section
namespace KTheta.Positive

theorem xi_eq : KTheta.xi = Apery.zeta5 := by
  simp only [KTheta.xi, Apery.riemannZeta_five, Complex.ofReal_re]

theorem moment_eq (e : ℕ) : Family.moment e = Apery.μmono e := by
  unfold Family.moment Apery.μmono
  push_cast
  ring

theorem polyMoment_eq (Q : ℚ[X]) : Family.polyMoment Q = Apery.μpoly Q := by
  simp only [Family.polyMoment, Apery.μpoly, moment_eq]

private def numerator (n k : ℕ) : ℚ[X] := Family.D n ^ 4 * X ^ k
private def atom (n k a : ℕ) : ℚ := Family.residue n a * Family.node a ^ k

private theorem node_injective : Function.Injective Family.node := by
  intro a b hab
  have hs : (a : ℚ)^2 = (b : ℚ)^2 := by simpa [Family.node] using hab
  have hh : a ^ 2 = b ^ 2 := by exact_mod_cast hs
  exact Nat.pow_left_injective two_ne_zero hh

private theorem monic_T (n : ℕ) : (Family.T n).Monic := by
  unfold Family.T
  exact monic_prod_of_monic _ _ fun j _ => monic_X_add_C _

private theorem natDegree_T (n : ℕ) : (Family.T n).natDegree = (Family.poles n).card := by
  unfold Family.T
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]

private theorem T_zero {n a : ℕ} (ha : a ∈ Family.poles n) :
    (Family.T n).eval (Family.node a) = 0 := by
  rw [Family.T, eval_prod]
  apply Finset.prod_eq_zero ha
  simp [Family.node]

private theorem atom_mul (n k a : ℕ) :
    atom n k a * (∏ b ∈ (Family.poles n).erase a, (Family.node a - Family.node b)) =
      (numerator n k).eval (Family.node a) := by
  have hu : (∏ b ∈ (Family.poles n).erase a, (Family.node a - Family.node b)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hb).1 (node_injective h).symm)
  simp only [atom, Family.residue, numerator, eval_mul, eval_pow, eval_X]
  field_simp [hu] <;> ring

private theorem remainder_eq (n k : ℕ) :
    numerator n k %ₘ Family.T n =
      ∑ j ∈ Family.poles n, C (atom n k j) *
        ∏ i ∈ (Family.poles n).erase j, (X + C ((i : ℚ)^2)) := by
  classical
  let s := (Family.poles n).image Family.node
  have hcard : s.card = (Family.poles n).card :=
    Finset.card_image_of_injOn node_injective.injOn
  have hterm : ∀ j ∈ Family.poles n,
      (C (atom n k j) * ∏ i ∈ (Family.poles n).erase j, (X + C ((i : ℚ)^2))).degree <
        ((Family.poles n).card : WithBot ℕ) := by
    intro j hj
    have hpos := Finset.card_pos.mpr ⟨j, hj⟩
    have hprod : (∏ i ∈ (Family.poles n).erase j, (X + C ((i : ℚ)^2))).natDegree =
        (Family.poles n).card - 1 := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
      simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hj]
    calc
      _ ≤ (C (atom n k j)).degree +
          (∏ i ∈ (Family.poles n).erase j, (X + C ((i : ℚ)^2))).degree :=
        degree_mul_le _ _
      _ ≤ 0 + (((Family.poles n).card - 1 : ℕ) : WithBot ℕ) := by
        gcongr
        · exact degree_C_le
        · rw [← hprod]; exact degree_le_natDegree
      _ < _ := by
        rw [zero_add]
        exact_mod_cast (show (Family.poles n).card - 1 < (Family.poles n).card by omega)
  refine eq_of_degree_sub_lt_of_eval_finset_eq s ?_ ?_
  · rw [hcard]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · have h := degree_modByMonic_lt (numerator n k) (monic_T n)
      rwa [degree_eq_natDegree (monic_T n).ne_zero, natDegree_T] at h
    · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr hterm
  · intro z hz
    change z ∈ (Family.poles n).image Family.node at hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have hL : (numerator n k %ₘ Family.T n).eval (Family.node a) =
        (numerator n k).eval (Family.node a) := by
      conv_rhs => rw [← modByMonic_add_div (numerator n k) (Family.T n)]
      rw [eval_add, eval_mul, T_zero ha, zero_mul, add_zero]
    rw [hL, eval_finsetSum, Finset.sum_eq_single a]
    · rw [eval_mul, eval_C, eval_prod]
      simpa only [eval_add, eval_X, eval_C, Family.node, sub_neg_eq_add] using
        (atom_mul n k a).symm
    · intro b _ hba
      rw [eval_mul, eval_prod]
      apply mul_eq_zero_of_right
      refine Finset.prod_eq_zero (i := a) (Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩) ?_
      simp [Family.node]
    · intro h; exact absurd ha h

private theorem index_pos {n j : ℕ} (hj : j ∈ Family.poles n) : 0 < (j : ℝ) := by
  have hh : n+1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact_mod_cast (show 0 < j by omega)

private theorem aeval_T_pos (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < aeval t (Family.T n) := by
  simp only [Family.T, map_prod, map_add, aeval_X, aeval_C, eq_ratCast,
    Rat.cast_pow, Rat.cast_natCast]
  exact Finset.prod_pos fun j hj => add_pos_of_nonneg_of_pos ht (sq_pos_of_pos (index_pos hj))

private theorem decompose (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    aeval t (numerator n k) / aeval t (Family.T n) =
      aeval t (Family.quotient n k) +
        ∑ j ∈ Family.poles n, (atom n k j : ℝ) / (t+(j : ℝ)^2) := by
  have hD := aeval_T_pos n ht
  have hs : aeval t (numerator n k) = aeval t (numerator n k %ₘ Family.T n) +
      aeval t (Family.T n) * aeval t (Family.quotient n k) := by
    change aeval t (numerator n k) = aeval t (numerator n k %ₘ Family.T n) +
      aeval t (Family.T n) * aeval t (numerator n k /ₘ Family.T n)
    conv_lhs => rw [← modByMonic_add_div (numerator n k) (Family.T n)]
    rw [map_add, map_mul]
  rw [hs, add_div, mul_div_cancel_left₀ _ hD.ne', add_comm]
  congr 1
  rw [remainder_eq, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul, aeval_C, map_prod]
  simp only [map_add, aeval_X, aeval_C, eq_ratCast, Rat.cast_pow, Rat.cast_natCast]
  have hj2 : 0 < t+(j:ℝ)^2 := add_pos_of_nonneg_of_pos ht (sq_pos_of_pos (index_pos hj))
  have hDt : aeval t (Family.T n) =
      (t+(j:ℝ)^2) * ∏ i ∈ (Family.poles n).erase j, (t+(i:ℝ)^2) := by
    simp only [Family.T, map_prod, map_add, aeval_X, aeval_C, eq_ratCast,
      Rat.cast_pow, Rat.cast_natCast]
    rw [← Finset.mul_prod_erase _ _ hj]
  rw [hDt]
  have hprod : 0 < ∏ i ∈ (Family.poles n).erase j, (t+(i:ℝ)^2) :=
    Finset.prod_pos fun i hi => add_pos_of_nonneg_of_pos ht
      (sq_pos_of_pos (index_pos (Finset.mem_of_mem_erase hi)))
  field_simp

private theorem poly_integral (Q : ℚ[X]) :
    IntegrableOn (fun y : ℝ => aeval (y^2) Q * Apery.w y) (Set.Ioi 0) ∧
    (Family.polyMoment Q : ℝ) = ∫ y in Set.Ioi 0, aeval (y^2) Q * Apery.w y := by
  have hfun : Apery.integrand 0 Q = fun y : ℝ => aeval (y^2) Q * Apery.w y := by
    funext y
    simp [Apery.integrand, Apery.D]
  have h := Apery.moment_rep 0 Q
  rw [hfun] at h
  simpa [Apery.D, Apery.μX, polyMoment_eq, eq_ratCast] using h

private theorem pole_integral {n j : ℕ} (hj : j ∈ Family.poles n) :
    ∫ y in Set.Ioi 0, Apery.w y / (y^2+(j:ℝ)^2) =
      (Family.poleConst j : ℝ) + KTheta.xi * (j:ℝ)^4 := by
  have hj' : 1 ≤ j := by
    have := (Finset.mem_Icc.mp hj).1
    omega
  rw [Apery.pole_moment j hj', xi_eq]
  change (j:ℝ)^4 * (Apery.zeta5 - (Family.harmonic5 j : ℝ)) - 1/4 + 1/(2*(j:ℝ)) = _
  unfold Family.poleConst
  push_cast
  ring

def integrand (n k : ℕ) (y : ℝ) : ℝ :=
  aeval (y^2) (numerator n k) / aeval (y^2) (Family.T n) * Apery.w y

theorem compact_moment (n k : ℕ) :
    IntegrableOn (integrand n k) (Set.Ioi 0) ∧
    (Family.constMoment n k : ℝ) + KTheta.xi * (Family.slopeMoment n k : ℝ) =
      ∫ y in Set.Ioi 0, integrand n k y := by
  let Q := Family.quotient n k
  let u := fun y : ℝ => aeval (y^2) Q * Apery.w y
  let v := fun (j : ℕ) (y : ℝ) => (atom n k j : ℝ) * (Apery.w y / (y^2+(j:ℝ)^2))
  have hQ := poly_integral Q
  have hv : ∀ j ∈ Family.poles n, IntegrableOn (v j) (Set.Ioi 0) := by
    intro j hj
    have hnj : n+1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact (Apery.integrableOn_pole j (by omega)).const_mul _
  have hu : IntegrableOn u (Set.Ioi 0) := hQ.1
  have hvs : IntegrableOn (fun y => ∑ j ∈ Family.poles n, v j y) (Set.Ioi 0) :=
    integrable_finsetSum (Family.poles n) hv
  have hsum := hu.add hvs
  have heq : EqOn (fun y => u y + ∑ j ∈ Family.poles n, v j y) (integrand n k)
      (Set.Ioi 0) := by
    intro y _
    simp only [u, v, Q, integrand, decompose n k (sq_nonneg y), add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨hsum.congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq]
  rw [integral_add hu hvs, integral_finsetSum (Family.poles n) hv]
  change _ = (∫ y in Set.Ioi 0, aeval (y^2) Q * Apery.w y) + _
  rw [← hQ.2]
  simp only [Family.constMoment, Family.slopeMoment, Q, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, v, integral_const_mul, Finset.mul_sum,
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [pole_integral hj]
  unfold atom
  push_cast
  ring

def density (n : ℕ) (y : ℝ) : ℝ :=
  aeval (y^2) (Family.D n)^4 / aeval (y^2) (Family.T n) * Apery.w y

theorem density_pos (n : ℕ) {y : ℝ} (hy : 0 < y) : 0 < density n y := by
  have h1 : 0 < aeval (y^2) (Family.D n) := Apery.aeval_D_pos n (sq_nonneg y)
  exact mul_pos (div_pos (pow_pos h1 _) (aeval_T_pos n (sq_nonneg y))) (Apery.w_pos hy)

theorem integrand_eq (n i j : ℕ) (y : ℝ) :
    integrand n (i+j) y = (y^2)^i * (y^2)^j * density n y := by
  simp only [integrand, density, numerator, map_mul, map_pow, aeval_X]
  rw [pow_add]
  ring

theorem evaluated_entry (n : ℕ) (i j : Fin (6*n)) :
    Gram.evaluated n KTheta.xi i j = ∫ y in Set.Ioi 0, integrand n (i.val+j.val) y := by
  change (X * C (Family.slopeMoment n (i.val+j.val)) +
    C (Family.constMoment n (i.val+j.val))).eval₂ (algebraMap ℚ ℝ) KTheta.xi = _
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C]
  change KTheta.xi * (Family.slopeMoment n (i.val+j.val) : ℝ) +
    (Family.constMoment n (i.val+j.val) : ℝ) = _
  exact (add_comm _ _).trans (compact_moment n (i.val+j.val)).2

theorem rawValue_zero : KTheta.rawValue 0 = 1 := by
  simp [KTheta.rawValue, Gram.F_zero_index]

theorem rawValue_pos (n : ℕ) : 0 < KTheta.rawValue n := by
  apply Gram.F_pos_of_quadratic
  intro x hx
  have hint : ∀ i j : Fin (6 * n),
      IntegrableOn (integrand n ((i:ℕ)+(j:ℕ))) (Ioi 0) :=
    fun i j => (compact_moment n ((i:ℕ)+(j:ℕ))).1
  set f : Fin (6 * n) → Fin (6 * n) → ℝ → ℝ := fun i j y =>
    x i * x j * integrand n ((i : ℕ) + (j : ℕ)) y with hf
  have hfint : ∀ i j, IntegrableOn (f i j) (Ioi 0) := fun i j => (hint i j).const_mul _
  have hpt : ∀ y, ∑ i, ∑ j, f i j y = (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * density n y := by
    intro y
    simp only [hf, integrand_eq]
    rw [sq (∑ i, x i * (y ^ 2) ^ (i : ℕ)), Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hq : star x ⬝ᵥ ((Gram.evaluated n KTheta.xi) *ᵥ x) = ∫ y in Ioi 0, (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * density n y := by
    have h1 : star x ⬝ᵥ ((Gram.evaluated n KTheta.xi) *ᵥ x) = ∑ i, ∑ j, ∫ y in Set.Ioi 0, f i j y := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, evaluated_entry, hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]; ring
    rw [h1]
    have h2 : ∀ i, ∑ j, ∫ y in Set.Ioi 0, f i j y = ∫ y in Set.Ioi 0, ∑ j, f i j y :=
      fun i => (integral_finsetSum _ (fun j _ => hfint i j)).symm
    simp_rw [h2]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hfint i j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => hpt y)
  rw [hq]
  have hsq : IntegrableOn (fun y => (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * density n y) (Ioi 0) := by
    have : (fun y => (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * density n y) = fun y => ∑ i, ∑ j, f i j y :=
      funext fun y => (hpt y).symm
    rw [this]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hfint i j
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun y => (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * density n y := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    exact mul_nonneg (sq_nonneg _) (density_pos n hy).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hsq]
  set q : ℝ[X] := ∑ i : Fin (6 * n), C (x i) * X ^ (i : ℕ) with hqdef
  have hqeval : ∀ y : ℝ, q.eval (y ^ 2) = ∑ i, x i * (y ^ 2) ^ (i : ℕ) := by
    intro y; simp [hqdef, eval_finsetSum]
  have hq0 : q ≠ 0 := by
    intro h0
    apply hx
    funext i
    have hc : q.coeff (i : ℕ) = x i := by
      simp only [hqdef, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← hc, h0, coeff_zero]; rfl
  have hroots : Set.Finite {t : ℝ | IsRoot q t} := Polynomial.finite_setOfPred_isRoot hq0
  have hB : Set.Finite {y : ℝ | IsRoot q (y ^ 2)} := by
    refine (hroots.image Real.sqrt |>.union (hroots.image fun t => -Real.sqrt t)).subset ?_
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    rcases le_or_gt 0 y with h | h
    · exact Or.inl ⟨y ^ 2, hy, Real.sqrt_sq h⟩
    · exact Or.inr ⟨y ^ 2, hy, by
        show -Real.sqrt (y ^ 2) = y
        rw [Real.sqrt_sq_eq_abs, abs_of_neg h, neg_neg]⟩
  have hsub : Set.Ioi 0 \ {y : ℝ | IsRoot q (y ^ 2)} ⊆
      Function.support (fun y => (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * density n y) ∩ Set.Ioi 0 := by
    intro y hy
    obtain ⟨hy0, hyB⟩ := hy
    refine ⟨?_, hy0⟩
    simp only [Function.mem_support]
    have hqy : q.eval (y ^ 2) ≠ 0 := fun h => hyB h
    rw [hqeval] at hqy
    exact mul_ne_zero (pow_ne_zero _ hqy) (density_pos n hy0).ne'
  calc (0 : ENNReal) < ⊤ := ENNReal.zero_lt_top
    _ = volume (Set.Ioi (0 : ℝ) \ {y : ℝ | IsRoot q (y ^ 2)}) := by
      rw [measure_sdiff_null (hB.measure_zero volume), Real.volume_Ioi]
    _ ≤ _ := measure_mono hsub
theorem eventual_rawValue_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < KTheta.rawValue n :=
  Filter.Eventually.of_forall rawValue_pos

end KTheta.Positive
end
