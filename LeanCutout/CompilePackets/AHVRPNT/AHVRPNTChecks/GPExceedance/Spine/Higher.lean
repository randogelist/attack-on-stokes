import AHVRPNTChecks.GPExceedance.Spine.Base

/-!
Removing all even exponents by the map n ↦ n² leaves a Dirichlet series
supported on powers p^j with j ≥ 3. A geometric majorant over p and j
proves absolute convergence throughout Re s > 1/3. The construction uses
the prime-power indexing from RHRed.Powers.tailSummable, with a different
support and variable half-plane.
-/

set_option autoImplicit false
noncomputable section
namespace AHVR.PrimeReconstruction.GPExceedance

open ArithmeticFunction LSeries
open scoped Classical

private def vmRow (n : ℕ) : ℂ := (vonMangoldt n : ℂ)
private def squares : Set ℕ := Set.range (fun n : ℕ => n ^ 2)
private def evenRow (n : ℕ) : ℂ := if n ∈ squares then vmRow n else 0
private def oddRow (n : ℕ) : ℂ :=
  if n.Prime ∨ n ∈ squares then 0 else vmRow n

private lemma prime_split : primeCoeff = vmRow - evenRow - oddRow := by
  funext n
  by_cases hp : n.Prime
  · have hn : n ∉ squares := by
      rintro ⟨m, rfl⟩
      exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hp
    simp [primeCoeff, evenRow, oddRow, hp, hn, vmRow, vonMangoldt_apply_prime hp]
  · by_cases hn : n ∈ squares <;>
      simp [primeCoeff, evenRow, oddRow, hp, hn]

theorem prime_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable primeCoeff s := by
  have hv : LSeriesSummable vmRow s := LSeriesSummable_vonMangoldt hs
  rw [LSeriesSummable, ← summable_norm_iff] at hv ⊢
  refine hv.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_term_le s ?_)
  by_cases hp : n.Prime
  · simp [primeCoeff, vmRow, hp, vonMangoldt_apply_prime hp]
  · simp [primeCoeff, hp]

private lemma even_sum {s : ℂ} (hs : 1 < (2*s).re) :
    LSeriesHasSum evenRow s (LSeries vmRow (2*s)) := by
  have hi : Function.Injective (fun n : ℕ => n ^ 2) := by
    intro x y he
    change x ^ 2 = y ^ 2 at he
    exact (Nat.pow_left_inj (by decide : (2 : ℕ) ≠ 0)).mp he
  have he : term evenRow s ∘ (fun n : ℕ => n ^ 2) = term vmRow (2*s) := by
    funext n
    have hn : n^2 ∈ squares := ⟨n, rfl⟩
    have hc : ((n : ℂ)^2)^s = (n : ℂ)^(2*s) := by
      simpa only [Nat.cast_two] using (Complex.natCast_cpow_natCast_mul n 2 s).symm
    by_cases hz : n = 0
    · simp [hz]
    simp only [Function.comp_apply, term_of_ne_zero hz, term_of_ne_zero (pow_ne_zero 2 hz),
      evenRow, if_pos hn, vmRow, vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0),
      Nat.cast_pow, hc]
  rw [LSeriesHasSum]
  refine (hi.hasSum_iff (fun n hn => ?_)).mp ?_
  · change n ∉ squares at hn
    simp [term, evenRow, hn]
  · rw [he]
    exact (LSeriesSummable_vonMangoldt hs).hasSum

private def upperPower (x : Nat.Primes × ℕ) : ℕ := x.1.val ^ (x.2 + 3)

private lemma upperPower_inj : Function.Injective upperPower := by
  intro x y h
  have he : Nat.Primes.prodNatEquiv (x.1, x.2 + 2) =
      Nat.Primes.prodNatEquiv (y.1, y.2 + 2) := Subtype.ext h
  have eq := Nat.Primes.prodNatEquiv.injective he
  have hp := congrArg Prod.fst eq
  change x.1 = y.1 at hp
  have hk := congrArg Prod.snd eq
  change x.2 + 2 = y.2 + 2 at hk
  exact Prod.ext hp (Nat.add_right_cancel hk)

private lemma oddRow_support (n : ℕ) (hn : n ∉ Set.range upperPower) : oddRow n = 0 := by
  unfold oddRow
  split
  · rfl
  · rename_i h
    have hx : ¬IsPrimePow n := by
      intro hp
      obtain ⟨⟨p, k⟩, he⟩ := Nat.Primes.prodNatEquiv.surjective ⟨n, hp⟩
      have eq : p.val ^ (k + 1) = n := congrArg Subtype.val he
      cases k with
      | zero => exact h (.inl (by simpa [← eq] using p.2))
      | succ k =>
        cases k with
        | zero => exact h (.inr ⟨p.val, eq⟩)
        | succ k => exact hn ⟨(p, k), eq⟩
    simp [vmRow, vonMangoldt_eq_zero_iff.mpr hx]

private lemma oddRow_bound (s : ℂ) (hs : 0 < s.re) (p : Nat.Primes) (k : ℕ) :
    ‖term oddRow s (upperPower (p,k))‖ ≤
      ‖term vmRow ((3*s.re : ℝ) : ℂ) p.val‖ * ((2 : ℝ)^s.re)⁻¹ ^ k := by
  have hp : (2 : ℝ) ≤ p.val := Nat.ofNat_le_cast.mpr p.2.two_le
  have hp0 : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.2.pos
  have hpow : ((p.val : ℝ) ^ (k + 3)) ^ s.re =
      (p.val : ℝ) ^ (3*s.re) * ((p.val : ℝ) ^ s.re) ^ k := by
    rw [← Real.rpow_natCast_mul hp0.le, ← Real.rpow_mul_natCast hp0.le,
      ← Real.rpow_add hp0, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
  have hle (n : ℕ) : ‖oddRow n‖ ≤ ‖vmRow n‖ := by
    unfold oddRow
    split <;> simp
  refine (norm_term_le s (hle (upperPower (p,k)))).trans ?_
  simp only [upperPower, norm_term_eq, if_neg p.2.ne_zero,
    if_neg (pow_ne_zero (k + 3) p.2.ne_zero), vmRow,
    vonMangoldt_apply_pow (show k + 3 ≠ 0 by omega), Nat.cast_pow,
    Complex.ofReal_re, hpow]
  rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp hs.le) k)

private lemma odd_summable {s : ℂ} (hs : 1/3 < s.re) : LSeriesSummable oddRow s := by
  have hs0 : 0 < s.re := by linarith
  have h3 : 1 < ((3*s.re : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have hp : Summable (fun p : Nat.Primes =>
      ‖term vmRow ((3*s.re : ℝ) : ℂ) p.val‖) :=
    (LSeriesSummable_vonMangoldt h3).norm.subtype Nat.Prime
  let q := ((2 : ℝ)^s.re)⁻¹
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q < 1 := (inv_lt_one₀ (by positivity : 0 < (2 : ℝ)^s.re)).mpr
    (Real.one_lt_rpow (by norm_num) hs0)
  have hg := summable_geometric_of_lt_one hq hq1
  rw [LSeriesSummable, ← summable_norm_iff]
  refine (upperPower_inj.summable_iff (fun n hn => ?_)).mp ?_
  · simp [term, oddRow_support n hn]
  · have hprod := hp.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun k => pow_nonneg hq k)
    refine hprod.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    rintro ⟨p, k⟩
    exact oddRow_bound s hs0 p k

private lemma vmRow_moment {s : ℂ} (hs : 1 < s.re) :
    LSeries vmRow s = primePowerMoment (1 : DirichletCharacter ℂ 1) 0 s :=
  (LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs).trans
    (GP4D.moment_zero_principal hs).symm

/-- Only the odd exponents at least three remain after removing M₀(2s)
and the primes from M₀(s). -/
theorem higher_powers : ∃ f : ℂ → ℂ, (∀ s : ℂ, 1/3 < s.re → AnalyticAt ℂ f s) ∧
    (∀ s : ℂ, 1 < s.re → LSeries primeCoeff s =
      primePowerMoment (1 : DirichletCharacter ℂ 1) 0 s -
      primePowerMoment (1 : DirichletCharacter ℂ 1) 0 (2*s) - f s) := by
  refine ⟨LSeries oddRow, ?_, ?_⟩
  · intro s hs
    have ha : abscissaOfAbsConv oddRow ≤ ((1/3 : ℝ) : EReal) :=
      abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
        (fun y hy => odd_summable (s := (y : ℂ)) hy)
    exact LSeries_analyticOnNhd oddRow s (ha.trans_lt (EReal.coe_lt_coe_iff.mpr hs))
  · intro s hs
    have hs2 : 1 < (2*s).re := by
      rw [two_mul, Complex.add_re]
      linarith
    have hv : LSeriesSummable vmRow s := LSeriesSummable_vonMangoldt hs
    have he := even_sum hs2
    have ho : LSeriesSummable oddRow s := odd_summable (by linarith)
    rw [prime_split, LSeries_sub (hv.sub he.LSeriesSummable) ho,
      LSeries_sub hv he.LSeriesSummable, he.LSeries_eq, vmRow_moment hs, vmRow_moment hs2]

end AHVR.PrimeReconstruction.GPExceedance
