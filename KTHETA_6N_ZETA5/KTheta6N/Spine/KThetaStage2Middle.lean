import KTheta6N.Spine.KTHETA_WEIGHT5_REPRODUCIBLE_CLOSURE

/-!
# Middle-prime edges for the exact compact family

These declarations use the FIX9 definitions. No new root or asymptotic axiom
is declared. The remaining hypotheses of the final reductions are visible.
-/

namespace KTheta.Middle

open Polynomial Filter
open scoped BigOperators

noncomputable section

/-- Zero is included at every depth, avoiding the convention padicValRat p 0 = 0. -/
abbrev Depth (p : ℕ) [Fact p.Prime] (k : ℤ) (a : ℚ) : Prop :=
  a ∈ (DetRow.rationalDepth p).level k

def digit (p m : ℕ) : ℤ := if p ∣ m then 1 else 0

/-- Every nonzero integer smaller than p^2 has just one p-adic digit. -/
theorem smallNat_depth (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hm : 0 < m) (hsmall : m < p ^ 2) :
    padicValRat p (m : ℚ) = digit p m := by
  have hm0 : m ≠ 0 := by omega
  have hlt : padicValNat p m < 2 := by
    by_contra h
    have hd : p ^ 2 ∣ m := (padicValNat_dvd_iff_le hm0).mpr (by omega)
    have hle : p ^ 2 ≤ m := Nat.le_of_dvd hm hd
    omega
  rw [padicValRat.of_nat]
  by_cases hd : p ∣ m
  · have hpos := one_le_padicValNat_of_dvd hm0 hd
    have he : padicValNat p m = 1 := by omega
    simp [digit, hd, he]
  · simp [digit, hd, padicValNat.eq_zero_of_not_dvd hd]

theorem node_injective : Function.Injective Family.node := by
  intro a b h
  have ha : (0 : ℚ) ≤ a := by positivity
  have hb : (0 : ℚ) ≤ b := by positivity
  have hp : ((a : ℚ) - b) * ((a : ℚ) + b) = 0 := by
    dsimp [Family.node] at h
    nlinarith
  rcases mul_eq_zero.mp hp with hp | hp
  · exact_mod_cast (sub_eq_zero.mp hp)
  · have he : (a : ℚ) = b := by linarith
    exact_mod_cast he

/-- Both same-sign and opposite-sign collisions are counted, including zero class. -/
def nodeCharge (p a b : ℕ) : ℤ :=
  (if a < b then digit p (b-a) else digit p (a-b)) + digit p (a+b)

private theorem node_depth_of_lt (p : ℕ) [Fact p.Prime] {a b : ℕ}
    (hab : a < b) (hs : a+b < p ^ 2) :
    padicValRat p (Family.node a - Family.node b) =
      digit p (b-a) + digit p (a+b) := by
  have hd : 0 < b-a := by omega
  have hsum : 0 < a+b := by omega
  have hds : b-a < p^2 := by omega
  have hid : Family.node a - Family.node b =
      ((b-a : ℕ) : ℚ) * ((a+b : ℕ) : ℚ) := by
    dsimp [Family.node]
    rw [Nat.cast_sub hab.le, Nat.cast_add]
    ring
  rw [hid, padicValRat.mul (by exact_mod_cast hd.ne') (by exact_mod_cast hsum.ne'),
    smallNat_depth p (b-a) hd hds, smallNat_depth p (a+b) hsum hs]

theorem node_depth (p : ℕ) [Fact p.Prime] {a b : ℕ}
    (hne : a ≠ b) (hs : a+b < p^2) :
    padicValRat p (Family.node a - Family.node b) = nodeCharge p a b := by
  by_cases hab : a < b
  · simpa [nodeCharge, hab] using node_depth_of_lt p hab hs
  · have hba : b < a := by omega
    have hn : Family.node a - Family.node b = -(Family.node b - Family.node a) := by ring
    rw [hn, padicValRat.neg, node_depth_of_lt p hba (by omega)]
    simp [nodeCharge, hab, Nat.add_comm]

def residueDen (n a : ℕ) : ℚ :=
  ∏ b ∈ (Family.poles n).erase a, (Family.node a - Family.node b)

def residueCharge (n p a : ℕ) : ℤ :=
  ∑ b ∈ (Family.poles n).erase a, nodeCharge p a b

theorem residueDen_ne_zero (n a : ℕ) : residueDen n a ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro b hb
  apply sub_ne_zero.mpr
  intro he
  exact (Finset.mem_erase.mp hb).1 ((node_injective he).symm)

private theorem valuation_prod (p : ℕ) [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haz := hf a (Finset.mem_insert_self a s)
    have hsz : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul haz (Finset.prod_ne_zero_iff.mpr hsz), ih hsz]

/-- Exact denominator cost for the actual retained compact nodes. -/
theorem residueDen_depth (n p a : ℕ) [Fact p.Prime]
    (ha : a ∈ Family.poles n) (hlarge : 16*n < p^2) :
    padicValRat p (residueDen n a) = residueCharge n p a := by
  classical
  unfold residueDen residueCharge
  rw [valuation_prod p _ _ (by
    intro b hb
    apply sub_ne_zero.mpr
    intro he
    exact (Finset.mem_erase.mp hb).1 ((node_injective he).symm))]
  apply Finset.sum_congr rfl
  intro b hb
  have ha8 : a ≤ 8*n := (Finset.mem_Icc.mp ha).2
  have hb8 : b ≤ 8*n := (Finset.mem_Icc.mp (Finset.mem_erase.mp hb).2).2
  apply node_depth p
  · exact Ne.symm (Finset.mem_erase.mp hb).1
  · omega

private theorem finite_depth_sum (p : ℕ) [Fact p.Prime] (k : ℤ)
    (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i, Depth p k (f i)) :
    Depth p k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ((DetRow.rationalDepth p).level k).zero_mem
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      ((DetRow.rationalDepth p).level k).add_mem (hf a) ih

/-- Generic coefficient evaluation inside the actual rational p-adic filtration. -/
theorem eval_depth (p : ℕ) [Fact p.Prime] (Q : Polynomial ℚ) (u : ℚ) (k : ℤ)
    (hQ : ∀ j, Depth p k (Q.coeff j)) (hu : Depth p 0 u) :
    Depth p k (Q.eval u) := by
  have hpow : ∀ j : ℕ, Depth p 0 (u^j) := by
    intro j
    induction j with
    | zero => simpa using (DetRow.rationalDepth p).one_level
    | succ j ih =>
      simpa [pow_succ] using (DetRow.rationalDepth p).mul_level ih hu
  rw [Polynomial.eval_eq_sum_range]
  apply finite_depth_sum
  intro j
  simpa using (DetRow.rationalDepth p).mul_level (hQ j) (hpow j)

/-- The remaining all-disk argument uses this concrete coefficient predicate. -/
def diskCoefficients (p : ℕ) [Fact p.Prime] (Q : Polynomial ℚ)
    (center : ℚ) (e : ℕ) (k : ℤ) : Prop :=
  ∀ j, Depth p k ((Q.comp (C center + C ((p : ℚ)^e) * X)).coeff j)

theorem eval_at_disk_coordinate (p : ℕ) [Fact p.Prime] (Q : Polynomial ℚ)
    (center target u : ℚ) (e : ℕ) (k : ℤ)
    (hQ : diskCoefficients p Q center e k) (hu : Depth p 0 u)
    (hcoord : target = center + (p : ℚ)^e * u) :
    Depth p k (Q.eval target) := by
  have h := eval_depth p (Q.comp (C center + C ((p : ℚ)^e) * X)) u k hQ hu
  simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X, ← hcoord] using h

def numeratorResidue (n a : ℕ) (A : Polynomial ℚ) : ℚ :=
  A.eval (Family.node a) / residueDen n a

/-- Exact residue extraction with a zero-safe conclusion. The hypotheses are
coefficient depth in the scaled coordinate and integrality of the pole coordinate. -/
theorem residue_from_disk (n p a : ℕ) [Fact p.Prime] (A : Polynomial ℚ)
    (ha : a ∈ Family.poles n) (hlarge : 16*n < p^2)
    (center u : ℚ) (e : ℕ) (k : ℤ)
    (hQ : diskCoefficients p A center e (k + residueCharge n p a + (e : ℤ)))
    (hu : Depth p 0 u)
    (hcoord : Family.node a = center + (p : ℚ)^e * u) :
    Depth p (k + (e : ℤ)) (numeratorResidue n a A) := by
  have hv := eval_at_disk_coordinate p A center (Family.node a) u e
    (k + residueCharge n p a + (e : ℤ)) hQ hu hcoord
  change A.eval (Family.node a) = 0 ∨
    k + residueCharge n p a + (e : ℤ) ≤ padicValRat p (A.eval (Family.node a)) at hv
  change numeratorResidue n a A = 0 ∨
    k + (e : ℤ) ≤ padicValRat p (numeratorResidue n a A)
  by_cases hz : A.eval (Family.node a) = 0
  · exact Or.inl (by simp [numeratorResidue, hz])
  · right
    unfold numeratorResidue
    rw [padicValRat.div hz (residueDen_ne_zero n a), residueDen_depth n p a ha hlarge]
    have h := hv.resolve_left hz
    omega

/-- Entry bounds in a determinant-one basis give an actual coefficient bound
for the fixed F_n, including its factorial scale. -/
theorem F_depth_of_unimodular_entries (n p : ℕ) [Fact p.Prime]
    (U : Matrix (Fin (6*n)) (Fin (6*n)) (Polynomial ℚ))
    (hU : U.det = 1) (t : Fin (6*n) → ℤ)
    (hentry : ∀ i j m,
      ((U.transpose * Family.pencil n * U) i j).coeff m = 0 ∨
      DetRow.entryDepth (t i) (t j) ≤
        padicValRat p (((U.transpose * Family.pencil n * U) i j).coeff m)) :
    ∀ m, (Family.F n).coeff m = 0 ∨
      padicValRat p (Family.scale n) + (∑ i, t i) - 24*(n : ℤ) ≤
        padicValRat p ((Family.F n).coeff m) := by
  have hd : (U.transpose * Family.pencil n * U).det = Family.delta n := by
    simp [Matrix.det_mul, Matrix.det_transpose, hU, Family.delta]
  have hdet := DetRow.rational_polynomial_determinant_bound p
    (U.transpose * Family.pencil n * U) t hentry
  rw [hd] at hdet
  intro m
  have h := hdet m
  by_cases hz : (Family.delta n).coeff m = 0
  · left
    simp [Family.F, Polynomial.coeff_C_mul, hz]
  · right
    have hs : Family.scale n ≠ 0 := ne_of_gt (Family.scale_pos n)
    simp only [Family.F, Polynomial.coeff_C_mul]
    rw [padicValRat.mul hs hz]
    have hv := h.resolve_left hz
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hv
    linarith

/-- A linear accumulated error has zero quadratic rate. -/
theorem rateLower_of_linear_error (A B : ℕ → ℝ) (L C : ℝ)
    (hB : KTheta.RateLower B L)
    (hAB : ∀ᶠ n : ℕ in atTop, B n - C*(n : ℝ) ≤ A n) :
    KTheta.RateLower A L := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |C| / ε)
  filter_upwards [hB (ε/2) (by linarith), hAB, eventually_ge_atTop N,
    eventually_ge_atTop (1 : ℕ)] with n hn hnAB hnN hn1
  have hnn : 0 ≤ (n : ℝ) := by positivity
  have hnc : 2 * |C| / ε < (n : ℝ) := hN.trans_le (by exact_mod_cast hnN)
  have hcm : |C| < (ε/2)*(n : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hnc
    nlinarith
  have hc : C*(n : ℝ) ≤ (ε/2)*(n : ℝ)^2 := by
    calc
      _ ≤ |C| * (n : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) hnn
      _ ≤ ((ε/2)*(n : ℝ))*(n : ℝ) := mul_le_mul_of_nonneg_right hcm.le hnn
      _ = _ := by ring
  nlinarith

/-- Weighted PNT convergence plus a certified integral lower bound gives
the RateLower shape used by FIX9. -/
theorem rateLower_of_normalized_limit (B : ℕ → ℝ) (I L : ℝ)
    (hlim : Tendsto (fun n : ℕ => B n / (n : ℝ)^2) atTop (nhds I))
    (hIL : L ≤ I) : KTheta.RateLower B L := by
  intro ε hε
  have hlt : L-ε < I := by linarith
  have hev : ∀ᶠ n : ℕ in atTop, L-ε < B n / (n : ℝ)^2 :=
    hlim.eventually (Ioi_mem_nhds hlt)
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hs : 0 < (n : ℝ)^2 := sq_pos_of_pos (by exact_mod_cast (show 0<n by omega))
  exact ((lt_div_iff₀ hs).mp hn).le

/-- Exact frozen middle conclusion from the explicit weighted-profile limit
and the uniform linear accumulated error; these two premises remain open. -/
theorem frozen_middle_of_profile (B : ℕ → ℝ) (I C : ℝ)
    (hlim : Tendsto (fun n : ℕ => B n / (n : ℝ)^2) atTop (nhds I))
    (hI : (-(86421/50000 : ℝ)) ≤ I)
    (hlocal : ∀ᶠ n : ℕ in atTop,
      B n - C*(n : ℝ) ≤ KTheta.Ledger.mid n (KTheta.Family.contentQ n)) :
    KTheta.RateLower (fun n => KTheta.Ledger.mid n (KTheta.Family.contentQ n))
      ((KTheta.bandRate 1 : ℚ) : ℝ) := by
  have hr : (KTheta.bandRate 1 : ℝ) = -(86421/50000 : ℝ) := by
    unfold KTheta.bandRate
    rw [KTheta.middleTotalAt_frozen]
    norm_num
  rw [hr]
  apply rateLower_of_linear_error _ B _ C
  · exact rateLower_of_normalized_limit B I _ hlim hI
  · exact hlocal

end

end KTheta.Middle
