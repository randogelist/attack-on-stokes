import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Cyclotomic

/-!
# WX-03. A splitting obstruction from the simple pole

Let B and N be Galois number fields. Outside any finite set there is a
prime of residue degree one in B where N fails to supply twice as many
degree-one primes. At the other primes the square of the Euler product
of B is bounded by a fixed power of ζ(2) times the product of N. A
uniform bound of this form at every prime would contradict the residue.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Pole

open NumberField Ideal Filter WX03.Cyclotomic
open scoped Classical Topology

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev degree (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :=
  (below p).inertiaDegIn (𝓞 K)

abbrev count (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :=
  (Above K p).ncard

private def t (p : Nat.Primes) (r : ℝ) := (p.val : ℝ) ^ (-r)

private theorem size (p : Nat.Primes) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ t p r ∧ t p r ≤ 2⁻¹ := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have h : 1 ≤ (p.val : ℝ) := by linarith
  have he : (2 : ℝ) ≤ (p.val : ℝ) ^ r :=
    hp.trans ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h hr))
  rw [t, Real.rpow_neg (by positivity)]
  exact ⟨inv_nonneg.mpr (by positivity), inv_anti₀ (by norm_num) he⟩

private theorem base (p : Nat.Primes) {r : ℝ} (hr : 1 ≤ r) {d : ℕ} (hd : 0 < d) :
    1 ≤ (1 - t p r ^ d)⁻¹ ∧ (1 - t p r ^ d)⁻¹ ≤ 2 := by
  obtain ⟨ht, hu⟩ := size p hr
  have h := pow_le_pow_of_le_one ht (show t p r ≤ 1 by linarith) (show 1 ≤ d from hd)
  rw [pow_one] at h
  have hp : 0 < 1 - t p r ^ d := by linarith
  constructor
  · have h1 := inv_anti₀ hp (show 1 - t p r ^ d ≤ 1 from sub_le_self _ (pow_nonneg ht _))
    rwa [inv_one] at h1
  · have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 2⁻¹) (show 2⁻¹ ≤ 1 - t p r ^ d by linarith)
    rwa [inv_inv] at h2

private theorem local_norm (p : Nat.Primes) {r : ℝ} (hr : 1 ≤ r) {d : ℕ} (hd : 0 < d) :
    ‖(1 - ((p.val : ℂ) ^ (-(r : ℂ))) ^ d)⁻¹‖ = (1 - t p r ^ d)⁻¹ := by
  have hc : (p.val : ℂ) ^ (-(r : ℂ)) = (t p r : ℂ) := by
    rw [t, Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, Complex.ofReal_neg]
  rw [hc, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le (base p hr hd).1)]

private def squareFactor (p : Nat.Primes) := ‖(1 - (p.val : ℂ) ^ (-(2 : ℂ)))⁻¹‖

private theorem square_eq (p : Nat.Primes) : squareFactor p = (1 - t p 2)⁻¹ := by
  simpa only [squareFactor, pow_one, Complex.ofReal_ofNat] using
    local_norm p (r := 2) (by norm_num) (d := 1) (by decide)

private theorem square_le (p : Nat.Primes) {r : ℝ} (hr : 1 ≤ r) {d : ℕ} (hd : 2 ≤ d) :
    (1 - t p r ^ d)⁻¹ ≤ squareFactor p := by
  obtain ⟨ht, hu⟩ := size p hr
  have h2 := (size p (r := 2) (by norm_num)).2
  rw [square_eq]
  apply inv_anti₀ (by linarith : 0 < 1 - t p 2)
  apply sub_le_sub_left
  have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
  calc
    _ ≤ t p r ^ 2 := pow_le_pow_of_le_one ht (by linarith) hd
    _ ≤ t p 2 := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num; linarith)

variable (B : Type) [Field B] [NumberField B] [IsGalois ℚ B]
  (N : Type) [Field N] [NumberField N] [IsGalois ℚ N]

private theorem degree_pos (p : Nat.Primes) : 0 < degree B p :=
  Nat.pos_of_ne_zero (inertiaDegIn_ne_zero Gal(B/ℚ))

private theorem count_le (p : Nat.Primes) : count B p ≤ Nat.card Gal(B/ℚ) := by
  have hm := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (below p) (𝓞 B) Gal(B/ℚ)
  rw [← hm]
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos
    (Nat.pos_of_ne_zero (ramificationIdxIn_ne_zero Gal(B/ℚ))) (degree_pos B p))

private theorem block_norm (p : Nat.Primes) {r : ℝ} (hr : 1 ≤ r) :
    ‖block B p r‖ = ((1 - t p r ^ degree B p)⁻¹) ^ count B p := by
  rw [block, norm_pow, local_norm p hr (degree_pos B p)]

private def penalty (S : Finset Nat.Primes) (p : Nat.Primes) : ℝ :=
  if p ∈ S then 2 ^ (2 * Nat.card Gal(B/ℚ)) else 1

private theorem local_le (S : Finset Nat.Primes) (p : Nat.Primes) {r : ℝ} (hr : 1 ≤ r)
    (h : p ∉ S → degree B p = 1 → degree N p = 1 ∧ 2 * count B p ≤ count N p) :
    ‖block B p r‖ ^ 2 ≤
      penalty B S p * squareFactor p ^ (2 * Nat.card Gal(B/ℚ)) * ‖block N p r‖ := by
  have hb := base p hr (degree_pos B p)
  have hn : 1 ≤ ‖block N p r‖ := by
    rw [block_norm N p hr]
    exact one_le_pow₀ (base p hr (degree_pos N p)).1
  have hz : 1 ≤ squareFactor p := by
    rw [square_eq]
    simpa only [pow_one] using (base p (r := 2) (by norm_num) (d := 1) (by decide)).1
  have hs : 1 ≤ squareFactor p ^ (2 * Nat.card Gal(B/ℚ)) := one_le_pow₀ hz
  have hc := Nat.mul_le_mul_left 2 (count_le B p)
  rw [block_norm B p hr, ← pow_mul, mul_comm (count B p) 2]
  by_cases hp : p ∈ S
  · rw [penalty, if_pos hp]
    have ht : 1 ≤ (2 : ℝ) ^ (2 * Nat.card Gal(B/ℚ)) := one_le_pow₀ (by norm_num)
    exact (pow_le_pow_left₀ (zero_le_one.trans hb.1) hb.2 _).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc).trans
        ((le_mul_of_one_le_right (zero_le_one.trans ht) hs).trans
          (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans ht) (zero_le_one.trans hs)) hn)))
  rw [penalty, if_neg hp, one_mul]
  by_cases hd : degree B p = 1
  · obtain ⟨he, hle⟩ := h hp hd
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) hs)
    rw [block_norm N p hr, he, ← hd]
    exact pow_le_pow_right₀ hb.1 hle
  · have hd' : 2 ≤ degree B p := by have := degree_pos B p; omega
    exact (pow_le_pow_left₀ (zero_le_one.trans hb.1) (square_le p hr hd') _).trans
      ((pow_le_pow_right₀ hz hc).trans (le_mul_of_one_le_right (zero_le_one.trans hs) hn))

private theorem global_le (S : Finset Nat.Primes)
    (h : ∀ p ∉ S, degree B p = 1 → degree N p = 1 ∧ 2 * count B p ≤ count N p) :
    ∃ C : ℝ, ∀ r : ℝ, 1 < r → ‖dedekindZeta B r‖ ^ 2 ≤ C * ‖dedekindZeta N r‖ := by
  have hex : HasProd (penalty B S) (∏ p ∈ S, penalty B S p) :=
    hasProd_prod_of_ne_finset_one fun p hp => if_neg hp
  have hz : HasProd squareFactor ‖riemannZeta 2‖ :=
    (riemannZeta_eulerProduct_hasProd (by norm_num : 1 < (2 : ℂ).re)).norm
  have hw := hex.mul (hz.pow (2 * Nat.card Gal(B/ℚ)))
  refine ⟨(∏ p ∈ S, penalty B S p) * ‖riemannZeta 2‖ ^ (2 * Nat.card Gal(B/ℚ)), fun r hr => ?_⟩
  have hr' : 1 < (r : ℂ).re := hr
  have h₁ : Tendsto (fun T : Finset Nat.Primes => ∏ p ∈ T, ‖block B p r‖ ^ 2)
      atTop (𝓝 (‖dedekindZeta B r‖ ^ 2)) := (grouped_euler B hr').norm.pow 2
  have h₂ : Tendsto (fun T : Finset Nat.Primes => ∏ p ∈ T,
      penalty B S p * squareFactor p ^ (2 * Nat.card Gal(B/ℚ)) * ‖block N p r‖)
      atTop (𝓝 (((∏ p ∈ S, penalty B S p) * ‖riemannZeta 2‖ ^ (2 * Nat.card Gal(B/ℚ))) *
        ‖dedekindZeta N r‖)) := hw.mul (grouped_euler N hr').norm
  refine le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun T => ?_)
  exact Finset.prod_le_prod (fun p _ => sq_nonneg _) fun p _ => local_le B N S p hr.le (h p)

omit [IsGalois ℚ B] in
private theorem residue :
    Tendsto (fun r : ℝ => ‖(r : ℂ) - 1‖ * ‖dedekindZeta B r‖)
      (𝓝[>] (1 : ℝ)) (𝓝 ‖(dedekindZeta_residue B : ℂ)‖) := by
  simpa only [Complex.ofReal_sub, Complex.ofReal_one, norm_mul] using
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT B).norm

/-- In particular, if N has at least twice the degree of B, the
completely split primes of B cannot all split completely in N outside
a finite set containing the ramified primes of the two fields. -/
theorem obstruction (S : Finset Nat.Primes) :
    ¬ ∀ p ∉ S, degree B p = 1 → degree N p = 1 ∧ 2 * count B p ≤ count N p := by
  intro h
  obtain ⟨C, hc⟩ := global_le B N S h
  have hi : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun r : ℝ => ‖(r : ℂ) - 1‖) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using (hi.sub_const 1).norm
  have ht := (residue B).pow 2
  have hu := (hr.mul_const C).mul (residue N)
  have he : ‖(dedekindZeta_residue B : ℂ)‖ ^ 2 ≤ 0 * C * ‖(dedekindZeta_residue N : ℂ)‖ := by
    refine le_of_tendsto_of_tendsto ht hu (eventually_nhdsWithin_of_forall fun r hr' => ?_)
    calc
      _ = ‖(r : ℂ) - 1‖ ^ 2 * ‖dedekindZeta B r‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖(r : ℂ) - 1‖ ^ 2 * (C * ‖dedekindZeta N r‖) :=
        mul_le_mul_of_nonneg_left (hc r hr') (sq_nonneg _)
      _ = _ := by dsimp; ring
  rw [zero_mul, zero_mul] at he
  exact (pow_pos (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr
    (dedekindZeta_residue_ne_zero B))) 2).not_ge he

/-- Take N to contain B and the normal closure of a candidate field.
To descend to B, it suffices to transfer complete splitting outside
a finite exceptional set. No density or distribution hypothesis occurs. -/
theorem descent [Algebra B N] [IsScalarTower ℚ B N] [FiniteDimensional B N]
    (S : Finset Nat.Primes)
    (h : ∀ p ∉ S, degree B p = 1 →
      degree N p = 1 ∧ (below p).ramificationIdxIn (𝓞 N) = 1) :
    Module.finrank B N = 1 := by
  have hp : 0 < Module.finrank B N := Module.finrank_pos
  by_contra hn
  have h2 : 2 ≤ Module.finrank B N := by omega
  apply obstruction B N S
  intro p hS hd
  obtain ⟨hf, he⟩ := h p hS hd
  have hm := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (below p) (𝓞 N) Gal(N/ℚ)
  change count N p * ((below p).ramificationIdxIn (𝓞 N) * degree N p) = Nat.card Gal(N/ℚ) at hm
  rw [he, hf, one_mul, mul_one, IsGalois.card_aut_eq_finrank,
    ← Module.finrank_mul_finrank ℚ B N, mul_comm] at hm
  refine ⟨hf, ?_⟩
  have hb := count_le B p
  rw [IsGalois.card_aut_eq_finrank] at hb
  rw [hm]
  exact Nat.mul_le_mul h2 hb

end Secondgen.Admission.OddURH.WX03.Pole

end
