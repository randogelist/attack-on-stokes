import RHRed.GIGAGP_E01.Spine.Definitions

/-!
GIGA_GP E01 · Envelope
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

/-- A single nonzero multiplier for both estimates. The finite cost is
retained at each embedding, before summation or truncation. -/
def GPEnvelope (a : ℝ) (b : ℕ → ℝ) (y : PrimePadicIso → ℂ) :=
  ∃ H : ℂ, H ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ Real.exp a) ∧
    ∀ i : PrimePadicIso, ‖i.2 (H * y i)‖ ≤ Real.exp (b i.1.val)

namespace GPEnvelope
open Finset Real
variable {a a' : ℝ} {b b' : ℕ → ℝ} {y y' : PrimePadicIso → ℂ}

lemma mul (h : GPEnvelope a b y) (g : GPEnvelope a' b' y') :
    GPEnvelope (a+a') (b+b') (y*y') := by
  obtain ⟨H, H0, U, V⟩ := h
  obtain ⟨K, K0, U', V'⟩ := g
  refine ⟨H*K, mul_ne_zero H0 K0, fun σ => ?_, fun i => ?_⟩
  · rw [map_mul, norm_mul, exp_add]
    exact mul_le_mul (U σ) (U' σ) (norm_nonneg _) (exp_pos _).le
  · rw [Pi.mul_apply, mul_mul_mul_comm H K, map_mul, norm_mul, Pi.add_apply, exp_add]
    exact mul_le_mul (V i) (V' i) (norm_nonneg _) (exp_pos _).le

lemma pow (h : GPEnvelope a b y) (n : ℕ) :
    GPEnvelope (n*a) (fun p => n*b p) (y^n) := by
  obtain ⟨H, H0, U, V⟩ := h
  refine ⟨H^n, pow_ne_zero _ H0, fun σ => ?_, fun i => ?_⟩
  · rw [map_pow, norm_pow, exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (U σ) _
  · rw [Pi.pow_apply, ← mul_pow, map_pow, norm_pow, exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (V i) _

lemma prod {J : Type*} {s : Finset J} {a : J → ℝ} {b : J → ℕ → ℝ}
    {y : J → PrimePadicIso → ℂ} (h : ∀ j ∈ s, GPEnvelope (a j) (b j) (y j)) :
    GPEnvelope (∑ j ∈ s, a j) (fun p => ∑ j ∈ s, b j p) (∏ j ∈ s, y j) := by
  classical
  choose! H Z U V using h
  refine ⟨∏ j ∈ s, H j, prod_ne_zero_iff.mpr Z, fun σ => ?_, fun i => ?_⟩
  · rw [map_prod, norm_prod, exp_sum]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => U j hj σ
  · rw [Finset.prod_apply, ← Finset.prod_mul_distrib, map_prod, norm_prod, exp_sum]
    exact prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => V j hj i

lemma mono (h : GPEnvelope a b y) (ha : a ≤ a') (hb : ∀ p, b p ≤ b' p)
    (hy : ∀ i : PrimePadicIso, ‖i.2 (y' i)‖ ≤ ‖i.2 (y i)‖) :
    GPEnvelope a' b' y' := by
  obtain ⟨H, H0, U, V⟩ := h
  refine ⟨H, H0, fun σ => (U σ).trans (exp_le_exp.mpr ha), fun i => ?_⟩
  refine le_trans ?_ ((V i).trans (exp_le_exp.mpr (hb _)))
  rw [map_mul, map_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _)

lemma local_only {P} {D : Data P} {d : ℝ} (h : D.GPLocal d y) :
    GPEnvelope 0 (fun p => d * D.gpUnit p) y :=
  ⟨1, one_ne_zero, by simp, fun i => by simpa only [one_mul] using h i⟩

end GPEnvelope

lemma Data.GPFit.envelope_of_level {P} {D : Data P} {θ} (o : D.GPFit θ)
    {a a' : ℝ} {b b' : ℕ → ℝ} {y y' : PrimePadicIso → ℂ}
    (h : GPEnvelope a b y) (ha : a ≤ a') (hb : ∀ p, b p ≤ b' p)
    (hy : ∀ i, y' i ≠ 0 → ∃ k : ℤ, y' i = (θ i).levelNorm ^ k * y i) :
    GPEnvelope a' b' y' :=
  h.mono ha hb fun i => (not_or_of_imp (hy i)).elim (by aesop)
    (by simp_all [(o.coprime i).norm_natCast_eq_one, -Nat.cast_prod])
