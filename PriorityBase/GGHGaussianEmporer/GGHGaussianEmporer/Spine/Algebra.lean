import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
BX09 and finite algebra in BX12. The combinatorial transfer uses bilinear
complex coefficients and no conjugation of the final slot. No Fourier
convergence or analytic bound on discarded interactions is assumed here.
-/

noncomputable section
namespace GGHGaussianEmporer.Algebra

section Residual

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- First Gaussian-preserving mixing row. -/
def mix (a b c : E) : E :=
  (2 / 3 : ℝ) • a + (2 / 3 : ℝ) • b - (1 / 3 : ℝ) • c

def contrastX (a b c : E) : E :=
  (Real.sqrt 6)⁻¹ • (a + b - (2 : ℝ) • c)

def contrastY (a b : E) : E :=
  (Real.sqrt 2)⁻¹ • (a - b)

variable (B : E →ₗ[ℝ] E →ₗ[ℝ] F)

def quad (a : E) : F := B a a

def symPart (a b : E) : F := (1 / 2 : ℝ) • (B a b + B b a)

def residual (a b c : E) : F :=
  quad B (mix a b c) - mix (quad B a) (quad B b) (quad B c)

/-- The linear evolution operator cancels at the mixture of three
solutions with zero forcing. -/
theorem residual_of_equations (L : E →ₗ[ℝ] F) (a b c : E)
    (ha : L a + quad B a = 0) (hb : L b + quad B b = 0)
    (hc : L c + quad B c = 0) :
    L (mix a b c) + quad B (mix a b c) = residual B a b c := by
  have ha' : L a = -quad B a := by rw [← sub_eq_zero, sub_neg_eq_add, ha]
  have hb' : L b = -quad B b := by rw [← sub_eq_zero, sub_neg_eq_add, hb]
  have hc' : L c = -quad B c := by rw [← sub_eq_zero, sub_neg_eq_add, hc]
  simp only [residual, mix, map_sub, map_add, map_smul, ha', hb', hc']
  module

/-- Raw residual in the signed difference form (12). -/
theorem residual_differences (a b c : E) :
    residual B a b c =
      (2 / 9 : ℝ) • quad B (a - c) + (2 / 9 : ℝ) • quad B (b - c)
        - (4 / 9 : ℝ) • quad B (a - b) := by
  simp only [residual, mix, quad, map_sub, map_add, map_smul,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
  module

theorem residual_translate (a b c h : E) :
    residual B (a - h) (b - h) (c - h) = residual B a b c := by
  simp only [residual_differences, sub_sub_sub_cancel_right]

theorem quad_sqrt_inv_smul (v : E) {t : ℝ} (ht : 0 ≤ t) :
    quad B ((Real.sqrt t)⁻¹ • v) = t⁻¹ • quad B v := by
  simp only [quad, map_smul, LinearMap.smul_apply, smul_smul,
    ← pow_two, inv_pow, Real.sq_sqrt ht]

/-- BX09 (20) for any bilinear map, with no symmetry hypothesis. -/
theorem residual_contrasts (a b c : E) :
    residual B a b c = (2 / 3 : ℝ) •
      (quad B (contrastX a b c) - quad B (contrastY a b)) := by
  unfold contrastX contrastY
  rw [quad_sqrt_inv_smul B _ (show (0 : ℝ) ≤ 6 by norm_num),
      quad_sqrt_inv_smul B _ (show (0 : ℝ) ≤ 2 by norm_num)]
  simp only [residual, mix, quad, map_sub, map_add, map_smul,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
  module

/-- Six centred terms for (21), allowing any common input centre h and
any common diagonal centre q. -/
theorem residual_expansion (a b c : E) (q : F) :
    residual B a b c =
      (-2 / 9 : ℝ) • (quad B a - q)
      + (-2 / 9 : ℝ) • (quad B b - q)
      + (4 / 9 : ℝ) • (quad B c - q)
      + (8 / 9 : ℝ) • symPart B a b
      - (4 / 9 : ℝ) • symPart B a c
      - (4 / 9 : ℝ) • symPart B b c := by
  rw [residual_differences]
  simp only [quad, symPart, map_sub, LinearMap.sub_apply]
  module

theorem residual_centered_expansion (a b c h : E) (q : F) :
    residual B a b c =
      (-2 / 9 : ℝ) • (quad B (a - h) - q)
      + (-2 / 9 : ℝ) • (quad B (b - h) - q)
      + (4 / 9 : ℝ) • (quad B (c - h) - q)
      + (8 / 9 : ℝ) • symPart B (a - h) (b - h)
      - (4 / 9 : ℝ) • symPart B (a - h) (c - h)
      - (4 / 9 : ℝ) • symPart B (b - h) (c - h) := by
  rw [← residual_translate B a b c h]
  exact residual_expansion B _ _ _ q

/-- Coefficients after the separate probabilistic orthogonality step. -/
theorem residual_variance_weights (D P : ℝ) :
    ((-2 / 9 : ℝ)^2 + (-2 / 9 : ℝ)^2 + (4 / 9 : ℝ)^2) * D +
      ((8 / 9 : ℝ)^2 + (-4 / 9 : ℝ)^2 + (-4 / 9 : ℝ)^2) * P =
        (8 / 27 : ℝ) * D + (32 / 27 : ℝ) * P := by
  ring

end Residual

section Triad

variable {ι G : Type*} [AddCommGroup G]

/-- The factor incorporates the Fourier differentiation constant.
The mask may be any indicator of a swap-invariant resonant set. -/
def symbol (ξ : ι → G) (dot : ι → G →+ ℂ) (pair : ι → ι → ℂ)
    (mask : ι → ι → ι → ℂ) (factor : ℂ) (p q k : ι) : ℂ :=
  factor * mask p q k * dot p (ξ q) * pair q k

theorem symbol_swap (ξ : ι → G) (dot : ι → G →+ ℂ) (pair : ι → ι → ℂ)
    (mask : ι → ι → ι → ℂ) (factor : ℂ)
    (hdiv : ∀ p, dot p (ξ p) = 0)
    (hpair : ∀ q k, pair k q = pair q k)
    (hsym : ∀ p q k, mask p k q = mask p q k)
    (hres : ∀ p q k, mask p q k ≠ 0 → ξ p + ξ q + ξ k = 0)
    (p q k : ι) :
    symbol ξ dot pair mask factor p k q = -symbol ξ dot pair mask factor p q k := by
  unfold symbol
  rw [hsym p q k, hpair q k]
  by_cases hm : mask p q k = 0
  · simp [hm]
  · have h := congrArg (dot p) (hres p q k hm)
    simp only [map_add, map_zero, hdiv p, zero_add] at h
    have hneg : dot p (ξ k) = -dot p (ξ q) := by
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm, h]
    rw [hneg]
    ring

def rawTransfer (modes : Finset ι) (A : ι → ι → ι → ℂ) (W : ι → ℂ) : ℂ :=
  ∑ p ∈ modes, ∑ q ∈ modes, ∑ k ∈ modes, A p q k * W k

def symTransfer (modes : Finset ι) (A : ι → ι → ι → ℂ) (W : ι → ℂ) : ℂ :=
  ∑ p ∈ modes, ∑ q ∈ modes, ∑ k ∈ modes, A p q k * (W k - W q) / 2

/-- Finite symmetrization underlying (31). The same mode set is used in
the last two slots, so the change of summation order is exact. -/
theorem raw_eq_sym (modes : Finset ι) (A : ι → ι → ι → ℂ) (W : ι → ℂ)
    (ha : ∀ p q k, A p k q = -A p q k) :
    rawTransfer modes A W = symTransfer modes A W := by
  unfold rawTransfer symTransfer
  refine Finset.sum_congr rfl ?_
  intro p _
  let f : ι → ι → ℂ := fun q k => A p q k * W k
  have swap : (∑ q ∈ modes, ∑ k ∈ modes, f k q) =
      ∑ q ∈ modes, ∑ k ∈ modes, f q k := Finset.sum_comm
  calc
    _ = (2 : ℂ)⁻¹ * ((∑ q ∈ modes, ∑ k ∈ modes, f q k) +
        (∑ q ∈ modes, ∑ k ∈ modes, f k q)) := by
      rw [swap]
      change (∑ q ∈ modes, ∑ k ∈ modes, f q k) = _
      ring
    _ = _ := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro q _
      refine Finset.sum_congr rfl ?_
      intro k _
      dsimp only [f]
      rw [ha p q k]
      ring

def weight (d : ℕ) (radius : ι → ℝ) (i : ι) : ℂ :=
  (radius i : ℂ) ^ (d - 2)

theorem masked_transfer (modes : Finset ι) (d : ℕ) (radius : ι → ℝ)
    (ξ : ι → G) (dot : ι → G →+ ℂ) (pair : ι → ι → ℂ)
    (mask : ι → ι → ι → ℂ) (factor : ℂ)
    (hdiv : ∀ p, dot p (ξ p) = 0)
    (hpair : ∀ q k, pair k q = pair q k)
    (hsym : ∀ p q k, mask p k q = mask p q k)
    (hres : ∀ p q k, mask p q k ≠ 0 → ξ p + ξ q + ξ k = 0) :
    (rawTransfer modes (symbol ξ dot pair mask factor) (weight d radius)).re =
      (symTransfer modes (symbol ξ dot pair mask factor) (weight d radius)).re := by
  exact congrArg Complex.re (raw_eq_sym modes _ _
    (symbol_swap ξ dot pair mask factor hdiv hpair hsym hres))

/-- The full complex transfer vanishes in dimension two. -/
theorem raw_transfer_two (modes : Finset ι) (A : ι → ι → ι → ℂ)
    (radius : ι → ℝ) (ha : ∀ p q k, A p k q = -A p q k) :
    rawTransfer modes A (weight 2 radius) = 0 := by
  rw [raw_eq_sym modes A _ ha]
  simp [symTransfer, weight]

end Triad

/-- The mask (32), where M and l are the longest and shortest lengths. -/
def retained (d : ℕ) (K M l η : ℝ) : Prop :=
  K ≤ M ∧ M^4 / Real.log (2 + M)^4 <
    l^(d + 2) * η^(d + 1) * (1 - l / M)^2 * (1 - l / M + 1 / M)^2

theorem discarded_high {d : ℕ} {K M l η : ℝ}
    (hK : K ≤ M) (h : ¬ retained d K M l η) :
    l^(d + 2) * η^(d + 1) * (1 - l / M)^2 * (1 - l / M + 1 / M)^2 ≤
      M^4 / Real.log (2 + M)^4 :=
  le_of_not_gt (fun hgt => h ⟨hK, hgt⟩)

/-- A necessary lower bound on the shortest side of a retained triad.
For d = 3 the power of the shortest length is five. -/
theorem retained_shortest {d : ℕ} {K M l η : ℝ}
    (hM : 1 ≤ M) (hl : 0 ≤ l) (hlM : l ≤ M)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (h : retained d K M l η) :
    M^4 / Real.log (2 + M)^4 < 4 * l^(d + 2) := by
  have hpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hfrac : l / M ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa using hlM)
  have hrec : 1 / M ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa using hM)
  have hr : 0 ≤ 1 - l / M := sub_nonneg.mpr hfrac
  have hr1 : 1 - l / M ≤ 1 := sub_le_self _ (div_nonneg hl hpos.le)
  have hr2 : 1 - l / M + 1 / M ≤ 2 := by linarith
  apply lt_of_lt_of_le h.2
  calc
    _ ≤ l^(d + 2) * (1 : ℝ)^(d + 1) * (1 : ℝ)^2 * (2 : ℝ)^2 := by gcongr
    _ = _ := by rw [one_pow, one_pow, mul_one, mul_one]; ring

end GGHGaussianEmporer.Algebra
