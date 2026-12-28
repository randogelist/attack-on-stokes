import GGHResidualPhysical.Spine.Balances

/-!
# From Parseval identities to the four spatial fields of Scale.Forms

All coefficients are read in Z. The inclusions into Z therefore turn the
equalities in the two nonlinear estimates into literal frequency identities.
The only remaining arguments to `Spatial.forms` are time trace identities.
-/

noncomputable section
namespace GGHResidualPhysical.Scale
open GGHResidualPhysical.Lattice Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Equality data of the Fourier realization. The linear symbol includes
viscosity since graph.L is ν • A. The pair is the real part of the weighted
Hermitian pairing. Each Parseval statement requires actual convergence. -/
structure Spatial (X : Scale S H W Z) (d m : ℕ) where
  dim : 1 ≤ d
  order : d < 2*m
  coeff : Z → Lattice.Series d
  mean : ∀ f, coeff f 0 = 0
  parsevalZ : ∀ f, HasSum (fun k => sob (m-1) k * ‖coeff f k‖ ^ 2) (‖f‖ ^ 2)
  parsevalH : ∀ p, HasSum (fun k => sob m k * ‖coeff (X.incl p) k‖ ^ 2) (‖p‖ ^ 2)
  parsevalW : ∀ u, HasSum (fun k => sob (m+1) k * ‖coeff (X.D u) k‖ ^ 2) (‖u‖ ^ 2)
  parsevalχ : ∀ p, HasSum (fun k => crit k * ‖coeff (X.incl p) k‖ ^ 2) (X.χ p ^ 2)
  linear_symbol : ∀ u k, coeff (X.graph.L u) k =
    ((X.ν * q k ^ 2 : ℝ) : ℂ) • coeff (X.D u) k
  nonlinear_symbol : ∀ u v, coeff (X.B u v) = Lattice.B (coeff (X.D u)) (coeff (X.D v))
  pair : Z →L[ℝ] W →L[ℝ] ℝ
  pairing : ∀ f u, HasSum
    (fun k => sob m k * (inner ℂ (coeff f k) (coeff (X.D u) k)).re) (pair f u)

namespace Spatial

variable {X : Scale S H W Z} {d m : ℕ} (P : Spatial X d m)

include P in
theorem order_pos : 1 ≤ m := by
  have h := P.order
  omega

private theorem toBound {u : Lattice.Series d} {a : Mode d → ℝ} {e : ℝ}
    (h : HasSum (fun k => a k * ‖u k‖ ^ 2) e) : Bound a u e :=
  ⟨h.summable, h.tsum_eq.le⟩

private theorem weight_product (hm : 1 ≤ m) (k : Mode d) :
    sob m k ^ 2 = sob (m-1) k * sob (m+1) k := by
  unfold sob
  rw [← pow_mul, ← pow_add, show 2*m*2 = 2*(m-1)+2*(m+1) by omega]

/-- Duality follows from Cauchy–Schwarz on finite sums, followed by three
independently convergent series on the same filter. -/
theorem dual (f : Z) (u : W) : P.pair f u ≤ ‖f‖ * ‖u‖ := by
  let a := fun k => sob (m-1) k * ‖P.coeff f k‖ ^ 2
  let b := fun k => sob (m+1) k * ‖P.coeff (X.D u) k‖ ^ 2
  let c := fun k => sob m k * (inner ℂ (P.coeff f k) (P.coeff (X.D u) k)).re
  have ha : Tendsto (fun T : Finset (Mode d) => ∑ k ∈ T, a k) atTop (𝓝 (‖f‖ ^ 2)) :=
    P.parsevalZ f
  have hb : Tendsto (fun T : Finset (Mode d) => ∑ k ∈ T, b k) atTop (𝓝 (‖u‖ ^ 2)) :=
    P.parsevalW u
  have hc : Tendsto (fun T : Finset (Mode d) => ∑ k ∈ T, c k) atTop (𝓝 (P.pair f u)) :=
    P.pairing f u
  apply (le_abs_self _).trans
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs, mul_pow]
  apply le_of_tendsto_of_tendsto' (hc.pow 2) (ha.mul hb)
  intro T
  have h₁ : ∀ k ∈ T, 0 ≤ a k :=
    fun k _ => mul_nonneg (sob_pos _ k).le (sq_nonneg _)
  have h₂ : ∀ k ∈ T, 0 ≤ b k :=
    fun k _ => mul_nonneg (sob_pos _ k).le (sq_nonneg _)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T (r := c) h₁ h₂ ?_
  intro k _
  have hi := (Complex.abs_re_le_norm (inner ℂ (P.coeff f k) (P.coeff (X.D u) k))).trans
    (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs, mul_pow] at hs
  unfold c a b
  rw [mul_pow, weight_product P.order_pos]
  exact (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (sob_pos (m-1) k).le (sob_pos (m+1) k).le)).trans_eq (by ring)

/-- The zero coefficient vanishes. At every other coefficient λ²/2 ≤ q². -/
theorem elliptic (u : W) : X.ν/2 * ‖u‖ ^ 2 ≤ P.pair (X.graph.L u) u := by
  refine hasSum_le ?_ ((P.parsevalW u).mul_left (X.ν/2)) (P.pairing (X.graph.L u) u)
  intro k
  rw [P.linear_symbol, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hi : (inner ℂ (P.coeff (X.D u) k) (P.coeff (X.D u) k)).re =
      ‖P.coeff (X.D u) k‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hi]
  by_cases hk : k = 0
  · simp [hk, P.mean]
  have hw : sob (m+1) k = sob m k * lam k ^ 2 := by
    unfold sob
    rw [← pow_add, show 2*(m+1) = 2*m+2 by omega]
  rw [hw]
  have hh := mul_le_mul_of_nonneg_left (stokes_coercive hk)
    (mul_nonneg (mul_nonneg X.positive.le (sob_pos m k).le) (sq_nonneg ‖P.coeff (X.D u) k‖))
  nlinarith only [hh]

include P in
theorem bilinear (u z : W) (p r : H) (hu : X.D u = X.incl p) (hz : X.D z = X.incl r) :
    ‖X.B u z‖ ≤ Real.sqrt (4 * subD d m) * ‖p‖ * ‖r‖ := by
  have hp := P.parsevalH p
  have hr := P.parsevalH r
  rw [← hu] at hp
  rw [← hz] at hr
  have h := (bx02_projected (P.mean (X.D u)) (P.mean (X.D z)) P.order
    (toBound hp) (toBound hr)).2.2
  rw [← P.nonlinear_symbol, (P.parsevalZ _).tsum_eq] at h
  have hn : 0 ≤ Real.sqrt (4 * subD d m) * ‖p‖ * ‖r‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hn).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by unfold subD; positivity)]
  exact h

include P in
theorem critical (u : W) (p : H) (hu : X.D u = X.incl p) :
    ‖X.B u u‖ ^ 2 ≤ (Real.sqrt (4 * critD d m)) ^ 2 * X.χ p ^ 2 *
      Real.sqrt (‖p‖ ^ 2) * ‖u‖ := by
  have hp := P.parsevalH p
  have hx := P.parsevalχ p
  rw [← hu] at hp hx
  have h := (bx12_projected (P.mean (X.D u)) P.dim P.order_pos
    (toBound hx) (toBound hp) (toBound (P.parsevalW u))).2.2
  rw [← P.nonlinear_symbol, (P.parsevalZ _).tsum_eq, Real.sqrt_sq (norm_nonneg u)] at h
  rw [Real.sq_sqrt (by unfold critD; positivity)]
  exact h

/-- BX02 and BX12 supply the spatial inequalities. BX03 must supply both
time identities for the actual strong traces, including the shorter prefix. -/
def forms
    (single : ∀ (t : ℝ) (v : Trace H), X.Strong t v →
      Balance v.Y (fun x => 2 * P.pair (deriv (X.chart.state v) x) (X.chart.high v x)) t)
    (diff : ∀ (s t : ℝ) (v w : Trace H), X.Strong t v → X.Strong s w → s ≤ t →
      Balance (v.gap w) (fun x => 2 * P.pair
        (deriv (X.chart.state w) x - deriv (X.chart.state v) x)
        (X.chart.high w x - X.chart.high v x)) s) : Forms X where
  K := Real.sqrt (4 * subD d m)
  L := Real.sqrt (4 * critD d m)
  Lpos := Real.sqrt_nonneg _
  pair := P.pair
  dual := P.dual
  elliptic := P.elliptic
  bilinear := P.bilinear
  critical := P.critical
  single := single
  diff := diff

end Spatial
end GGHResidualPhysical.Scale
end
