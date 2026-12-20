import FRONTIER_PRIME.Expanded
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
For Re z ≥ σ > 1, each Euler factor at z differs from 1 by at most
the corresponding difference at σ. This estimate passes to products.
The error of every partial product is therefore bounded by its error at σ.
-/

namespace FrontierPrime.Expanded
open NumberField
open Filter
open scoped Topology
set_option autoImplicit false

attribute [local instance] kFieldNumberField

private theorem galois_of_splitting (K : Type) [Field K] [NumberField K]
    {A : Algebra ℚ K} {p : Polynomial ℚ}
    (h : @Polynomial.IsSplittingField ℚ K _ _ A p) : IsGalois ℚ K := by
  letI : Polynomial.IsSplittingField ℚ K p := by
    rw [Subsingleton.elim A (inferInstance : Algebra ℚ K)] at h
    exact h
  letI : Normal ℚ K := Normal.of_isSplittingField p
  exact ⟨⟩

theorem galoisK (m n : ℕ) : IsGalois ℚ (KField m n) :=
  galois_of_splitting (KField m n)
    (Polynomial.IsSplittingField.splittingField (definingPolynomial m n))

private theorem inertia_pos {m n q : ℕ} (hq : q.Prime) : 0 < inertiaDegree m n q := by
  letI : IsGalois ℚ (KField m n) := galoisK m n
  letI : Fact q.Prime := ⟨hq⟩
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(q : ℤ)} : Ideal ℤ) (𝓞 (KField m n)) Gal(KField m n/ℚ)
  rw [IsGalois.card_aut_eq_finrank] at h
  have hp : 0 < Module.finrank ℚ (KField m n) := Module.finrank_pos
  apply Nat.pos_of_ne_zero
  intro hzero
  unfold inertiaDegree at hzero
  rw [hzero, mul_zero, mul_zero] at h
  exact hp.ne h

private def EulerDom (u v : ℂ) : Prop :=
  ∃ a : ℝ, v = (a : ℂ) ∧ ‖u - 1‖ ≤ a - 1

private theorem EulerDom.one : EulerDom 1 1 :=
  ⟨1, by simp, by simp⟩

private theorem norm_le_of_sub_one {u : ℂ} {a : ℝ} (h : ‖u - 1‖ ≤ a - 1) : ‖u‖ ≤ a := by
  have h' := norm_sub_norm_le u (1 : ℂ)
  rw [norm_one] at h'
  linarith

private theorem EulerDom.mul {u v w y : ℂ} (hu : EulerDom u v) (hw : EulerDom w y) :
    EulerDom (u * w) (v * y) := by
  obtain ⟨a, rfl, ha⟩ := hu
  obtain ⟨b, rfl, hb⟩ := hw
  refine ⟨a * b, (Complex.ofReal_mul a b).symm, ?_⟩
  calc
    ‖u * w - 1‖ = ‖(u - 1) * w + (w - 1)‖ := by
      rw [show u * w - 1 = (u - 1) * w + (w - 1) by ring]
    _ ≤ ‖(u - 1) * w‖ + ‖w - 1‖ := norm_add_le _ _
    _ ≤ (a - 1) * b + (b - 1) := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul ha (norm_le_of_sub_one hb) (norm_nonneg _)
        ((norm_nonneg _).trans ha)) hb
    _ = a * b - 1 := by ring

private theorem EulerDom.pow {u v : ℂ} (hu : EulerDom u v) (n : ℕ) :
    EulerDom (u ^ n) (v ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using EulerDom.one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hu

private theorem EulerDom.geometric {u : ℂ} {x : ℝ} (hu : ‖u‖ ≤ x) (hx : x < 1) :
    EulerDom (1 - u)⁻¹ (1 - (x : ℂ))⁻¹ := by
  have hd : 1 - x ≤ ‖1 - u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at h
    linarith
  have hp := sub_pos.mpr hx
  have hne : 1 - u ≠ 0 := norm_pos_iff.mp (hp.trans_le hd)
  refine ⟨(1 - x)⁻¹, by rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one], ?_⟩
  calc
    ‖(1 - u)⁻¹ - 1‖ = ‖u‖ / ‖1 - u‖ := by
      rw [show (1 - u)⁻¹ - 1 = u / (1 - u) by field_simp <;> ring, norm_div]
    _ ≤ x / (1 - x) := div_le_div₀ ((norm_nonneg _).trans hu) hu hp hd
    _ = (1 - x)⁻¹ - 1 := by field_simp <;> ring

private theorem euler_factor_dom {m n : ℕ}
    {σ : ℝ} (hσ : 1 < σ) {z : ℂ} (hz : σ ≤ z.re) (q : ℕ) :
    EulerDom (eulerFactor m n q z) (eulerFactor m n q (σ : ℂ)) := by
  by_cases hq : q.Prime
  · let a := -(inertiaDegree m n q : ℝ) * Real.log (q : ℝ)
    have hf : 0 < (inertiaDegree m n q : ℝ) := by
      exact_mod_cast (inertia_pos (m := m) (n := n) hq)
    have hl : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    have ha : a < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hf) hl
    have hx : Real.exp (a * σ) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha (zero_lt_one.trans hσ))
    have hu : ‖Complex.exp ((a : ℂ) * z)‖ ≤ Real.exp (a * σ) := by
      rw [Complex.norm_exp, Real.exp_le_exp, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonpos_left hz ha.le
    simpa only [eulerFactor, if_pos hq, a, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_natCast, inv_pow] using
      (EulerDom.geometric hu hx).pow (primesAbove m n q)
  · simpa only [eulerFactor, if_neg hq] using EulerDom.one

private theorem finite_dom {f g : ℕ → ℂ} (h : ∀ q, EulerDom (f q) (g q))
    (S : Finset ℕ) : EulerDom (∏ q ∈ S, f q) (∏ q ∈ S, g q) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using EulerDom.one
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    exact (h q).mul ih

private theorem finite_error_dom {f g : ℕ → ℂ} (h : ∀ q, EulerDom (f q) (g q))
    {S T : Finset ℕ} (hst : S ⊆ T) :
    dist (∏ q ∈ T, f q) (∏ q ∈ S, f q) ≤ dist (∏ q ∈ T, g q) (∏ q ∈ S, g q) := by
  obtain ⟨a, ha, hda⟩ := finite_dom h (T \ S)
  obtain ⟨b, hb, hdb⟩ := finite_dom h S
  rw [← Finset.prod_sdiff (f := f) hst, ← Finset.prod_sdiff (f := g) hst, ha, hb,
    dist_eq_norm, dist_eq_norm]
  have hr : (a : ℂ) * (b : ℂ) - (b : ℂ) = (((a - 1) * b : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hm (u v : ℂ) : u * v - v = (u - 1) * v := by ring
  rw [hr, Complex.norm_real, Real.norm_eq_abs, hm, norm_mul]
  exact (mul_le_mul hda (norm_le_of_sub_one hdb) (norm_nonneg _)
    ((norm_nonneg _).trans hda)).trans (le_abs_self _)

private theorem prod_error_dom {f g : ℕ → ℂ} (h : ∀ q, EulerDom (f q) (g q))
    {F G : ℂ} (hf : HasProd f F) (hg : HasProd g G) (S : Finset ℕ) :
    dist F (∏ q ∈ S, f q) ≤ dist G (∏ q ∈ S, g q) := by
  have hf' : Tendsto (fun T : Finset ℕ => ∏ q ∈ T, f q) atTop (𝓝 F) := hf
  have hg' : Tendsto (fun T : Finset ℕ => ∏ q ∈ T, g q) atTop (𝓝 G) := hg
  refine le_of_tendsto_of_tendsto (hf'.dist tendsto_const_nhds) (hg'.dist tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop S] with T hT
  exact finite_error_dom h hT

/-- Every closed half-plane strictly to the right of 1 admits a single real majorant. -/
theorem euler_uniform_halfplane {m n : ℕ} {Z : ℂ → ℂ}
    (h : ∀ z : ℂ, 1 < z.re → HasProd (fun q => eulerFactor m n q z) (Z z))
    {σ : ℝ} (hσ : 1 < σ) :
    TendstoUniformlyOn (fun S : Finset ℕ => fun z => ∏ q ∈ S, eulerFactor m n q z)
      Z atTop {z : ℂ | σ ≤ z.re} := by
  have hr := h (σ : ℂ) (by simpa only [Complex.ofReal_re] using hσ)
  have ht : Tendsto (fun S : Finset ℕ => ∏ q ∈ S, eulerFactor m n q (σ : ℂ))
      atTop (𝓝 (Z (σ : ℂ))) := hr
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with S hS
  intro z hz
  change σ ≤ z.re at hz
  rw [dist_comm] at hS
  exact lt_of_le_of_lt (prod_error_dom (euler_factor_dom (m := m) (n := n) hσ hz)
    (h z (hσ.trans_le hz)) hr S) hS

theorem euler_uniform_of_pointwise {m n : ℕ}
    (h : ∀ z : ℂ, 1 < z.re → HasProd (fun q => eulerFactor m n q z)
      (NumberField.dedekindZeta (KField m n) z)) : E08_EulerProduct m n := by
  unfold E08_EulerProduct
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  obtain ⟨σ, hσ, hσz⟩ := exists_between (show 1 < z.re from hz)
  refine ⟨{w : ℂ | σ ≤ w.re}, ?_, euler_uniform_halfplane (m := m) (n := n) h hσ⟩
  exact mem_nhdsWithin_of_mem_nhds
    ((Complex.continuous_re.tendsto z) (Ici_mem_nhds hσz))

end FrontierPrime.Expanded
