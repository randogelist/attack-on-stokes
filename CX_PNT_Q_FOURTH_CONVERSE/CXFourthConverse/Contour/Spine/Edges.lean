import CXFourthConverse.Contour.Spine.Basic

/-! A sublinear bound for the logarithmic derivative on the three moving
edges suffices. Both factors in the Perron denominator have norm at least k. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open Filter
open scoped Topology

private theorem edge_geometry {k : ℕ} {T : ℝ} {s : ℂ}
    (hk : (1 : ℝ) ≤ k) (hT : (k : ℝ) ≤ T)
    (hs : horizontal k T s ∨ western k T s) :
    s.re ≤ 2 ∧ (k : ℝ) ≤ ‖s‖ ∧ (k : ℝ) ≤ ‖s+1‖ := by
  rcases hs with hs | hs
  · have hi : (k : ℝ) ≤ |s.im| := hT.trans_eq hs.2.2.symm
    refine ⟨hs.2.1, hi.trans (Complex.abs_im_le_norm s), ?_⟩
    refine le_trans ?_ (Complex.abs_im_le_norm (s+1))
    simpa only [Complex.add_im, Complex.one_im, add_zero] using hi
  · have hr := hs.1
    unfold left at hr
    refine ⟨by linarith only [hk, hr], ?_, ?_⟩
    · refine le_trans ?_ (Complex.abs_re_le_norm s)
      linarith only [hk, hr, neg_le_abs s.re]
    · refine le_trans ?_ (Complex.abs_re_le_norm (s+1))
      rw [Complex.add_re, Complex.one_re]
      linarith only [hk, hr, neg_le_abs (s.re + 1)]

private theorem edge_integral_bound {n k : ℕ} {T M a b : ℝ} (z : ℝ → ℂ)
    (hn : 1 ≤ n) (hk : (1 : ℝ) ≤ k) (hT : (k : ℝ) ≤ T) (hM : 0 ≤ M)
    (h : ∀ s : ℂ, horizontal k T s ∨ western k T s → ‖zD s‖ ≤ M)
    (hab : a ≤ b) (hlen : b - a ≤ 8 * (k : ℝ))
    (hz : ∀ t ∈ Set.Ioc a b, horizontal k T (z t) ∨ western k T (z t)) :
    ‖∫ t in a..b, integrand n (z t)‖ ≤ (8 * (n : ℝ)^3) * (M / (k : ℝ)) := by
  have hk' : 0 < (k : ℝ) := zero_lt_one.trans_le hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (M * (n : ℝ)^3 / (k : ℝ) / (k : ℝ)) * |b - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      have hs := hz t ht
      obtain ⟨hr, h₀, h₁⟩ := edge_geometry hk hT hs
      have hp : ‖(n : ℂ) ^ (z t + 1)‖ ≤ (n : ℝ)^3 := by
        rw [Complex.norm_natCast_cpow_of_pos hn, Complex.add_re, Complex.one_re,
          ← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hn'
        norm_num <;> linarith only [hr]
      rw [integrand, norm_div, norm_div, norm_mul, norm_neg]
      refine div_le_div₀ (by positivity) ?_ hk' h₁
      refine div_le_div₀ (by positivity) ?_ hk' h₀
      exact mul_le_mul (h _ hs) hp (norm_nonneg _) hM
    _ ≤ (M * (n : ℝ)^3 / (k : ℝ) / (k : ℝ)) * (8 * (k : ℝ)) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = _ := by field_simp <;> ring

theorem edges (H : Heights) (hu : ∀ k : ℕ, H.val k ≤ (k : ℝ) + 3)
    (B : ℕ → ℝ) (hb : ∀ k, 0 ≤ B k)
    (hl : Tendsto (fun k : ℕ => B k / (k : ℝ)) atTop (𝓝 0))
    (h : ∀ k : ℕ, 1 ≤ k → ∀ s : ℂ,
      horizontal k (H.val k) s ∨ western k (H.val k) s → ‖zD s‖ ≤ B k)
    (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun k => hor n k (-(H.val k))) atTop (𝓝 0) ∧
    Tendsto (fun k => hor n k (H.val k)) atTop (𝓝 0) ∧
    Tendsto (fun k => ver n (left k) (H.val k)) atTop (𝓝 0) := by
  have hT (k : ℕ) : (k : ℝ) ≤ H.val k := by linarith only [H.lower k]
  have hpos (k : ℕ) : 0 ≤ H.val k := (Nat.cast_nonneg (α := ℝ) k).trans (hT k)
  have hlim : Tendsto (fun k : ℕ => (8 * (n : ℝ)^3) * (B k / (k : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.const_mul (8 * (n : ℝ)^3)
  have hh (t : ℕ → ℝ) (ht : ∀ k, |t k| = H.val k) :
      Tendsto (fun k => hor n k (t k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold hor
    refine edge_integral_bound (fun x => (x : ℂ) + (t k : ℂ) * Complex.I)
      hn hk' (hT k) (hb k) (h k hk) ?_ ?_ ?_
    · unfold left
      linarith only [hk']
    · unfold left
      linarith only [hk']
    · intro x hx
      apply Or.inl
      simp only [horizontal, Complex.add_re, Complex.add_im, Complex.mul_I_re,
        Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
      exact ⟨hx.1.le, hx.2, ht k⟩
  refine ⟨hh (fun k => -(H.val k)) (fun k => by rw [abs_neg, abs_of_nonneg (hpos k)]),
    hh H.val (fun k => abs_of_nonneg (hpos k)), ?_⟩
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold ver
  refine edge_integral_bound (fun t => (left k : ℂ) + (t : ℂ) * Complex.I)
    hn hk' (hT k) (hb k) (h k hk) ?_ ?_ ?_
  · linarith only [hpos k]
  · linarith only [hk', hu k]
  · intro t ht
    have ht' : |t| ≤ H.val k := abs_le.mpr ⟨ht.1.le, ht.2⟩
    apply Or.inr
    simp only [western, Complex.add_re, Complex.add_im, Complex.mul_I_re,
      Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
    exact ⟨True.intro, ht'⟩

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

end
