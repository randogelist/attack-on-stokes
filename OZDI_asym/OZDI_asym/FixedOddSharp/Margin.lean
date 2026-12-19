import OZDI_asym.FixedOddSharp.Cap
import OZDI_asym.FixedOddSharp.Ratio
import OZDI_asym.FixedOddSharp.Tail

/-! Raise the height bound without changing the order, degree or margin. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

/-- All tests of positive total degree in the specified height box pass. -/
def ClearsAt (n : ℕ) (H : ℝ) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℤ, 0 < P.totalDegree → P.totalDegree ≤ degreeCap n →
    (∀ d ∈ P.support, |((P.coeff d : ℤ) : ℝ)| ≤ H) →
    (2 / 5 : ℝ) * scale n < ‖MvPolynomial.aeval (consecutive n) P‖

theorem clearsAt_antitone (n : ℕ) (u v : ℝ) (huv : u ≤ v) :
    ClearsAt n v → ClearsAt n u := by
  intro hv P hp hd hcoeff
  exact hv P hp hd (fun d h => (hcoeff d h).trans huv)

private theorem degree_two_vars (d : Fin 2 →₀ ℕ) :
    (d.sum fun _ e => e) = deg2 d := by
  rw [Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two, deg2]

private theorem sharp_polynomial (u : Fin 2 → ℂ) (X r H : ℝ) (D : ℕ)
    (h₀ : ‖u 0‖ = X) (h₁ : ‖u 1‖ = X * r)
    (hr : 10 ≤ r) (hrX : r ≤ X) (hD : r ^ D ≤ X)
    (hH : 0 ≤ H) (hsmall : H ≤ X / 2) (hgap : H + 7 / 16 ≤ r - 1)
    (P : MvPolynomial (Fin 2) ℤ) (hp : 0 < P.totalDegree)
    (hdeg : P.totalDegree ≤ D) (hcoeff : ∀ d ∈ P.support, |((P.coeff d : ℤ) : ℝ)| ≤ H) :
    (7 / 16 : ℝ) * X ≤ ‖MvPolynomial.aeval u P‖ := by
  have hr1 : 1 < r := by linarith only [hr]
  have hx1 := hr1.trans_le hrX
  have hx : 0 < X := zero_lt_one.trans hx1
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hw (d : Fin 2 →₀ ℕ) (_hd : d ∈ P.support) : 0 < weight X r d :=
    mul_pos (pow_pos hx _) (pow_pos hr0 _)
  have hbound (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) : deg2 d ≤ D := by
    rw [← degree_two_vars]
    exact (MvPolynomial.le_totalDegree hd).trans hdeg
  have hpos : ∃ d ∈ P.support, 0 < deg2 d := by
    by_contra he
    apply not_le_of_gt hp
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le ?_
    intro d hd
    rw [degree_two_vars]
    exact le_of_not_gt fun h => he ⟨d, hd, h⟩
  obtain ⟨i, hi, hdi⟩ := hpos
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine sharp_dominant_sum P.support (weight X r)
    (fun d => algebraMap ℤ ℂ (P.coeff d) * ∏ j, u j ^ d j) r H X
    hr1 hH hsmall hgap hw ?_ ?_ (fun d _ => weight_cases X r hr1 hrX d)
    i hi (weight_ge X r hx1.le hr1 i hdi) hx1 hr
  · intro d hd e he hne
    exact weights_separated X r D hx hr1 hD d e (hbound d hd) (hbound e he) hne
  · intro d hd
    have hc : (1 : ℝ) ≤ |((P.coeff d : ℤ) : ℝ)| := by
      have ha : (0 : ℤ) < |P.coeff d| := abs_pos.mpr (MvPolynomial.mem_support_iff.mp hd)
      have hi' : (1 : ℤ) ≤ |P.coeff d| := by omega
      exact_mod_cast hi'
    have hterm (c : ℤ) :
        ‖algebraMap ℤ ℂ c * ∏ j, u j ^ d j‖ = |(c : ℝ)| * weight X r d := by
      rw [show algebraMap ℤ ℂ c = (c : ℂ) by simp, Fin.prod_univ_two,
        Complex.norm_mul, Complex.norm_intCast, Complex.norm_mul, Complex.norm_pow,
        Complex.norm_pow, h₀, h₁, mul_pow, weight, deg2, pow_add]
      ring
    rw [hterm]
    exact ⟨le_mul_of_one_le_left (hw d hd).le hc,
      mul_le_mul_of_nonneg_right (hcoeff d hd) (hw d hd).le⟩

/-- The order and margin from the first fixed-odd theorem persist up to height n/2 − 1. -/
theorem sharp_margin (n : ℕ) (hn : 20 ≤ n) : ClearsAt n ((n : ℝ) / 2 - 1) := by
  intro P hp hdeg hcoeff
  obtain ⟨hx, hd, hr, hu, _⟩ := ratio_bounds n hn
  have hn' : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcap : degreeCap n ≠ 0 := by
    have h := cap_two n hn
    omega
  have hnx : (n : ℝ) ≤ size n :=
    (le_self_pow₀ (show (1 : ℝ) ≤ n by linarith only [hn']) hcap).trans hd
  have hD : (size (n + 1) / size n) ^ degreeCap n ≤ size n :=
    (pow_le_pow_left₀ (zero_lt_one.trans hr).le hu _).trans hd
  have h₁ : ‖consecutive n 1‖ = size n * (size (n + 1) / size n) := by
    change size (n + 1) = _
    rw [mul_comm, div_mul_cancel₀ _ hx.ne']
  have hlo := (abs_lt.mp (sharp_ratio n hn)).1
  have hr10 : 10 ≤ size (n + 1) / size n := by linarith only [hlo, hn']
  have hb := sharp_polynomial (consecutive n) (size n) (size (n + 1) / size n)
    ((n : ℝ) / 2 - 1) (degreeCap n) rfl h₁ hr10 (hu.trans hnx) hD
    (by linarith only [hn']) (by linarith only [hnx]) (by linarith only [hlo])
    P hp hdeg hcoeff
  linarith only [hb, (size_bounds n hn).1, scale_pos n]

end Secondgen.Admission.FixedOdd

end
