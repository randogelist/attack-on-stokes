import CXFourthConverse.Contour.Spine.Rectangle
import CXFourthConverse.Contour.Spine.ResidueSum
import CXFourthConverse.Contour.Spine.Edges
import CXFourthConverse.Contour.Spine.Heights

/-!
The bottom side is traversed to the right, the top to the left.
Take the imaginary part before dividing by 2π. Both elementary
residues survive in the primitive and disappear in its second difference.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open Filter RHRed
open scoped Topology

def correction (H : Heights) (n k : ℕ) : ℝ :=
  ((hor n k (H.val k)).im - (hor n k (-(H.val k))).im +
    (ver n (left k) (H.val k)).re) / (2 * Real.pi)

private theorem normalize (n : ℕ) (T : ℝ) :
    ver n 2 T = (2 * Real.pi : ℂ) * vertical n T := by
  have hv : vertical n T = (1 / (2 * Real.pi) : ℂ) * ver n 2 T := rfl
  have hπ : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [hv, ← mul_assoc, one_div, mul_inv_cancel₀ hπ, one_mul]

private theorem vertical_residues (S : Supply) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ht : 2 ≤ S.H.val k) :
    (vertical n (S.H.val k)).re = (∑ p ∈ poles k (S.H.val k) ht, residue n p).re +
      correction S.H n k := by
  have h := rectangle n k hn hk (S.H.val k) ht (S.free k)
  rw [normalize] at h
  have hi := congrArg Complex.im h
  simp [Complex.mul_im, Complex.mul_re] at hi ⊢
  unfold correction
  field_simp [Real.pi_ne_zero]
  linear_combination hi

theorem finite_defect (S : Supply) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    chosenDefect S.H k n = -(zD 0).re * (n:ℝ) + (zD (-1)).re + correction S.H n k := by
  have ht : 2 ≤ S.H.val k := by
    linarith only [S.H.lower k, Nat.cast_nonneg (α := ℝ) k]
  have h₁ := vertical_residues S n k hn hk ht
  have h₂ := residue_sum n k hn (S.H.val k) ht
  have hc : (∑ p ∈ strip (S.H.val k) ht, primitiveTerm n p) = chosenBox S.H n k := rfl
  rw [hc] at h₂
  unfold chosenDefect
  linarith only [h₁,h₂]

private theorem correction_tendsto (S : Supply) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (correction S.H n) atTop (𝓝 0) := by
  obtain ⟨hb,ht,hw⟩ := edges S.H S.upper S.B S.nonneg S.small S.bound n hn
  have htop := (Complex.continuous_im.tendsto _).comp ht
  have hbot := (Complex.continuous_im.tendsto _).comp hb
  have hwest := (Complex.continuous_re.tendsto _).comp hw
  change Tendsto (fun k : ℕ =>
    ((hor n k (S.H.val k)).im - (hor n k (-(S.H.val k))).im +
      (ver n (left k) (S.H.val k)).re) / (2 * Real.pi)) atTop (𝓝 (0 : ℝ))
  simpa only [Function.comp_def, Complex.zero_im, Complex.zero_re,
    sub_zero, add_zero, zero_div] using
    (((htop.sub hbot).add hwest).div_const (2 * Real.pi))

/-- The selected heights and the integer heights give the same limiting defect. -/
theorem residual_eq (n : ℕ) (hn : 1 ≤ n) :
    residual n = -(zD 0).re * (n:ℝ) + (zD (-1)).re := by
  obtain ⟨S⟩ := supply
  apply tendsto_nhds_unique (chosenDefect_tendsto S.H n hn)
  have hc := (correction_tendsto S n hn).const_add (-(zD 0).re * (n:ℝ) + (zD (-1)).re)
  rw [add_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  exact (finite_defect S n k hn hk).symm

theorem integrated_formula (n : ℕ) (hn : 1 ≤ n) :
    primeSum n = (n:ℝ)^2/2 - (zD 0).re*n - zeroValue n + (zD (-1)).re - trivialValue n := by
  have h := residual_eq n hn
  unfold residual at h
  linarith only [h]

theorem tent_formula : TentFormula :=
  tent_iff_affine.mpr ⟨(zD 0).re, (zD (-1)).re, integrated_formula⟩

theorem cofinal_tent_shift : CofinalTentShift :=
  cofinal_iff_tent.mpr tent_formula

theorem integer_tent_limit (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (tentError n) atTop (𝓝 0) :=
  cofinal_iff_full_limit.mp cofinal_tent_shift n hn

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour
end
