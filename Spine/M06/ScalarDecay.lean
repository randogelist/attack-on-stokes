import Spine.M04.DualGP
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Cauchy

/-! Scalar comparison and finite-length completion. These are abstract
Hilbert/metric tools; they do not assert native NSE a priori bounds. -/
namespace AttackOnStokes
open Filter Set
open scoped Topology
noncomputable section

/-- Integrating-factor comparison on the closed half-line. -/
theorem scalarDecay_of_deriv_le (E : ℝ → ℝ) (k : ℝ)
    (hE : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ E t)
    (hder : ∀ t : ℝ, 0 ≤ t → deriv E t ≤ -k * E t) :
    ∀ t : ℝ, 0 ≤ t → E t ≤ E 0 * Real.exp (-k * t) := by
  let H : ℝ → ℝ := fun t => Real.exp (k * t) * E t
  have hdH (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt H (Real.exp (k * t) * (k * E t + deriv E t)) t := by
    have hexp : HasDerivAt (fun q : ℝ => Real.exp (k * q))
        (Real.exp (k * t) * k) t := by
      simpa using ((hasDerivAt_id t).const_mul k).exp
    convert hexp.mul (hE t ht).hasDerivAt using 1 <;> first | rfl | ring
  have hanti : AntitoneOn H (Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    · intro t ht
      exact (hdH t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hdH t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hdH t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [hder t (interior_subset ht)])
  intro t ht
  have hp : Real.exp (k * t) * E t ≤ E 0 := by
    simpa [H] using hanti (show (0 : ℝ) ∈ Ici 0 by simp)
      (Set.mem_Ici.mpr ht) ht
  have h := mul_le_mul_of_nonneg_left hp (Real.exp_pos (-k * t)).le
  have hcancel : Real.exp (-k * t) * Real.exp (k * t) = 1 := by
    rw [← Real.exp_add, show -k * t + k * t = 0 by ring, Real.exp_zero]
  calc
    E t = Real.exp (-k * t) * (Real.exp (k * t) * E t) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-k * t) * E 0 := h
    _ = E 0 * Real.exp (-k * t) := mul_comm _ _

variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y]

/-- Exponentially integrable derivative implies an explicit Cauchy tail.
    The estimate is proved by the real-variable norm fencing theorem. -/
theorem exponentialSpeed_tail (U : ℝ → X) (K α : ℝ)
    (hK : 0 ≤ K) (hα : 0 < α)
    (hU : ∀ t : ℝ, 0 ≤ t → HasDerivAt U (deriv U t) t)
    (hs : ∀ t : ℝ, 0 ≤ t → ‖deriv U t‖ ≤ K / 2 * Real.exp (-α * t))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    dist (U a) (U b) ≤ K / (2 * α) * Real.exp (-α * a) := by
  let B : ℝ → ℝ := fun t =>
    K / (2 * α) * (Real.exp (-α * a) - Real.exp (-α * t))
  have hB (t : ℝ) : HasDerivAt B (K / 2 * Real.exp (-α * t)) t := by
    have he : HasDerivAt (fun q : ℝ => Real.exp (-α * q))
        (Real.exp (-α * t) * (-α)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-α)).exp
    have hcoef : K / (2 * α) * α = K / 2 := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      calc
        K * (α⁻¹ * (2 : ℝ)⁻¹) * α =
            (K * (2 : ℝ)⁻¹) * (α⁻¹ * α) := by ac_rfl
        _ = K * (2 : ℝ)⁻¹ := by rw [inv_mul_cancel₀ (ne_of_gt hα), mul_one]
    have hderiv : K / (2 * α) * (-(Real.exp (-α * t) * (-α))) =
        K / 2 * Real.exp (-α * t) := by
      rw [mul_neg, neg_neg]
      calc
        K / (2 * α) * (Real.exp (-α * t) * α) =
            (K / (2 * α) * α) * Real.exp (-α * t) := by ac_rfl
        _ = K / 2 * Real.exp (-α * t) := by rw [hcoef]
    have hraw := (he.const_sub (Real.exp (-α * a))).const_mul (K / (2 * α))
    rw [hderiv] at hraw
    exact hraw
  have hdiff : ∀ t ∈ Icc a b,
      ContinuousWithinAt (fun q => U q - U a) (Icc a b) t := by
    intro t ht
    exact ((hU t (ha.trans ht.1)).sub_const (U a)).continuousAt.continuousWithinAt
  have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun q => U q - U a) (a := a) (b := b) (f' := deriv U)
    (B := B) (B' := fun t => K / 2 * Real.exp (-α * t))
    hdiff
    (fun t ht => ((hU t (ha.trans ht.1)).sub_const (U a)).hasDerivWithinAt)
    (by simp [B]) hB (fun t ht => hs t (ha.trans ht.1))
  have hb := hfence (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  rw [dist_comm, dist_eq_norm]
  exact hb.trans (by
    dsimp [B]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.exp_pos (-α * b)])

/-- Finite-length target hit, using integer certificate times.
    No compactness or pre-existing zero of graph is a premise. -/
theorem targetHit_of_exponentialBounds (graph : X → Y) (y : Y)
    (U : ℝ → X) (K α : ℝ) (hK : 0 ≤ K) (hα : 0 < α)
    (hg : Continuous graph)
    (hU : ∀ t : ℝ, 0 ≤ t → HasDerivAt U (deriv U t) t)
    (hr : ∀ t : ℝ, 0 ≤ t → ‖graph (U t) - y‖ ≤ K * Real.exp (-α * t))
    (hs : ∀ t : ℝ, 0 ≤ t → ‖deriv U t‖ ≤ K / 2 * Real.exp (-α * t)) :
    ∃ x : X, graph x = y := by
  have he : Tendsto (fun n : ℕ => Real.exp (-α * (n : ℝ))) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hα)).2
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have htail : Tendsto (fun n : ℕ => K / (2 * α) * Real.exp (-α * (n : ℝ)))
      atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => K / (2 * α)) atTop
        (𝓝 (K / (2 * α))) := tendsto_const_nhds
    simpa only [mul_zero] using hc.mul he
  have hC : CauchySeq (fun n : ℕ => U (n : ℝ)) := by
    apply cauchySeq_of_le_tendsto_0' (fun n : ℕ => K / (2 * α) * Real.exp (-α * (n : ℝ)))
    · intro n m hnm
      exact exponentialSpeed_tail U K α hK hα hU hs n m (by positivity)
        (by exact_mod_cast hnm)
    · exact htail
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  have hc : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
  have hupper : Tendsto (fun n : ℕ => K * Real.exp (-α * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.mul he
  have hlim : Tendsto (fun n : ℕ => ‖graph (U (n : ℝ)) - y‖)
      atTop (𝓝 ‖graph x - y‖) :=
    (((hg.continuousAt : ContinuousAt graph x).tendsto.comp hx).sub
      tendsto_const_nhds).norm
  have hle : ‖graph x - y‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' hlim hupper
      (fun n : ℕ => hr (n : ℝ) (Nat.cast_nonneg n))
  have hz : ‖graph x - y‖ = 0 := le_antisymm hle (norm_nonneg _)
  exact ⟨x, sub_eq_zero.mp (norm_eq_zero.mp hz)⟩

/-! WR05b: actual real Fourier-coefficient Stokes energy algebra.
Real and imaginary parts and vector components may be treated as
separate indices in the finite sum. Arbitrary nonnegative spectral
weights cover both homogeneous and inhomogeneous scales. The full
Fourier transform, infinite Hilbert completion and Bochner trace
realization are separate native obligations. -/
section FourierStokes
open scoped BigOperators

-- Only stylistic linters are disabled here to preserve the error tail.
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

/-- Exact square completion for an eigenmode of the Stokes operator.
The frequency eigenvalue l is nonnegative, including l=0. -/
theorem gghStokesMode_square (nu l y dy f : ℝ)
    (hf : dy + nu * l * y = f) :
    nu * (1+l) * (2*y*dy + nu*(l-1)*y^2) =
      f^2 - (f-nu*(1+l)*y)^2 := by
  rw [← hf]
  ring

theorem gghStokesMode_energy (nu l y dy f : ℝ)
    (hnu : 0 < nu) (hl : 0 ≤ l)
    (hf : dy + nu * l * y = f) :
    2*y*dy + nu*(1+l)*y^2 ≤
      2*nu*y^2 + nu⁻¹*(1+l)⁻¹*f^2 := by
  have hm : 0 < nu*(1+l) := mul_pos hnu (by linarith)
  have he := gghStokesMode_square nu l y dy f hf
  have hh : nu*(1+l)*(2*y*dy+nu*(l-1)*y^2) ≤ f^2 := by
    rw [he]
    linarith [sq_nonneg (f-nu*(1+l)*y)]
  have hdiv : 2*y*dy+nu*(l-1)*y^2 ≤ f^2/(nu*(1+l)) :=
    (le_div_iff₀ hm).2 (by linarith only [hh, show nu*(1+l)*(2*y*dy+nu*(l-1)*y^2) =
      (2*y*dy+nu*(l-1)*y^2)*(nu*(1+l)) by ring])
  have hquot : f^2/(nu*(1+l)) = nu⁻¹*(1+l)⁻¹*f^2 := by
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hquot] at hdiv
  calc
    2*y*dy+nu*(1+l)*y^2 =
        (2*y*dy+nu*(l-1)*y^2)+2*nu*y^2 := by ring
    _ ≤ nu⁻¹*(1+l)⁻¹*f^2+2*nu*y^2 :=
      add_le_add hdiv le_rfl
    _ = _ := by ring

/-- Finite Fourier/Sobolev energy, using weights w_i=(1+l_i)^s. -/
def gghSpectralEnergy {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (y : ι → ℝ) : ℝ :=
  ∑ i ∈ I, w i * (y i)^2

/-- The diagonal Stokes energy inequality with exact derivative of
the finite weighted coefficient sum. All Fourier coefficients obey
their actual scalar forced Stokes equation at the specified time. -/
theorem GGH_FINITE_SPECTRAL_STOKES_DIFFERENTIAL {ι : Type*}
    (I : Finset ι) (w l : ι → ℝ) (nu : ℝ) (hnu : 0 < nu)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hl : ∀ i ∈ I, 0 ≤ l i)
    (y dy f : ι → ℝ → ℝ) (t : ℝ)
    (hy : ∀ i ∈ I, HasDerivAt (y i) (dy i t) t)
    (hf : ∀ i ∈ I, dy i t + nu*l i*y i t = f i t) :
    ∃ d : ℝ,
      HasDerivAt (fun r => gghSpectralEnergy I w (fun i => y i r)) d t ∧
      d + nu*gghSpectralEnergy I (fun i => w i*(1+l i)) (fun i => y i t) ≤
        2*nu*gghSpectralEnergy I w (fun i => y i t) +
          nu⁻¹*gghSpectralEnergy I (fun i => w i*(1+l i)⁻¹) (fun i => f i t) := by
  classical
  let d : ℝ := ∑ i ∈ I, w i*(2*y i t*dy i t)
  refine ⟨d, ?_, ?_⟩
  · unfold gghSpectralEnergy
    have hterms : ∀ i ∈ I, HasDerivAt (fun r : ℝ => w i * (y i r)^2)
        (w i*(2*y i t*dy i t)) t := by
      intro i hi
      have hh := ((hy i hi).mul (hy i hi)).const_mul (w i)
      have hrew : w i*(dy i t*y i t + y i t*dy i t) =
          w i*(2*y i t*dy i t) := by ring
      rw [hrew] at hh
      simpa only [Pi.mul_apply, pow_two] using hh
    exact HasDerivAt.fun_sum hterms
  · have hs : (∑ i ∈ I, w i*(2*y i t*dy i t+nu*(1+l i)*(y i t)^2)) ≤
        ∑ i ∈ I, w i*(2*nu*(y i t)^2+nu⁻¹*(1+l i)⁻¹*(f i t)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (gghStokesMode_energy nu (l i) (y i t) (dy i t) (f i t) hnu (hl i hi) (hf i hi))
        (hw i hi)
    have hleft : d+nu*gghSpectralEnergy I (fun i => w i*(1+l i)) (fun i => y i t) =
        ∑ i ∈ I, w i*(2*y i t*dy i t+nu*(1+l i)*(y i t)^2) := by
      simp only [d, gghSpectralEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hright : 2*nu*gghSpectralEnergy I w (fun i => y i t) +
          nu⁻¹*gghSpectralEnergy I (fun i => w i*(1+l i)⁻¹) (fun i => f i t) =
        ∑ i ∈ I, w i*(2*nu*(y i t)^2+nu⁻¹*(1+l i)⁻¹*(f i t)^2) := by
      simp only [gghSpectralEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hleft, hright]
    exact hs

/-- The finite-horizon Stokes energy budget. D and G are the actual
accumulated dissipation and viscosity-weighted forcing primitives;
their derivative laws are explicit so this lemma also works prior
to importing the Bochner/interval integration realization. -/
theorem GGH_STOKES_INHOMOGENEOUS_ENERGY_BUDGET
    (Y Z F D G : ℝ → ℝ) (nu T : ℝ)
    (hnu : 0 < nu) (hT : 0 ≤ T)
    (hD0 : D 0 = 0) (hG0 : G 0 = 0)
    (hD : ∀ t ∈ Icc 0 T, HasDerivAt D (Z t) t)
    (hG : ∀ t ∈ Icc 0 T, HasDerivAt G (nu⁻¹*F t) t)
    (hY : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ Y t)
    (hDpos : ∀ t ∈ Icc 0 T, 0 ≤ D t)
    (hFpos : ∀ t ∈ Icc 0 T, 0 ≤ F t)
    (hlaw : ∀ t ∈ Icc 0 T,
      deriv Y t + nu*Z t ≤ 2*nu*Y t+nu⁻¹*F t) :
    ∀ t ∈ Icc 0 T,
      Y t+nu*D t ≤ Real.exp (2*nu*t)*(Y 0+G t) := by
  let H : ℝ → ℝ := fun t => Real.exp (-(2*nu)*t)*(Y t+nu*D t)-G t
  have hder (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt H (Real.exp (-(2*nu)*t) *
        (deriv Y t+nu*Z t-2*nu*(Y t+nu*D t))-nu⁻¹*F t) t := by
    have hexp : HasDerivAt (fun q : ℝ => Real.exp (-(2*nu)*q))
        (Real.exp (-(2*nu)*t)*(-(2*nu))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(2*nu))).exp
    convert (hexp.mul ((hY t ht).hasDerivAt.add ((hD t ht).const_mul nu))).sub (hG t ht)
      using 1 <;> try rfl
    simp only [Pi.add_apply] <;> ring
  have hanti : AntitoneOn H (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro t ht
      exact (hder t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hder t ht').deriv]
      have hp : 0 ≤ nu⁻¹*F t := mul_nonneg (inv_nonneg.mpr hnu.le) (hFpos t ht')
      have hnd : 0 ≤ (2*nu)*(nu*D t) :=
        mul_nonneg (by positivity) (mul_nonneg hnu.le (hDpos t ht'))
      have hinside : deriv Y t+nu*Z t-2*nu*(Y t+nu*D t) ≤ nu⁻¹*F t := by
        linarith only [hlaw t ht', hnd]
      have hfactor : Real.exp (-(2*nu)*t) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht'.1
      have ha := mul_le_mul_of_nonneg_left hinside (Real.exp_pos (-(2*nu)*t)).le
      have hb := mul_le_mul_of_nonneg_right hfactor hp
      linarith only [ha, hb]
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hh := hanti h0 ht ht.1
  dsimp [H] at hh
  rw [hD0,hG0] at hh
  simp only [mul_zero,add_zero,sub_zero,Real.exp_zero,one_mul] at hh
  have hle : Real.exp (-(2*nu)*t)*(Y t+nu*D t) ≤ Y 0+G t := by linarith
  have hc : Real.exp (2*nu*t)*Real.exp (-(2*nu)*t)=1 := by
    rw [← Real.exp_add, show 2*nu*t+(-(2*nu)*t)=0 by ring, Real.exp_zero]
  have h := mul_le_mul_of_nonneg_left hle (Real.exp_pos (2*nu*t)).le
  rw [← mul_assoc,hc,one_mul] at h
  exact h

/-- Construct the forced Fourier coefficient from the primitive of
the integrating-factor forcing, not from an assumed Stokes solution.
For continuous forcing the primitive is supplied by the fundamental
theorem of calculus in the future native integration adapter. -/
theorem GGH_STOKES_FORCED_MODE_CONSTRUCTION (nu l a : ℝ)
    (f P : ℝ → ℝ) (hP0 : P 0 = 0)
    (hP : ∀ t : ℝ, HasDerivAt P (Real.exp (nu*l*t)*f t) t) :
    ∃ y : ℝ → ℝ, y 0 = a ∧
      ∀ t : ℝ, HasDerivAt y (f t-nu*l*y t) t := by
  let y : ℝ → ℝ := fun t => Real.exp (-(nu*l)*t)*(a+P t)
  refine ⟨y, ?_, ?_⟩
  · simp [y,hP0]
  · intro t
    have hexp : HasDerivAt (fun q : ℝ => Real.exp (-(nu*l)*q))
        (Real.exp (-(nu*l)*t)*(-(nu*l))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(nu*l))).exp
    have hd := hexp.mul ((hP t).const_add a)
    have hc : Real.exp (-(nu*l)*t)*Real.exp (nu*l*t)=1 := by
      rw [← Real.exp_add, show -(nu*l)*t+nu*l*t=0 by ring, Real.exp_zero]
    convert hd using 1 <;> try rfl
    dsimp [y]
    calc
      f t-nu*l*(Real.exp (-(nu*l)*t)*(a+P t)) =
        (Real.exp (-(nu*l)*t)*Real.exp (nu*l*t))*f t+
          (Real.exp (-(nu*l)*t)*(-(nu*l)))*(a+P t) := by rw [hc]; ring
      _ = _ := by ring

end FourierStokes

end
end AttackOnStokes
