
import Spine.Bridges.FourierProduct
import Mathlib.Analysis.Real.Pi.Bounds

namespace AttackOnStokes.Bridges.SobolevProduct

noncomputable section
open MeasureTheory Set FourierProduct FourierShell
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {m : Measure H} [SFinite m] [m.IsAddRightInvariant] [m.IsAddLeftInvariant] [m.IsNegInvariant]

/-- At Sobolev order e/2, the amplitude weight is ρ^(e/2). -/
def factor (e : ℕ) (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (u^e))

def energy (m : Measure H) (ρ : H → ℝ) (e : ℕ) (f : H → ℝ≥0∞) :=
  ∫⁻ x, (factor e (ρ x)*f x)^2 ∂m

def envelope (m : Measure H) (f g : H → ℝ≥0∞) (z : H) := ∫⁻ x, f x * g (z-x) ∂m

private theorem factor_le {y x A : ℝ} (e : ℕ) (hA : 0 ≤ A) (hx : 0 ≤ x) (h : x ≤ A*y) :
    factor e x ≤ factor e A * factor e y := by
  rw [factor,factor,factor,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← Real.sqrt_mul (pow_nonneg hA _),← mul_pow]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (pow_le_pow_left₀ hx h e))

omit [NormedAddCommGroup H] [BorelSpace H] [SecondCountableTopology H] [SFinite m] [m.IsAddRightInvariant] [m.IsAddLeftInvariant] [m.IsNegInvariant] in
private theorem compare (ρ σ : H → ℝ) (e : ℕ) (A : ℝ) (hA : 0 ≤ A) (hρ : ∀ x, 0 ≤ ρ x)
    (h : ∀ x, ρ x ≤ A*σ x) (f : H → ℝ≥0∞) :
    energy m ρ e f ≤ factor e A ^ 2 * energy m σ e f := by
  rw [energy,energy,← lintegral_const_mul' _ _ (by unfold factor; finiteness : factor e A ^2 ≠ ⊤)]
  apply lintegral_mono; intro x
  calc
    _ ≤ (factor e A * factor e (σ x) * f x)^2 := pow_le_pow_left' (mul_le_mul_left (factor_le e hA (hρ x) (h x)) _) 2
    _ = _ := by ring

/-- Two physical and dyadic radius comparisons transfer the critical
convolution estimate, with a single finite constant for all input fields. -/
theorem critical (d : ℕ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (growth : ∀ j, m {x | shell x ≤ j} ≤ C*shellEnergy (d+2) j)
    (ρ : H → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (upper : ∀ x, ρ x ≤ A*radius (shell x)) (lower : ∀ x, radius (shell x) ≤ B*ρ x) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f g : H → ℝ≥0∞, Measurable f → Measurable g →
      energy m ρ d (envelope m f g) ≤ K * energy m ρ (d+1) f * energy m ρ (d+1) g := by
  let D := 9*(C*ENNReal.ofReal ((2:ℝ)^(d+2)) + C*ENNReal.ofReal ((2:ℝ)^(d+2)) + C*ENNReal.ofReal ((2:ℝ)^(d+1)))
  let E := factor d A ^2
  let L := factor (d+1) B^2
  refine ⟨E*D*L*L,by unfold E D L factor; finiteness,?_⟩
  intro f g hf hg
  have inv (v : H → ℝ≥0∞) := compare (m:=m) (fun x => radius (shell x)) ρ (d+1) B hB (fun _ => (radius_pos _).le) lower v
  have h := criticalProduct d C growth hf hg
  change energy m (fun x => radius (shell x)) d (envelope m f g) ≤ D *
    energy m (fun x => radius (shell x)) (d+1) f * energy m (fun x => radius (shell x)) (d+1) g at h
  calc
    _ ≤ E * energy m (fun x => radius (shell x)) d (envelope m f g) :=
      compare ρ _ d A hA hρ upper _
    _ ≤ E * (D*(L*energy m ρ (d+1) f)*(L*energy m ρ (d+1) g)) :=
      mul_le_mul_right (h.trans (mul_le_mul' (mul_le_mul_right (inv f) D) (inv g))) _
    _ = _ := by ring

/-- The nonperiodic inhomogeneous symbol on actual Fourier frequencies. -/
def bessel {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) := Real.sqrt (1 + 4*Real.pi^2*‖x‖^2)

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem shell_one (x : H) : 1 ≤ radius (shell x) := one_le_pow₀ (by norm_num : (1:ℝ)≤2)

private theorem bessel_bounds {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    bessel x ≤ (1+2*Real.pi)*radius (shell x) ∧ radius (shell x) ≤ 2*bessel x := by
  have hn := (shell_le_iff x _).mp le_rfl
  have hrad := shell_one x
  have hπ := Real.pi_gt_three
  have h0 := norm_nonneg x
  have hg : 1 ≤ bessel x := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg (Real.pi*‖x‖)])
  have hz : ‖x‖ ≤ bessel x := (Real.le_sqrt h0 (by positivity)).mpr (by
    nlinarith [mul_nonneg (show 0 ≤ 4*Real.pi^2-1 by nlinarith [sq_nonneg (Real.pi-3)]) (sq_nonneg ‖x‖)])
  constructor
  · have hb : bessel x ≤ 1+2*Real.pi*‖x‖ := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_nonneg Real.pi_pos.le h0]⟩
    exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*Real.pi by positivity)])
  · exact (radius_le x).trans (mul_le_mul_of_nonneg_left (max_le hg hz) (by norm_num))

theorem euclidean (d : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f g : EuclideanSpace ℝ (Fin (d+2)) → ℝ≥0∞, Measurable f → Measurable g →
      energy volume bessel d (envelope volume f g) ≤ K * energy volume bessel (d+1) f * energy volume bessel (d+1) g := by
  obtain ⟨C,hC,h⟩ := euclidean_growth d
  exact critical d C hC h bessel (fun _ => Real.sqrt_nonneg _) _ _ (by positivity) (by norm_num)
    (fun x => (bessel_bounds x).1) (fun x => (bessel_bounds x).2)


/-- The nonzero lattice uses its Euclidean Laplacian eigenvalue rather than
the auxiliary box norm used to count shells. Fill the missing zero mode with
weight one, which preserves the homogeneous norm of every mean-zero input. -/
def latticeRadius {n : ℕ} (homogeneous : Bool) (x : Fin n → ℤ) : ℝ :=
  if homogeneous ∧ x ≠ 0 then Real.sqrt (4*Real.pi^2*∑ i, (x i : ℝ)^2)
  else Real.sqrt (1 + 4*Real.pi^2*∑ i, (x i : ℝ)^2)

private theorem lattice_bounds {n : ℕ} (homogeneous : Bool) (x : Fin n → ℤ) :
    latticeRadius homogeneous x ≤ (1+2*Real.pi*(n+1))*radius (shell x) ∧
      radius (shell x) ≤ 2*latticeRadius homogeneous x := by
  let R := radius (shell x)
  let U := ∑ i, (x i : ℝ)^2
  have hr : 1 ≤ R := shell_one x
  have hπ := Real.pi_gt_three
  have hx (i : Fin n) : |(x i : ℝ)| ≤ R := by
    simpa only [Int.norm_eq_abs] using (norm_le_pi_norm x i).trans ((shell_le_iff x _).mp le_rfl)
  have hU : U ≤ (n:ℝ)*R^2 := by
    calc
      _ ≤ ∑ i : Fin n, R^2 := Finset.sum_le_sum (fun i _ => by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2)
      _ = _ := by simp
  have hs : ∀ i, (x i : ℝ)^2 ≤ U := fun i =>
    Finset.single_le_sum (fun j _ => sq_nonneg (x j : ℝ)) (Finset.mem_univ i)
  have pos : 0 ≤ U := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have low : 1 ≤ 4*Real.pi^2 := by nlinarith [sq_nonneg (Real.pi-3)]
  have uu : U ≤ 4*Real.pi^2*U := le_mul_of_one_le_left pos low
  have bound : 1+4*Real.pi^2*U ≤ ((1+2*Real.pi*(n+1))*R)^2 := by
    have e : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
    have h := mul_le_mul_of_nonneg_left (hU.trans (mul_le_mul_of_nonneg_right e (sq_nonneg _))) (show 0 ≤ 4*Real.pi^2 by positivity)
    have h1 : 1 ≤ R^2 := one_le_pow₀ hr
    nlinarith only [h,h1,mul_nonneg (show 0 ≤ 4*Real.pi*((n:ℝ)+1) by positivity) (sq_nonneg R)]
  have h1 : 1 ≤ latticeRadius homogeneous x := by
    unfold latticeRadius
    split
    · rename_i h
      obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h'; exact h.2 (funext h')
      have hi' : (1:ℝ) ≤ (x i : ℝ)^2 := by
        have hsq : (1:ℤ) ≤ (x i)^2 := by have := sq_pos_of_ne_zero hi; omega
        exact_mod_cast hsq
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [hs i])
    · exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hn : ‖x‖ ≤ latticeRadius homogeneous x := by
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans h1)).mpr; intro i
    rw [Int.norm_eq_abs]; unfold latticeRadius
    split
    · exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; exact (hs i).trans uu)
    · exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; linarith [hs i])
  refine ⟨?_,(radius_le x).trans (mul_le_mul_of_nonneg_left (max_le h1 hn) (by norm_num))⟩
  have positive : 0 ≤ (1+2*Real.pi*(n+1))*R := mul_nonneg (by positivity) (zero_le_one.trans hr)
  unfold latticeRadius; split
  · exact Real.sqrt_le_iff.mpr ⟨positive,(by linarith : 4*Real.pi^2*U ≤ 1+4*Real.pi^2*U) |>.trans bound⟩
  · exact Real.sqrt_le_iff.mpr ⟨positive,bound⟩

/-- At every n≥2 the counting-measure convolution has the physical
inhomogeneous and mean-zero homogeneous critical spatial bound. -/
theorem periodic (d : ℕ) (homogeneous : Bool) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f g : (Fin (d+2) → ℤ) → ℝ≥0∞, Measurable f → Measurable g →
      energy Measure.count (latticeRadius homogeneous) d (envelope Measure.count f g) ≤
        K * energy Measure.count (latticeRadius homogeneous) (d+1) f * energy Measure.count (latticeRadius homogeneous) (d+1) g := by
  obtain ⟨C,hC,h⟩ := lattice_growth d
  exact critical d C hC h (latticeRadius homogeneous) (fun x => by unfold latticeRadius; split <;> exact Real.sqrt_nonneg _)
    _ _ (by positivity) (by norm_num) (fun x => (lattice_bounds homogeneous x).1) (fun x => (lattice_bounds homogeneous x).2)

#print axioms periodic

#print axioms euclidean

end
end AttackOnStokes.Bridges.SobolevProduct
