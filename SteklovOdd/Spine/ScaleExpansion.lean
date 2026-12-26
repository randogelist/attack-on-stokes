import Spine.ScaleKernel
import Spine.ScaleWeights
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Finite odd cosine expansion of the polynomial log kernels.
We first identify the negative derivative by a telescoping sine sum,
then fix the additive constant at π/2. -/

namespace SteklovOdd

private noncomputable def oddSine (s : ℝ) (i : ℕ) : ℝ :=
  Real.sin (((2 * i + 1 : ℕ) : ℝ) * s)

private theorem sine_shift_pair (s t : ℝ) :
    Real.sin (t - 2 * s) + 2 * Real.sin t + Real.sin (t + 2 * s) =
      4 * Real.cos s ^ 2 * Real.sin t := by
  rw [Real.sin_sub, Real.sin_add, Real.cos_two_mul]
  ring

private theorem oddSine_first (s : ℝ) :
    oddSine s 0 + oddSine s 1 = 4 * Real.cos s ^ 2 * oddSine s 0 := by
  have h := sine_shift_pair s s
  rw [show s - 2 * s = -s by ring, Real.sin_neg, show s + 2 * s = 3 * s by ring] at h
  norm_num [oddSine]
  linarith only [h]

private theorem oddSine_next (s : ℝ) (i : ℕ) :
    oddSine s i + 2 * oddSine s (i + 1) + oddSine s (i + 2) =
      4 * Real.cos s ^ 2 * oddSine s (i + 1) := by
  let t (j : ℕ) := ((2 * j + 1 : ℕ) : ℝ) * s
  have h₁ : t (i + 1) - 2 * s = t i := by
    simp only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h₂ : t (i + 1) + 2 * s = t (i + 2) := by
    simp only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h := sine_shift_pair s (t (i + 1))
  rw [h₁, h₂] at h
  exact h

private theorem scaleCoeff_telescope (N k : ℕ) (s : ℝ) :
    (∑ i ∈ Finset.range (k + 1), 2 * scaleCoeff (N + 1) i * oddSine s i) =
      oddSine s 0 + Real.cos s ^ 2 *
        (∑ i ∈ Finset.range (k + 1), 2 * scaleCoeff N i * oddSine s i) +
      (scaleCoeff N (k + 1) * oddSine s k - scaleCoeff N k * oddSine s (k + 1)) / 2 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, scaleCoeff_first]
    have h := congrArg (fun x => scaleCoeff N 0 * x) (oddSine_first s)
    linarith only [h]
  | succ k ih =>
    rw [Finset.sum_range_succ _ (k + 1), ih, Finset.sum_range_succ _ (k + 1),
      scaleCoeff_next N k]
    have h := congrArg (fun x => scaleCoeff N (k + 1) * x) (oddSine_next s k)
    linarith only [h]

private noncomputable def scaleSine (N : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, 2 * scaleCoeff N i * oddSine s i

private theorem scaleSine_step (N : ℕ) (s : ℝ) :
    scaleSine (N + 1) s = Real.sin s + Real.cos s ^ 2 * scaleSine N s := by
  have h := scaleCoeff_telescope N N s
  rw [Finset.sum_range_succ (fun i => 2 * scaleCoeff N i * oddSine s i) N,
    scaleCoeff_vanish (le_refl N), scaleCoeff_vanish (Nat.le_succ N)] at h
  have h₀ : oddSine s 0 = Real.sin s := by simp [oddSine]
  simpa only [scaleSine, h₀, mul_zero, zero_mul, add_zero, sub_zero, zero_div] using h

private theorem scaleSine_add (N : ℕ) (s : ℝ) :
    scaleSine (N + 1) s = scaleSine N s + Real.sin s * Real.cos s ^ (2 * N) := by
  induction N with
  | zero => simp [scaleSine_step, show scaleSine 0 s = 0 by simp [scaleSine]]
  | succ N ih =>
    have h := congrArg (fun x => Real.cos s ^ 2 * x) ih
    rw [Nat.mul_succ, pow_add]
    linarith only [h, scaleSine_step N s, scaleSine_step (N + 1) s]

private theorem kernel_sine_deriv (N : ℕ) (s : ℝ) :
    HasDerivAt (scaleKernel N) (-scaleSine N s) s := by
  induction N with
  | zero =>
    rw [show scaleKernel 0 = fun _ => 0 by funext x; simp [scaleKernel]]
    simpa [scaleSine] using (hasDerivAt_const (x := s) (c := (0 : ℝ)))
  | succ N ih =>
    have hn : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have he : -(Real.sin s * Real.cos s ^ (2 * N)) =
        (((2 * N + 1 : ℕ) : ℝ) * Real.cos s ^ (2 * N + 1 - 1) * -Real.sin s) /
          ((2 * N + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hn, Nat.add_sub_cancel]
      ring
    rw [scaleKernel_succ, scaleSine_add, show ∀ a b : ℝ, -(a + b) = -a + -b from
      fun a b => by ring, he]
    exact ih.add (((Real.hasDerivAt_cos s).pow (2 * N + 1)).div_const _)

private noncomputable def scaleCosine (N k : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, scaleWeight N i * Real.cos (((2 * i + 1 : ℕ) : ℝ) * s)

private theorem scaleCosine_deriv (N k : ℕ) (s : ℝ) :
    HasDerivAt (scaleCosine N k)
      (-(∑ i ∈ Finset.range k, 2 * scaleCoeff N i * oddSine s i)) s := by
  induction k with
  | zero =>
    rw [show scaleCosine N 0 = fun _ => 0 by funext x; simp [scaleCosine]]
    simpa using (hasDerivAt_const (x := s) (c := (0 : ℝ)))
  | succ k ih =>
    let m := ((2 * k + 1 : ℕ) : ℝ)
    have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hf : scaleCosine N (k + 1) = fun x =>
        scaleCosine N k x + scaleWeight N k * Real.cos (m * x) := by
      funext x
      exact Finset.sum_range_succ _ k
    have he : -(2 * scaleCoeff N k * oddSine s k) =
        scaleWeight N k * (-Real.sin (m * s) * (m * 1)) := by
      change -(2 * scaleCoeff N k * Real.sin (m * s)) =
        (2 / m * scaleCoeff N k) * (-Real.sin (m * s) * (m * 1))
      calc
        _ = -(2 / m * m * scaleCoeff N k * Real.sin (m * s)) := by
          rw [div_mul_cancel₀ _ hm]
        _ = _ := by ring
    rw [hf, Finset.sum_range_succ, show ∀ a b : ℝ, -(a + b) = -a + -b from
      fun a b => by ring, he]
    exact ih.add ((((hasDerivAt_id' s).const_mul m).cos).const_mul (scaleWeight N k))

private theorem constant_of_zero_deriv {f : ℝ → ℝ} (hd : ∀ s, HasDerivAt f 0 s)
    (a b : ℝ) : f a = f b := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hh (x y : ℝ) (hxy : x < y) : f y = f x := by
    obtain ⟨z, _, he⟩ :=
      exists_hasDerivAt_eq_slope f (fun _ => 0) hxy hc.continuousOn (fun s _ => hd s)
    rw [eq_div_iff (sub_pos.mpr hxy).ne', zero_mul] at he
    exact sub_eq_zero.mp he.symm
  rcases lt_trichotomy a b with h | h | h
  · exact (hh a b h).symm
  · rw [h]
  · exact hh b a h

theorem scaleKernel_expansion (N : ℕ) (s : ℝ) :
    scaleKernel N s =
      ∑ i ∈ Finset.range N, scaleWeight N i * Real.cos (((2 * i + 1 : ℕ) : ℝ) * s) := by
  have hd (x : ℝ) : HasDerivAt (fun t => scaleKernel N t - scaleCosine N N t) 0 x := by
    have h := (kernel_sine_deriv N x).sub (scaleCosine_deriv N N x)
    change HasDerivAt (fun t => scaleKernel N t - scaleCosine N N t)
      (-scaleSine N x - -scaleSine N x) x at h
    rwa [sub_self] at h
  have hz (i : ℕ) : Real.cos (((2 * i + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show ((2 * (i + 1) + 1 : ℕ) : ℝ) * (Real.pi / 2) =
          ((2 * i + 1 : ℕ) : ℝ) * (Real.pi / 2) + Real.pi by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring, Real.cos_add_pi, ih, neg_zero]
  have h₁ : scaleKernel N (Real.pi / 2) = 0 := by
    unfold scaleKernel
    exact Finset.sum_eq_zero fun j _ => by
      rw [Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero _), zero_div]
  have h₂ : scaleCosine N N (Real.pi / 2) = 0 := by simp only [scaleCosine, hz, mul_zero, Finset.sum_const_zero]
  have h := constant_of_zero_deriv hd s (Real.pi / 2)
  change scaleKernel N s - scaleCosine N N s =
    scaleKernel N (Real.pi / 2) - scaleCosine N N (Real.pi / 2) at h
  rw [h₁, h₂, sub_zero] at h
  exact sub_eq_zero.mp h

end SteklovOdd
