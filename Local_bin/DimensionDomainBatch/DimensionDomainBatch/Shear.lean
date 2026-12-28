import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

noncomputable section

namespace DimensionDomainBatch.Shear

open Filter Topology
open scoped ContDiff

variable {d : ℕ}

/-- The physical-coordinate partial, varying only coordinate `i` on the Euclidean cover. -/
def partialD (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun z => f (Function.update x i z)) (x i)

/-- A vector in direction `i` with scalar profile depending only on coordinate `j`. -/
def axisProfile (i j : Fin d) (g : ℝ → ℝ) (x : Fin d → ℝ) (c : Fin d) : ℝ :=
  if c = i then g (x j) else 0

def wave (A ν k t z : ℝ) : ℝ :=
  A * Real.exp ((-ν * k ^ 2) * t) * Real.sin (k * z)

/-- A single transverse wave in the physical coordinates of a rectangular torus cover. -/
def velocity (L : Fin d → ℝ) (i j : Fin d) (A ν t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  axisProfile i j (wave A ν (2 * Real.pi / L j) t) x

private theorem partial_single (l j : Fin d) (g : ℝ → ℝ) (x : Fin d → ℝ) :
    partialD l (fun y => g (y j)) x = if l = j then deriv g (x j) else 0 := by
  by_cases h : l = j
  · subst l
    simp [partialD]
  · simp [partialD, h, Function.update_of_ne (Ne.symm h)]

private theorem partial_axis (i j l c : Fin d) (g : ℝ → ℝ) (x : Fin d → ℝ) :
    partialD l (fun y => axisProfile i j g y c) x =
      if l = j then axisProfile i j (deriv g) x c else 0 := by
  by_cases h : c = i
  · simpa [axisProfile, h] using partial_single l j g x
  · simp [axisProfile, h, partialD]

private theorem laplacian_axis (i j c : Fin d) (g : ℝ → ℝ) (x : Fin d → ℝ) :
    ∑ l, partialD l (fun y => partialD l (fun z => axisProfile i j g z c) y) x =
      axisProfile i j (deriv (deriv g)) x c := by
  rw [Finset.sum_eq_single j]
  · simp [partial_axis]
  · intro l _ h
    simp only [partial_axis, if_neg h]
    simp [partialD]
  · simp

private theorem wave_space (A ν k t z : ℝ) :
    deriv (wave A ν k t) z = A * Real.exp ((-ν * k ^ 2) * t) * k * Real.cos (k * z) := by
  have h := ((((hasDerivAt_id z).const_mul k).sin).const_mul (A * Real.exp ((-ν * k ^ 2) * t))).deriv
  simp only [id_eq, mul_one] at h
  unfold wave
  rw [h]
  ring

private theorem wave_space_twice (A ν k t z : ℝ) :
    deriv (deriv (wave A ν k t)) z = -k ^ 2 * wave A ν k t z := by
  rw [show deriv (wave A ν k t) =
    (fun s => A * Real.exp ((-ν * k ^ 2) * t) * k * Real.cos (k * s)) from
    funext (wave_space A ν k t)]
  have h := ((((hasDerivAt_id z).const_mul k).cos).const_mul (A * Real.exp ((-ν * k ^ 2) * t) * k)).deriv
  simp only [id_eq, mul_one] at h
  rw [h]
  unfold wave
  ring

private theorem wave_time (A ν k t z : ℝ) :
    deriv (fun s => wave A ν k s z) t = ν * (-k ^ 2 * wave A ν k t z) := by
  have h := (((((hasDerivAt_id t).const_mul (-ν * k ^ 2)).exp).const_mul A).mul_const
    (Real.sin (k * z))).deriv
  simp only [id_eq, mul_one] at h
  unfold wave
  rw [h]
  ring

theorem smooth (L : Fin d → ℝ) (i j c : Fin d) (A ν : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => velocity L i j A ν p.1 p.2 c) := by
  by_cases h : c = i <;> simp [velocity, axisProfile, wave, h] <;> fun_prop

theorem divergence_zero (L : Fin d → ℝ) (i j : Fin d) (hij : i ≠ j)
    (A ν t : ℝ) (x : Fin d → ℝ) :
    ∑ l, partialD l (fun y => velocity L i j A ν t y l) x = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  unfold velocity
  rw [partial_axis]
  by_cases h : l = j
  · subst l
    simp [axisProfile, Ne.symm hij]
  · simp [h]

theorem advection_zero (L : Fin d → ℝ) (i j c : Fin d) (hij : i ≠ j)
    (A ν t : ℝ) (x : Fin d → ℝ) :
    ∑ l, velocity L i j A ν t x l * partialD l (fun y => velocity L i j A ν t y c) x = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  unfold velocity
  rw [partial_axis]
  by_cases h : l = j
  · subst l
    simp [axisProfile, Ne.symm hij]
  · simp [h]

theorem heat_balance (L : Fin d → ℝ) (i j c : Fin d)
    (A ν t : ℝ) (x : Fin d → ℝ) :
    deriv (fun s => velocity L i j A ν s x c) t =
      ν * ∑ l, partialD l (fun y => partialD l (fun z => velocity L i j A ν t z c) y) x := by
  unfold velocity
  rw [laplacian_axis]
  by_cases h : c = i
  · simp only [axisProfile, if_pos h, wave_space_twice]
    apply wave_time
  · simp [axisProfile, h]

/-- Pointwise unforced momentum balance with constant pressure. The heat identity holds for
every real coefficient, in particular for every positive viscosity. -/
theorem unforced_balance (L : Fin d → ℝ) (i j c : Fin d) (hij : i ≠ j)
    (A ν t : ℝ) (x : Fin d → ℝ) :
    deriv (fun s => velocity L i j A ν s x c) t +
        ∑ l, velocity L i j A ν t x l * partialD l (fun y => velocity L i j A ν t y c) x =
      ν * ∑ l, partialD l (fun y => partialD l (fun z => velocity L i j A ν t z c) y) x := by
  rw [advection_zero L i j c hij, add_zero]
  exact heat_balance L i j c A ν t x

/-- Invariance under all simultaneous integer translations by the side lengths. -/
theorem periodic (L : Fin d → ℝ) (i j : Fin d) (hL : 0 < L j)
    (A ν t : ℝ) (x : Fin d → ℝ) (n : Fin d → ℤ) :
    velocity L i j A ν t (fun l => x l + (n l : ℝ) * L l) = velocity L i j A ν t x := by
  funext c
  have arg : 2 * Real.pi / L j * (x j + (n j : ℝ) * L j) =
      2 * Real.pi / L j * x j + (n j : ℝ) * (2 * Real.pi) := by
    field_simp [hL.ne']
  simp [velocity, axisProfile, wave, arg, Real.sin_add_int_mul_two_pi]

/-- At one quarter of the oscillation period the velocity is nonzero at every finite time. -/
theorem nonzero_at_quarter (L : Fin d → ℝ) (i j : Fin d) (hL : 0 < L j)
    (A ν t : ℝ) (hA : A ≠ 0) :
    velocity L i j A ν t (fun _ => L j / 4) i ≠ 0 := by
  have arg : 2 * Real.pi / L j * (L j / 4) = Real.pi / 2 := by
    field_simp [hL.ne']
    norm_num
  simp [velocity, axisProfile, wave, arg, Real.sin_pi_div_two, hA, Real.exp_ne_zero]

/-- Positive viscosity damps every velocity component at each fixed point. -/
theorem tendsto_zero (L : Fin d → ℝ) (i j c : Fin d) (hL : 0 < L j)
    (A ν : ℝ) (hν : 0 < ν) (x : Fin d → ℝ) :
    Tendsto (fun t => velocity L i j A ν t x c) atTop (𝓝 0) := by
  by_cases hc : c = i
  · have hk : 0 < 2 * Real.pi / L j := by positivity
    have hrate : 0 < ν * (2 * Real.pi / L j) ^ 2 := by positivity
    have ht : Tendsto (fun t : ℝ => (ν * (2 * Real.pi / L j) ^ 2) * t) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hrate).2 tendsto_id
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    simpa [velocity, axisProfile, wave, hc, Function.comp_def, neg_mul] using
      (h.const_mul A).mul_const (Real.sin (2 * Real.pi / L j * x j))
  · simp [velocity, axisProfile, hc]

end DimensionDomainBatch.Shear
