import EmporerAllDimensions.HerglotzDynamics.Spine.Cube
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! No finite collection of evaluations recovers the matrix profile.
Real perturbations symmetrical about 1/2 cancel the quadratic term exactly. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open scoped ComplexConjugate

variable {ι : Type*} [Finite ι]

/-- A nonzero finitely supported perturbation in the common real kernel. -/
theorem finite_probe_kernel (v : ℕ → ι → ℂ) :
    ∃ p : ℕ → ℝ, (∀ n, |p n| ≤ 1 / 2) ∧ (∃ n, p n ≠ 0) ∧
      (∃ s : Finset ℕ, ∀ n ∉ s, p n = 0) ∧
      ∀ r, (∑' n, (p n : ℂ) * v n r) = 0 := by
  have hd : ¬ LinearIndependent ℝ v := Module.Finite.not_linearIndependent_of_infinite v
  obtain ⟨s, g, hg, k, hk, hne⟩ := not_linearIndependent_iff.mp hd
  let A := ∑ n ∈ s, |g n|
  let D := 2 * (1 + A)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : 0 < D := by
    dsimp only [D]
    linarith
  let p (n : ℕ) := if n ∈ s then g n / D else 0
  have hout (n : ℕ) (hn : n ∉ s) : p n = 0 := if_neg hn
  refine ⟨p, ?_, ⟨k, ?_⟩, ⟨s, hout⟩, ?_⟩
  · intro n
    by_cases hn : n ∈ s
    · have hle : |g n| ≤ A :=
        Finset.single_le_sum (f := fun m => |g m|) (fun _ _ => abs_nonneg _) hn
      dsimp only [p]
      rw [if_pos hn, abs_div, abs_of_pos hD]
      apply (div_le_iff₀ hD).mpr
      dsimp only [D]
      linarith
    · rw [hout n hn]
      norm_num
  · dsimp only [p]
    rw [if_pos hk]
    exact div_ne_zero hne hD.ne'
  · intro r
    have hz : (∑ n ∈ s, (g n : ℂ) * v n r) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Pi.zero_apply]
        using congrFun hg r
    calc
      _ = ∑ n ∈ s, (p n : ℂ) * v n r :=
        tsum_eq_sum fun n hn => by rw [hout n hn, Complex.ofReal_zero, zero_mul]
      _ = (D : ℂ)⁻¹ * ∑ n ∈ s, (g n : ℂ) * v n r := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        dsimp only [p]
        rw [if_pos hn, Complex.ofReal_div, div_eq_mul_inv]
        ring
      _ = 0 := by rw [hz, mul_zero]

private def probeSlope : Block := !![0, 2; 2, 2]

private theorem mirror_difference (t : ℝ) (i j : Fin 2) :
    atom ((1 / 2 + t : ℝ) : ℂ) i j - atom ((1 / 2 - t : ℝ) : ℂ) i j =
      probeSlope i j * (t : ℂ) := by
  fin_cases i <;> fin_cases j
  · change (1 : ℂ) - 1 = 0 * (t : ℂ)
    ring
  · change ((1 / 2 + t : ℝ) : ℂ) - ((1 / 2 - t : ℝ) : ℂ) = 2 * (t : ℂ)
    push_cast
    ring
  · change conj ((1 / 2 + t : ℝ) : ℂ) - conj ((1 / 2 - t : ℝ) : ℂ) = 2 * (t : ℂ)
    rw [Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    ring
  · change (1 + conj ((1 / 2 + t : ℝ) : ℂ) * ((1 / 2 + t : ℝ) : ℂ)) -
      (1 + conj ((1 / 2 - t : ℝ) : ℂ) * ((1 / 2 - t : ℝ) : ℂ)) = 2 * (t : ℂ)
    rw [Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast
    ring

/-- Two distinct cube states give exactly the same entire matrices at
each prescribed interior site, even when the sites are all different. -/
theorem finite_probe_collision (z : ι → Upper) :
    ∃ a b : Cube, a ≠ b ∧ ∀ r, cubeMap a (z r) = cubeMap b (z r) := by
  let v (n : ℕ) (r : ι) := (dyad n : ℂ) / ((dyad n : ℂ) - (z r).val)
  obtain ⟨p, hp, ⟨k, hk⟩, _, hz⟩ := finite_probe_kernel v
  let a : Cube := fun n => ⟨1 / 2 + p n, by
    obtain ⟨hl, hu⟩ := abs_le.mp (hp n)
    constructor <;> linarith⟩
  let b : Cube := fun n => ⟨1 / 2 - p n, by
    obtain ⟨hl, hu⟩ := abs_le.mp (hp n)
    constructor <;> linarith⟩
  refine ⟨a, b, ?_, ?_⟩
  · intro he
    have h : (1 / 2 : ℝ) + p k = 1 / 2 - p k :=
      congrArg (fun c : Cube => (c k).val) he
    exact hk (by linarith)
  · intro r
    apply Matrix.ext
    intro i j
    have hs (c : Cube) : HasSum
        (fun n => mass (coords c) i j n / ((dyad n : ℂ) - (z r).val))
        (cubeMap c (z r) i j) :=
      (cauchy_summable dyad (cube_mass c i j) (z r).property).hasSum
    have he : HasSum (fun n => probeSlope i j * ((p n : ℂ) * v n r))
        (cubeMap a (z r) i j - cubeMap b (z r) i j) := by
      refine ((hs a).sub (hs b)).congr_fun ?_
      intro n
      have hm : atom (coords a n) i j - atom (coords b n) i j =
          probeSlope i j * (p n : ℂ) := mirror_difference (p n) i j
      rw [mass, mass, ← sub_div, ← mul_sub, hm]
      dsimp only [v]
      ring
    exact sub_eq_zero.mp (he.tsum_eq.symm.trans (by rw [tsum_mul_left, hz, mul_zero]))

/-- The collision survives passage to the compact set of actual profiles. -/
theorem finite_probe_noninjective (z : ι → Upper) :
    ¬ Set.InjOn (fun F : Profiles => fun r => F (z r)) (Set.range cubeMap) := by
  obtain ⟨a, b, hab, h⟩ := finite_probe_collision z
  intro hi
  exact hab (cubeMap_injective (hi ⟨a, rfl⟩ ⟨b, rfl⟩ (funext h)))

#print axioms finite_probe_collision
#print axioms finite_probe_noninjective

end EmporerAllDimensions.HerglotzDynamics
end
