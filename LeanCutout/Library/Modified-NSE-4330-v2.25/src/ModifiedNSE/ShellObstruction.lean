import ModifiedNSE.Kinetic
import ModifiedNSE.ShearGeneral

/-! Energy, dissipation and critical charge of the two retained modes of a cosine shear. -/

set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ModifiedNSE.ShellObstruction

private theorem weighted_pair {d : ℕ} (N : ℕ) (e : Fin d) (w : Mode d)
    (hne : w ≠ -w) (hp : w ∈ unitModes d N) (hm : -w ∈ unitModes d N)
    (f : Mode d → ℝ) (hsym : f (-w) = f w) :
    (∑ k ∈ unitModes d N, ∑ i : Fin d,
      f k * Complex.normSq (ShearGeneral.cosineDatum e w 2 k i)) = 2 * f w := by
  classical
  let s : Finset (Mode d) := {w, -w}
  have hrow (k : Mode d) : (∑ i : Fin d,
      f k * Complex.normSq (ShearGeneral.cosineDatum e w 2 k i)) =
      if k ∈ s then f k else 0 := by
    rw [Finset.sum_eq_single e]
    · change f k * Complex.normSq (if k ∈ s ∧ e = e then ((2 / 2 : ℝ) : ℂ) else 0) = _
      by_cases hk : k ∈ s <;> simp [hk]
    · intro i _ hi
      simp [ShearGeneral.cosineDatum, hi]
    · simp
  have hsub : s ⊆ unitModes d N := by
    intro k hk
    rcases Finset.mem_insert.mp hk with h | h
    · simpa only [h] using hp
    · simpa only [Finset.mem_singleton.mp h] using hm
  rw [Finset.sum_congr rfl (fun k _ => hrow k)]
  have hcut : (∑ k ∈ s, if k ∈ s then f k else 0) =
      ∑ k ∈ unitModes d N, if k ∈ s then f k else 0 :=
    Finset.sum_subset hsub (fun _ _ h => if_neg h)
  rw [← hcut]
  have hnot : w ∉ ({-w} : Finset (Mode d)) := by simpa using hne
  change (∑ k ∈ insert w ({-w} : Finset (Mode d)), if k ∈ s then f k else 0) = _
  rw [Finset.sum_insert hnot, Finset.sum_singleton]
  simp [s, hsym, two_mul]

/-- With amplitude two the shear has squared kinetic norm two independently of the wave.
For a transverse polarization this is the initial state of the existing cosine tower. -/
theorem cosine_shell_values {d : ℕ} (N : ℕ) (e : Fin d) (w : Mode d)
    (hne : w ≠ -w) (hp : w ∈ unitModes d N) (hm : -w ∈ unitModes d N) :
    let v := ShearGeneral.cosineDatum e w 2
    let x := 2 * Real.pi * Real.sqrt (latticeSq w : ℝ)
    kineticEnergy N v = 2 ∧ kineticDissipation N v = 2 * x ^ 2 ∧
      spectralSquare (unitModes d N) v = 2 * x ^ (d - 1) := by
  dsimp only
  have hneg : latticeSq (-w) = latticeSq w := by simp [latticeSq]
  have hw : 0 ≤ latticeSq w := Finset.sum_nonneg (fun i _ => sq_nonneg (w i))
  have hwr : 0 ≤ (latticeSq w : ℝ) := by exact_mod_cast hw
  have hx2 : (2 * Real.pi * Real.sqrt (latticeSq w : ℝ)) ^ 2 =
      (2 * Real.pi) ^ 2 * (latticeSq w : ℝ) := by rw [mul_pow, Real.sq_sqrt hwr]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [kineticEnergy, one_mul, mul_one] using
      weighted_pair N e w hne hp hm (fun _ => 1) rfl
  · rw [kineticDissipation, hx2]
    exact weighted_pair N e w hne hp hm (fun k => (2 * Real.pi) ^ 2 * (latticeSq k : ℝ))
      (by rw [hneg])
  · exact weighted_pair N e w hne hp hm frequencyWeight (by simp [frequencyWeight, hneg])

/-- At dimension two the exponent is zero. Each additional dimension adds two powers
of angular frequency to the squared-charge versus energy-dissipation ratio. -/
theorem cosine_shell_ratio {d : ℕ} (hd : 2 ≤ d) (N : ℕ) (e : Fin d) (w : Mode d)
    (hne : w ≠ -w) (hp : w ∈ unitModes d N) (hm : -w ∈ unitModes d N)
    (hx : 0 < 2 * Real.pi * Real.sqrt (latticeSq w : ℝ)) :
    let v := ShearGeneral.cosineDatum e w 2
    let x := 2 * Real.pi * Real.sqrt (latticeSq w : ℝ)
    spectralSquare (unitModes d N) v ^ 2 / (kineticEnergy N v * kineticDissipation N v) =
      x ^ (2 * d - 4) := by
  dsimp only
  obtain ⟨hE, hD, hQ⟩ := cosine_shell_values N e w hne hp hm
  rw [hE, hD, hQ]
  let x := 2 * Real.pi * Real.sqrt (latticeSq w : ℝ)
  change (2 * x ^ (d - 1)) ^ 2 / (2 * (2 * x ^ 2)) = x ^ (2*d - 4)
  have hx' : 0 < x := hx
  apply (div_eq_iff (by positivity : 2 * (2 * x ^ 2) ≠ 0)).mpr
  rw [mul_pow, ← pow_mul, show (d - 1) * 2 = (2*d - 4) + 2 by omega, pow_add]
  ring

end ModifiedNSE.ShellObstruction
end
