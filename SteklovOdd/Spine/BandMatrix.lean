import Spine.BandProfile
import Spine.BandGram
import Mathlib.Algebra.BigOperators.Fin

/-! The finite section as a generalized Rayleigh quotient on real vectors.
The zero vector has quotient zero, including in dimension zero. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def matrixMass {N : ℕ} (α : ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, v i * v j * bandEntry α i.val j.val

noncomputable def matrixEnergy {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  Real.pi * ∑ i : Fin N, (2 * (i.val : ℝ) + 1) * (v i) ^ 2

noncomputable def matrixRatio {N : ℕ} (α : ℝ) (v : Fin N → ℝ) : ℝ :=
  matrixMass α v / matrixEnergy v

noncomputable def matrixProfile (N : ℕ) (α : ℝ) : ℝ :=
  sSup (Set.range (matrixRatio (N := N) α))

private theorem finite_band_sum {N : ℕ} {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N)
    (g : ℕ → ℝ → ℝ) (hg : ∀ i, g i 0 = 0) :
    (∑ i ∈ a.support, g i (a i)) = ∑ i : Fin N, g i.val (a i.val) :=
  (Finsupp.sum_of_support_subset a hs g (fun i _ => hg i)).trans
    (Finset.sum_range (n := N) (fun i => g i (a i)))

theorem band_mass_eq_matrixMass {N : ℕ} {α : ℝ} {a : ℕ →₀ ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hs : a.support ⊆ Finset.range N) :
    bdryL2 (symArcs α 2) (baseMode 1 a) = matrixMass α (fun i : Fin N => a i.val) := by
  rw [band_gram ha, matrixMass]
  refine (finite_band_sum hs
    (fun i u => ∑ j ∈ a.support, u * a j * bandEntry α i j) (by simp)).trans ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  exact finite_band_sum hs (fun j u => a i.val * u * bandEntry α i.val j) (by simp)

theorem band_energy_eq_matrixEnergy {N : ℕ} {a : ℕ →₀ ℝ} (hs : a.support ⊆ Finset.range N) :
    dirichletEnergy (baseMode 1 a) = matrixEnergy (fun i : Fin N => a i.val) := by
  rw [energy_baseMode_formula Nat.one_pos, matrixEnergy]
  apply congrArg (Real.pi * ·)
  simpa only [modeFreq, Nat.mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    using finite_band_sum hs (fun i u => (modeFreq 1 i : ℝ) * u ^ 2) (by simp)

theorem bandRatio_eq_matrixRatio {N : ℕ} {α : ℝ} {a : ℕ →₀ ℝ}
    (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hs : a.support ⊆ Finset.range N) :
    bandRatio α a = matrixRatio α (fun i : Fin N => a i.val) := by
  rw [bandRatio, band_mass_eq_matrixMass ha hs, band_energy_eq_matrixEnergy hs, matrixRatio]

/-- Every finite vector has an extension by zero to the odd mode indices. -/
theorem exists_band_extension {N : ℕ} (v : Fin N → ℝ) :
    ∃ a : ℕ →₀ ℝ, a.support ⊆ Finset.range N ∧ (fun i : Fin N => a i.val) = v := by
  let x (i : ℕ) := if h : i < N then v ⟨i, h⟩ else 0
  have hx : ∀ i, x i ≠ 0 → i ∈ Finset.range N := by
    intro i hi
    apply Finset.mem_range.mpr
    by_contra hn
    exact hi (by simp only [x, dif_neg hn])
  refine ⟨Finsupp.onFinset (Finset.range N) x hx, Finsupp.support_onFinset_subset, ?_⟩
  funext i
  simp only [Finsupp.onFinset_apply, x, dif_pos i.isLt]

theorem bandValues_eq_matrixRange (N : ℕ) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bandValues N α = Set.range (matrixRatio (N := N) α) := by
  ext z
  constructor
  · rintro ⟨a, hs, rfl⟩
    exact ⟨_, (bandRatio_eq_matrixRatio ha hs).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨a, hs, hv⟩ := exists_band_extension v
    refine ⟨a, hs, ?_⟩
    rw [bandRatio_eq_matrixRatio ha hs, hv]

theorem bandProfile_eq_matrixProfile (N : ℕ) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bandProfile N α = matrixProfile N α :=
  congrArg sSup (bandValues_eq_matrixRange N ha)

end SteklovOdd
