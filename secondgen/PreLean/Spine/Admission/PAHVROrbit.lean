import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Secondgen.Admission

/-- In dimension `d`, a linear functional that vanishes on the first `d` terms
of a linear orbit vanishes on the whole orbit. -/
theorem orbit_zero_of_prefix {ι : Type} [Fintype ι]
    (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (u : ℕ → ι → ℝ)
    (hu : ∀ j, u (j + 1) = A (u j)) (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hz : ∀ j, j < Fintype.card ι → L (u j) = 0) : ∀ j, L (u j) = 0 := by
  let d := Fintype.card ι
  let S (n : ℕ) := Submodule.span ℝ (u '' Set.Iio n)
  have hmem (j n : ℕ) (h : j < n) : u j ∈ S n :=
    Submodule.subset_span ⟨j, h, rfl⟩
  have hstep (n : ℕ) : S n ≤ S (n + 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact hmem j _ (lt_of_lt_of_le hj (Nat.le_succ n))
  -- Strict growth at every step through d would exceed the ambient dimension.
  have hstop : ∃ n : ℕ, n ≤ d ∧ S (n + 1) ≤ S n := by
    by_contra h
    have hgrow (n : ℕ) (hn : n ≤ d + 1) : n ≤ Module.finrank ℝ (S n) := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hnd := Nat.le_of_succ_le_succ hn
        have hlt : S n < S (n + 1) :=
          lt_of_le_not_ge (hstep n) (fun hle => h ⟨n, hnd, hle⟩)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (hnd.trans (Nat.le_succ d)))
          (Submodule.finrank_lt_finrank_of_lt hlt))
    have hup : Module.finrank ℝ (S (d + 1)) ≤ d :=
      (Submodule.finrank_le (S (d + 1))).trans (Module.finrank_pi ℝ).le
    exact Nat.not_succ_le_self d ((hgrow (d + 1) le_rfl).trans hup)
  obtain ⟨n, hn, hstable⟩ := hstop
  have hker : S n ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.mpr (hz j (lt_of_lt_of_le hj hn))
  have hinv : S n ≤ (S n).comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    apply Submodule.mem_comap.mpr
    rw [← hu j]
    exact hstable (hmem (j + 1) _ (Nat.succ_lt_succ hj))
  intro j
  refine LinearMap.mem_ker.mp (hker ?_)
  induction j with
  | zero => exact hstable (hmem 0 _ (Nat.zero_lt_succ n))
  | succ j ih =>
    rw [hu j]
    exact Submodule.mem_comap.mp (hinv ih)

end Secondgen.Admission
