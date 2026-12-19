import PreLean.Spine.Admission.PAHVRBRCentered

/-!
# A common finite space for earlier weighted observations

For each row through stage `N`, divide the preceding observations by
its current coefficient. Avoiding their joint rational span prevents
any row with nonzero current coefficient from returning to its past span.
-/

noncomputable section

namespace Secondgen.Admission

open Filter

def brPast (u : ℕ → ℂ) (N : ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (u '' Set.Iio N)

/-- In a finite dependence, the last nonzero coefficient would put
the corresponding observation in the span of its predecessors. -/
theorem brPast_linearIndependent {u : ℕ → ℂ} (h : ∀ N, u N ∉ brPast u N) :
    LinearIndependent ℚ u := by
  by_contra hd
  obtain ⟨s, g, hz, j, hj, hjg⟩ := not_linearIndependent_iff.mp hd
  let S := s.filter (fun i => g i ≠ 0)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hjg⟩⟩
  let N := S.max' hS
  have hN : N ∈ S := S.max'_mem hS
  obtain ⟨hNs, hNg⟩ := Finset.mem_filter.mp hN
  have hprev : (∑ i ∈ s.erase N, g i • u i) ∈ brPast u N := by
    apply Submodule.sum_mem
    intro i hi
    by_cases hzero : g i = 0
    · rw [hzero, zero_smul]
      exact (brPast u N).zero_mem
    obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
    have him : i ∈ S := Finset.mem_filter.mpr ⟨his, hzero⟩
    have hlt : i < N := lt_of_le_of_ne (S.le_max' i him) hne
    exact (brPast u N).smul_mem (g i) (Submodule.subset_span ⟨i, hlt, rfl⟩)
  apply h N
  apply ((brPast u N).smul_mem_iff hNg).mp
  apply ((brPast u N).add_mem_iff_right hprev).mp
  rw [Finset.sum_erase_add _ _ hNs, hz]
  exact (brPast u N).zero_mem

theorem brPast_tail_linearIndependent {u : ℕ → ℂ}
    (h : ∀ᶠ N in atTop, u N ∉ brPast u N) :
    ∃ L : ℕ, LinearIndependent ℚ (fun n : ℕ => u (L + n)) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp h
  refine ⟨L, brPast_linearIndependent ?_⟩
  intro N hm
  apply hL (L + N) (Nat.le_add_right L N)
  have hsub : brPast (fun n => u (L + n)) N ≤ brPast u (L + N) := by
    unfold brPast
    apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨L + i, add_lt_add_of_le_of_lt (le_refl L) (show i < N from hi), rfl⟩
  exact hsub hm

private def brHistoryEntry (c : ℕ → ℕ → ℂ) (N : ℕ) (u : ℕ → ℕ)
    (t : Fin N × Fin (N + 1)) : ℂ :=
  (evalP (brCentered (u t.1.val)) * c t.2.val t.1.val) * (c t.2.val N)⁻¹

def brHistorySpace (c : ℕ → ℕ → ℂ) (N : ℕ) (u : ℕ → ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (brHistoryEntry c N u))

theorem brHistorySpace_finite (c : ℕ → ℕ → ℂ) (N : ℕ) (u : ℕ → ℕ) :
    FiniteDimensional ℚ (brHistorySpace c N u) :=
  FiniteDimensional.span_of_finite ℚ (Set.finite_range (brHistoryEntry c N u))

theorem brHistorySpace_congr (c : ℕ → ℕ → ℂ) (N : ℕ) (u v : ℕ → ℕ)
    (h : ∀ i < N, u i = v i) : brHistorySpace c N u = brHistorySpace c N v := by
  have he : brHistoryEntry c N u = brHistoryEntry c N v := by
    funext t
    unfold brHistoryEntry
    rw [h t.1.val t.1.isLt]
  unfold brHistorySpace
  rw [he]

theorem brHistorySpace_escape (c : ℕ → ℕ → ℂ) (N : ℕ) (u : ℕ → ℕ)
    (hx : evalP (brCentered (u N)) ∉ brHistorySpace c N u)
    (j : ℕ) (hj : j ≤ N) (hne : c j N ≠ 0) :
    evalP (brCentered (u N)) * c j N ∉
      brPast (fun i => evalP (brCentered (u i)) * c j i) N := by
  have hsub : brPast (fun i => evalP (brCentered (u i)) * c j i) N ≤
      (brHistorySpace c N u).comap (LinearMap.mulRight ℚ (c j N)⁻¹) := by
    unfold brPast
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply Submodule.mem_comap.mpr
    unfold brHistorySpace
    exact Submodule.subset_span ⟨(⟨i, hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩), rfl⟩
  intro hm
  have hmem := Submodule.mem_comap.mp (hsub hm)
  rw [LinearMap.mulRight_apply, mul_inv_cancel_right₀ hne] at hmem
  exact hx hmem

end Secondgen.Admission
