import PreLean.Spine.Admission.PArithmetic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# The rational-rank input for odd zeta values

CX_BR records the qualitative consequence of Ball–Rivoal needed here.
It is an explicit hypothesis. The only coordinates in the rank assumption
are the odd values at derivative order zero.
-/

noncomputable section

namespace Secondgen.Admission

/-- Rational span of 1 and the odd values starting at ζ(3). -/
def oddZetaSpan : Submodule ℚ ℂ :=
  Submodule.span ℚ (insert (1 : ℂ) (Set.range fun k : ℕ => zetaJet (k, 0)))

/-- The external Ball–Rivoal input. -/
def CX_BR : Prop := ¬ FiniteDimensional ℚ oddZetaSpan

/-- Unbounded rational dimension of the initial segments suffices. -/
theorem CX_BR.of_unbounded_prefix_rank
    (hu : ∀ d : ℕ, ∃ N : ℕ, d < Module.finrank ℚ (Submodule.span ℚ
      (insert (1 : ℂ) (Set.range fun k : Fin N => zetaJet (k.val, 0))))) :
    CX_BR := by
  intro h
  let _ : FiniteDimensional ℚ oddZetaSpan := h
  obtain ⟨N, hN⟩ := hu (Module.finrank ℚ oddZetaSpan)
  apply hN.not_ge
  apply Submodule.finrank_mono
  unfold oddZetaSpan
  apply Submodule.span_mono
  apply Set.insert_subset_insert
  rintro _ ⟨k, rfl⟩
  exact ⟨k.val, rfl⟩

/-- Any finite prefix, including the constant 1, costs only finite rank. -/
theorem CX_BR.cofinal_escape (h : CX_BR) (W : Submodule ℚ ℂ)
    (hW : FiniteDimensional ℚ W) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ zetaJet (k, 0) ∉ W := by
  let S := insert (1 : ℂ) (Set.range fun k : Fin K => zetaJet (k.val, 0))
  have hs : S.Finite := (Set.finite_range _).insert _
  let U := Submodule.span ℚ S
  let _ : FiniteDimensional ℚ U := FiniteDimensional.span_of_finite ℚ hs
  let _ : FiniteDimensional ℚ W := hW
  by_contra hn
  apply h
  apply Submodule.finiteDimensional_of_le (S₂ := U ⊔ W)
  unfold oddZetaSpan
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _))
  · rcases lt_or_ge k K with hk | hk
    · have hmem : zetaJet (k, 0) ∈ S := Set.mem_insert_of_mem _ ⟨⟨k, hk⟩, rfl⟩
      exact Submodule.mem_sup_left (Submodule.subset_span hmem)
    · apply Submodule.mem_sup_right
      exact not_not.mp fun hm => hn ⟨k, hk, hm⟩

theorem cx_br_iff_cofinal_escape :
    CX_BR ↔ ∀ (W : Submodule ℚ ℂ), FiniteDimensional ℚ W →
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ zetaJet (k, 0) ∉ W := by
  refine ⟨CX_BR.cofinal_escape, ?_⟩
  intro he hfin
  obtain ⟨k, _, hk⟩ := he oddZetaSpan hfin 0
  apply hk
  unfold oddZetaSpan
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)

/-- The complex jets in this family are sums of real Dirichlet terms. -/
theorem zetaJet_im_zero (i : Index) : (zetaJet i).im = 0 := by
  have hs := shiftedJet_hasSum 0 i
  simp only [shiftedJet, Nat.add_zero, pow_zero, mul_one] at hs
  rw [← hs.tsum_eq, Complex.im_tsum hs.summable]
  simp only [Complex.ofReal_im, tsum_zero]

theorem zetaJet_irrational_of_notMem {i : Index} {U : Submodule ℚ ℂ}
    (h1 : (1 : ℂ) ∈ U) (hne : zetaJet i ∉ U) :
    Irrational (zetaJet i).re := by
  rintro ⟨a, ha⟩
  apply hne
  have he : zetaJet i = (a : ℂ) := by
    apply Complex.ext
    · rw [Complex.ratCast_re]
      exact ha.symm
    · rw [zetaJet_im_zero, Complex.ratCast_im]
  rw [he]
  simpa only [Rat.smul_def, mul_one] using U.smul_mem a h1

/-- In particular, irrational odd values occur beyond every prescribed index. -/
theorem CX_BR.cofinal_irrational (h : CX_BR) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ Irrational (zetaJet (k, 0)).re := by
  let U := Submodule.span ℚ ({1} : Set ℂ)
  obtain ⟨k, hk, hne⟩ := h.cofinal_escape U (by unfold U; infer_instance) K
  have h1 : (1 : ℂ) ∈ U := Submodule.subset_span (Set.mem_singleton _)
  exact ⟨k, hk, zetaJet_irrational_of_notMem h1 hne⟩

end Secondgen.Admission
