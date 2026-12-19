import PreLean.Spine.Admission.PAHVRBRTransition

/-!
# A centered multiplier at the second Dirichlet term

The constant and the term at 2 cancel in the value of the multiplier.
Its partial derivative in the new coordinate retains the full scale.
-/

noncomputable section

namespace Secondgen.Admission

open Filter MvPolynomial
open scoped Topology

/-- This is 8 · 4^k (X_(k,0) - 1) - 1. -/
def brCentered (k : ℕ) : Poly :=
  brExtension k (8 * 4 ^ k) (C (-(8 * 4 ^ k + 1)))

/-- The finite AHVRPNT response on the actual support of the input. -/
def brRead (p : Poly) (N : ℕ) : ℂ :=
  ahvrFiniteBinomial ahvrExplicitInput p.vars p N

theorem brCentered_eval (k : ℕ) (Y : Index → ℂ) :
    aeval Y (brCentered k) = 8 * ((4 : ℂ) ^ k * (Y (k, 0) - 1) - 1 / 8) := by
  simp only [brCentered, brExtension, map_add, map_mul, aeval_C, aeval_X, map_neg,
    map_pow, map_one, map_ofNat]
  ring

theorem brCentered_limit : Tendsto (fun k => evalP (brCentered k)) atTop (𝓝 0) := by
  have ht := (oddZeta_scaled_limit.sub_const (1 / 8 : ℂ)).const_mul (8 : ℂ)
  rw [sub_self, mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun k => (brCentered_eval k zetaJet).symm)

theorem brRead_centered (k N : ℕ) :
    brRead (brCentered k) N =
      8 * ((4 : ℂ) ^ k * brRead (X (k, 0)) N) := by
  let I := (brCentered k).vars ∪ (X (k, 0) : Poly).vars
  have h₁ : (brCentered k).vars ⊆ I := Finset.subset_union_left
  have h₂ : (X (k, 0) : Poly).vars ⊆ I := Finset.subset_union_right
  unfold brRead
  rw [← ahvrFiniteBinomial_eq_vars _ I _ h₁, ← ahvrFiniteBinomial_eq_vars _ I _ h₂]
  have hd (i : Index) : pderiv i (brCentered k) =
      C (8 * 4 ^ k) * pderiv i (X (k, 0) : Poly) := by
    rw [brCentered, brExtension, map_add, pderiv_C_mul, pderiv_C, add_zero]
  simp only [ahvrFiniteBinomial, hd, map_mul, aeval_C, map_pow, map_ofNat,
    Finset.mul_sum, mul_assoc]

/-- At each finite stage the centered response uses two ordinary readings. -/
theorem brRead_centered_mul (k : ℕ) (p : Poly) (N : ℕ) :
    brRead (brCentered k * p) N =
      8 * (4 : ℂ) ^ k * (brRead (X (k, 0) * p) N - brRead p N) - brRead p N := by
  have hmul (A : Poly) : brRead (A * p) N =
      aeval (ahvrExplicitInput N) A * brRead p N +
      aeval (ahvrExplicitInput N) p * brRead A N :=
    ahvrFiniteBinomial_mul_vars _ A p N
  rw [hmul, hmul, brCentered_eval, brRead_centered, aeval_X]
  ring

/-- The centered values can escape even a different finite-dimensional
rational space at each stage. The resulting sequence is strictly increasing
in its indices, and its values converge to zero. -/
theorem CX_BR.centered_sequence (h : CX_BR) (W : ℕ → Submodule ℚ ℂ)
    (hW : ∀ N, FiniteDimensional ℚ (W N)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ N, Irrational (zetaJet (k N, 0)).re ∧ evalP (brCentered (k N)) ∉ W N) ∧
      Tendsto (fun N => evalP (brCentered (k N))) atTop (𝓝 0) := by
  have hf (N : ℕ) : ∃ᶠ j : ℕ in atTop,
      Irrational (zetaJet (j, 0)).re ∧ evalP (brCentered j) ∉ W N := by
    refine frequently_atTop.mpr ?_
    intro K
    let U := Submodule.span ℚ ({1} : Set ℂ)
    let _ : FiniteDimensional ℚ (W N) := hW N
    let _ : FiniteDimensional ℚ U := by unfold U; infer_instance
    obtain ⟨j, hj, hout⟩ := h.cofinal_escape (W N ⊔ U) (by infer_instance) K
    have h1 : (1 : ℂ) ∈ W N ⊔ U :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨j, hj, zetaJet_irrational_of_notMem h1 hout, ?_⟩
    intro hm
    have hmem : evalP (brCentered j) ∈ W N ⊔ U := Submodule.mem_sup_left hm
    let a : ℚ := 8 * 4 ^ j
    have ha : a ≠ 0 := by unfold a; positivity
    have hc : algebraMap ℚ ℂ (-(a + 1)) ∈ W N ⊔ U := by
      simpa only [Algebra.smul_def, mul_one] using (W N ⊔ U).smul_mem (-(a + 1)) h1
    rw [brCentered, brExtension, map_add, map_mul, evalP, aeval_C, aeval_X, aeval_C,
      ← Algebra.smul_def] at hmem
    apply hout
    apply ((W N ⊔ U).smul_mem_iff ha).mp
    exact ((W N ⊔ U).add_mem_iff_left hc).mp hmem
  obtain ⟨k, hk, hseq⟩ := extraction_forall_of_frequently hf
  exact ⟨k, hk, hseq, brCentered_limit.comp hk.tendsto_atTop⟩

end Secondgen.Admission
