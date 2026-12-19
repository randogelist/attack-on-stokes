import OZDI_FIXED_PAIR_RECOVERY.Spine.Analysis

/-! The two numerical fields have precisely the same pointwise stabilizer.
The exponential factor is handled by its coefficients at zero. -/

noncomputable section
namespace OZDI.FixedPair
open Filter Polynomial
open scoped Topology
local notation "πc" => (Real.pi : ℂ)

def rawA (k : ℕ) (z : ℂ) := riemannZeta (2 * (k : ℂ) + 1 - z)
def rawB (k : ℕ) (z : ℂ) := riemannZeta (-(2 * (k : ℂ)) + z)
def unitFactor (z : ℂ) := Complex.exp (logUnit z)

theorem pos_stable (k : ℕ) (hk : 0 < k) (σ : ℂ ≃+* ℂ)
    (h : ∀ i, σ (pos k i) = pos k i) : Stable σ (rawA k) := by
  have hc : Changes σ (A k) 0 := by
    intro i
    simp [A, h i]
  unfold Stable rawA
  simpa only [eval_zero, add_zero] using transport_plus k hk σ 0 hc

theorem neg_stable (k : ℕ) (hk : 0 < k) (σ : ℂ ≃+* ℂ) :
    Stable σ (rawB k) ↔ ∀ i, σ (negJet k i) = negJet k i := by
  constructor
  · intro h i
    have hh := h.2.2 (i+1)
    unfold rawB at hh
    simp only [iteratedDeriv_comp_const_add, add_zero] at hh
    exact hh
  · intro h
    have hc : Changes σ (B k) 0 := by
      intro i
      simp [B, h i]
    unfold Stable rawB
    simpa only [eval_zero, mul_zero, add_zero] using transport_minus k hk σ 0 hc

theorem stable_relation (k : ℕ) (hk : 0 < k) (σ : ℂ ≃+* ℂ)
    (hπ : σ theta = theta) (ha : Stable σ (rawA k)) :
    Stable σ (rawB k) ↔ FixesConstants σ := by
  obtain ⟨P,_,hP,he⟩ := reflection_shape_fixed k hk
  let g : ℂ → ℂ := fun z => P.eval z * Complex.sin (z / 2 * πc) * rawA k z
  have hg : Stable σ g := by
    have h₁ := (transport_poly σ P).mul (transports_sin σ πc)
    have h₂ : (fun z : ℂ => (P.map σ.toRingHom).eval z) *
        (fun z => Complex.sin (z / 2 * σ πc)) =
        (fun z : ℂ => P.eval z) * (fun z => Complex.sin (z / 2 * πc)) :=
      funext (hP σ hπ)
    rw [h₂] at h₁
    exact h₁.mul ha
  have hrel : rawB k =ᶠ[𝓝 (0 : ℂ)] (unitFactor * g) := by
    filter_upwards [he, unit_exp] with z hz hu
    simp only [rawB, Pi.mul_apply, unitFactor, hu, g, rawA, hz]
    ring
  have hf : AnalyticAt ℂ unitFactor 0 := unit_analytic.1.cexp'
  have hn : ∃ n : ℕ, iteratedDeriv n g 0 ≠ 0 := by
    by_contra hn'
    have h (i : ℕ) : iteratedDeriv i g 0 = 0 := by
      by_contra hi
      exact hn' ⟨i,hi⟩
    have hh := hrel.iteratedDeriv_eq 1
    rw [iteratedDeriv_mul (n := 1) hf.contDiffAt hg.1.contDiffAt] at hh
    simp only [h, mul_zero, Finset.sum_const_zero] at hh
    have hz : iteratedDeriv 1 (rawB k) 0 ≠ 0 := by
      unfold rawB
      simp only [iteratedDeriv_comp_const_add, add_zero]
      rw [iteratedDeriv_one]
      exact zeta_slope_ne_zero k hk
    exact hz hh
  rw [← unit_stable_iff σ hπ]
  constructor
  · intro h
    exact stable_cancel σ unitFactor g hf hg hn (Stable.congr_of_eventuallyEq h hrel)
  · intro h
    exact Stable.congr_of_eventuallyEq (Transports.mul h hg) hrel.symm

theorem reference_le_full (k : ℕ) (hk : 0 < k) (ht : theta ∈ tailField k 0 1) :
    referenceField k ≤ tailField k 0 1 := by
  let K := tailField k 0 1
  apply Subfield.closure_le.mpr
  intro x hx
  apply mem_of_fixed K x
  intro σ hσ
  have ha (i : ℕ) := hσ _ (pos_mem k 0 1 i (by omega))
  have hb (i : ℕ) := hσ _ (neg_mem k 0 1 i (by omega))
  have hfix := (stable_relation k hk σ (hσ _ ht) (pos_stable k hk σ ha)).mp
    ((neg_stable k hk σ).mpr hb)
  rcases hx with rfl | rfl | ⟨j,hj,rfl⟩ | ⟨i,rfl⟩
  · exact hσ _ ht
  · exact hfix.1
  · exact hfix.2 j hj
  · exact ha i

theorem full_le_reference (k : ℕ) (hk : 0 < k) :
    tailField k 0 1 ≤ referenceField k := by
  let K := referenceField k
  have ht : theta ∈ K := by
    apply Subfield.subset_closure
    exact Or.inl rfl
  have hl : linearConstant ∈ K := by
    apply Subfield.subset_closure
    exact Or.inr (Or.inl rfl)
  have ho (j : ℕ) (hj : 0 < j) : riemannZeta (2 * (j:ℂ) + 1) ∈ K := by
    apply Subfield.subset_closure
    exact Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩))
  have hp (i : ℕ) : pos k i ∈ K := by
    apply Subfield.subset_closure
    exact Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))
  apply Subfield.closure_le.mpr
  rintro z (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩)
  · exact hp i
  · apply mem_of_fixed K
    intro σ hσ
    have ha := pos_stable k hk σ (fun j => hσ _ (hp j))
    have hfix : FixesConstants σ := ⟨hσ _ hl, fun j hj => hσ _ (ho j hj)⟩
    exact (neg_stable k hk σ).mp ((stable_relation k hk σ (hσ _ ht) ha).mpr hfix) i

end OZDI.FixedPair
