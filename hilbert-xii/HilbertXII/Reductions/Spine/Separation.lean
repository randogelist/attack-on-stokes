import HilbertXII.Reductions.Spine.Sparse
import HilbertXII.Dirichlet.Spine.Margin

/-! BX118. Equation (200) from integral lifts, retaining the exact
exponent [P:ℚ]−1. Only one summand survives in each nontrivial mode. -/
noncomputable section
namespace HilbertXII.Reductions
open HilbertXII.Dirichlet Filter
open scoped Topology

variable {G Ω P : Type*} [CommGroup G] [Fintype G] [Field P] [NumberField P]
  {l r : ℕ} {U : Fin l → G → ℂ} {label : (G →* ℂˣ) → Ω} {seed : Fin l → Ω}

def sparseMargin (r : ℕ) (R : ℝ) (degree : ℕ) : ℝ := ((r : ℝ) * R ^ (degree-1))⁻¹

/-- R can be taken to be |G| A in the notation of (200). -/
theorem sparse_margin (ι : P →+* ℂ) {R : ℝ} (hR : 1 ≤ R) (hr : 0 < r)
    (hs : ∀ i χ, mode χ (U i) ≠ 0 ↔ label χ = seed i) (hi : Function.Injective seed)
    (hc : ∀ χ, χ ≠ 1 → ∃ i, label χ = seed i)
    (hl : ∀ χ, χ ≠ 1 → ∀ i, ∃ x : P, IsIntegral ℤ x ∧
      ι x = (r : ℂ) * mode χ (U i) ∧ ∀ τ : P →+* ℂ, ‖τ x‖ ≤ R)
    (χ : G →* ℂˣ) :
    sparseMargin r R (Module.finrank ℚ P) ≤ ‖mode χ (assemble 1 U)‖ := by
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r from hr)
  have hp : 0 < R := zero_lt_one.trans_le hR
  unfold sparseMargin
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  by_cases hn : χ = 1
  · rw [hn, mode_one, assemble_sum, norm_one]
    rw [mul_one]
    exact hr'.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR))
  obtain ⟨i, he⟩ := hc χ hn
  obtain ⟨x, hx, hσ, ht⟩ := hl χ hn i
  have hnz : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hσ
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') ((hs i χ).mpr he) hσ.symm
  have hb := integer_norm_lower ι hx hnz ht
  rw [hσ, norm_mul, Complex.norm_natCast] at hb
  rw [selected_mode hs hi hn he]
  calc
    (1 : ℝ) ≤ _ := hb
    _ = _ := by ring

theorem sparse_separation {A : PrimeIndex} {cls : ℕ → G} {a : Fin l → Seed}
    (h : A.RowAtOne cls a dyadic 1 (assemble 1 U))
    (ι : P →+* ℂ) {R : ℝ} (hR : 1 ≤ R) (hr : 0 < r)
    (hs : ∀ i χ, mode χ (U i) ≠ 0 ↔ label χ = seed i) (hi : Function.Injective seed)
    (hc : ∀ χ, χ ≠ 1 → ∃ i, label χ = seed i)
    (hl : ∀ χ, χ ≠ 1 → ∀ i, ∃ x : P, IsIntegral ℤ x ∧
      ι x = (r : ℂ) * mode χ (U i) ∧ ∀ τ : P →+* ℂ, ‖τ x‖ ≤ R) :
    let δ := sparseMargin r R (Module.finrank ℚ P)
    ∃ V : G → ℂ → ℂ, (∀ g, AnalyticAt ℂ (V g) 1) ∧
      (∀ g, V g 1 = assemble 1 U g) ∧
      (∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re → ∀ g, V g s = A.rightRow cls a 1 g s) ∧
      (∀ t : G, t ≠ 1 → 2 * δ ^ 2 ≤ displacement (assemble 1 U) t) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℂ, dist s 1 < ε →
        ∀ t : G, t ≠ 1 → δ ^ 2 / 2 ≤ displacement (fun g => V g s) t := by
  intro δ
  obtain ⟨V, ha, hv, he⟩ := h.holomorphic
  refine ⟨V, ha, hv, he, ?_⟩
  have hv' : (fun g => V g 1) = assemble 1 U := funext hv
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hd : 0 < δ := by unfold δ sparseMargin; positivity
  have ht := displacement_near_one V (fun g => (ha g).continuousAt) hd
    (by rw [hv']; exact sparse_margin ι hR hr hs hi hc hl)
  rwa [hv'] at ht

end HilbertXII.Reductions
end
