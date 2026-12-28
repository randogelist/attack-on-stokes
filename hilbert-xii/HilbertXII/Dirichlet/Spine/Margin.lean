import HilbertXII.Dirichlet.Spine.Family
import HilbertXII.Dirichlet.Spine.Energy

/-! Pass from integral seed digits in the auxiliary field to the single
scaled integer used for each mode in (180). -/
noncomputable section
namespace HilbertXII.Dirichlet
open Filter
open scoped Topology

private theorem reverse_geometric (M : ℝ) (l : ℕ) :
    (∑ j : Fin l, M ^ (l - (j.val + 1)) * (M - 1)) = M ^ l - 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [ih, pow_succ]
      ring

variable {P G : Type*} [Field P] [NumberField P] [CommGroup G] [Fintype G]
  {l M r : ℕ}

/-- Only the individual digits need lifts to the number field. -/
def LiftedDigits (σ : P →+* ℂ) (M r : ℕ) (U : Fin l → G → ℂ) : Prop :=
  ∀ χ : G →* ℂˣ, χ ≠ 1 → ∃ b : Fin l → P, ∀ j,
    IsIntegral ℤ (b j) ∧ σ (b j) = (r : ℂ) * mode χ (U j) ∧
    ∀ τ : P →+* ℂ, ‖τ (b j)‖ ≤ (M : ℝ) - 1

theorem LiftedDigits.scale {σ : P →+* ℂ} {U : Fin l → G → ℂ}
    (h : LiftedDigits σ M r U) (hM : 2 ≤ M) (χ : G →* ℂˣ) (hn : χ ≠ 1) :
    ∃ x : P, IsIntegral ℤ x ∧
      σ x = (r : ℂ) * (M : ℂ) ^ l * mode χ (assemble M U) ∧
      ∀ τ : P →+* ℂ, ‖τ x‖ ≤ (M : ℝ) ^ l := by
  obtain ⟨b, hb⟩ := h χ hn
  let x := ∑ j : Fin l, (M : P) ^ (l - (j.val + 1)) * b j
  refine ⟨x, ?_, ?_, ?_⟩
  · apply IsIntegral.sum
    intro j _
    have hi : IsIntegral ℤ (M : P) := isIntegral_natCast _
    exact (hi.pow _).mul (hb j).1
  · unfold x
    rw [map_sum, mode_assemble M U hn, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (M : ℂ) ^ l =
        (M : ℂ) ^ (l - (j.val + 1)) * (M : ℂ) ^ (j.val + 1) := by
      rw [← pow_add, Nat.sub_add_cancel j.isLt]
    rw [map_mul, map_pow, map_natCast, (hb j).2.1, hpow]
    field_simp
  · intro τ
    unfold x
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin l, (M : ℝ) ^ (l - (j.val + 1)) * ((M : ℝ) - 1) := by
        refine Finset.sum_le_sum ?_
        intro j _
        rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left ((hb j).2.2 τ) (by positivity)
      _ ≤ _ := by rw [reverse_geometric]; linarith

/-- The extension witnessing ordinary and analytic agreement has one
common neighborhood of quantitative separation. -/
theorem row_separation {A : PrimeIndex} {cls : ℕ → G} {a : Fin l → Seed}
    {U : Fin l → G → ℂ} {D k : ℕ} {σ : P →+* ℂ}
    (h : A.RowAtOne cls a dyadic M (assemble M U)) (hd : DigitBounds M r U)
    (hs : ∀ χ, ∃ j, mode χ (U j) ≠ 0) (hl : LiftedDigits σ M r U)
    (hr : r ≤ D) (hD : 0 < D) (hk : Module.finrank ℚ P ≤ k * D) :
    ∃ V : G → ℂ → ℂ, (∀ g, AnalyticAt ℂ (V g) 1) ∧
      (∀ g, V g 1 = assemble M U g) ∧
      (∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re → ∀ g, V g s = A.rightRow cls a M g s) ∧
      (∀ t : G, t ≠ 1 → 2 * modeMargin M l D k ^ 2 ≤ displacement (assemble M U) t) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℂ, dist s 1 < ε →
        ∀ t : G, t ≠ 1 → modeMargin M l D k ^ 2 / 2 ≤ displacement (fun g => V g s) t := by
  obtain ⟨V, ha, hv, he⟩ := h.holomorphic
  refine ⟨V, ha, hv, he, ?_⟩
  have hv' : (fun g => V g 1) = assemble M U := funext hv
  have ht := scaled_displacement_near_one V (fun g => (ha g).continuousAt)
    (l := l) σ hd.base hr hD hk (by rw [hv', assemble_sum])
    (by rw [hv']; exact all_modes hd hs) hd.scale (by rw [hv']; exact hl.scale hd.base)
  rw [hv'] at ht
  exact ht

end HilbertXII.Dirichlet
end
