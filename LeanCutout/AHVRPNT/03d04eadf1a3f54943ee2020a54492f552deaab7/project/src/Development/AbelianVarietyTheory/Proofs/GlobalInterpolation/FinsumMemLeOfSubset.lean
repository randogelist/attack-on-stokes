import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.LogDerivLFunctionStrip
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ImportsMore
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology

namespace GlobalTheory.ZeroWindow

theorem finsum_mem_le_of_subset {S T : Set ℂ} (hT : T.Finite) (h : S ⊆ T) (f : ℂ → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ᶠ x ∈ S, f x ≤ ∑ᶠ x ∈ T, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum f hT, finsum_mem_eq_finite_toFinset_sum f (hT.subset h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hf i
  intro x hx
  simp only [Set.Finite.mem_toFinset] at hx ⊢
  exact h hx

theorem norm_sub_le {ρ : ℂ} {t : ℝ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (h2 : |ρ.im - t| ≤ 1) :
    ‖ρ - (2 + t * I)‖ ≤ 7 / 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have a : (ρ - (2 + t * I)).re = ρ.re - 2 := by simp
  have b : (ρ - (2 + t * I)).im = ρ.im - t := by simp
  rw [a, b]
  have : |ρ.re - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  linarith

/-- A single disk estimate for primitive characters, retaining the pole correction at level one. -/
theorem _root_.GlobalTheory.LWide.primitive_disc :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → s ≠ 1 → LFunction χ s ≠ 0 →
      let S := {w : ℂ | ‖w - (2 + s.im * I)‖ ≤ 7/2 ∧ w ≠ 1 ∧ LFunction χ w = 0}
      S.Finite ∧ (∑ᶠ w ∈ S, (analyticOrderNatAt (LFunction χ) w : ℝ)) ≤ C * Real.log (N * (|s.im| + 2)) ∧
        ‖deriv (LFunction χ) s / LFunction χ s + (if N = 1 then 1 / (s - 1) else 0)
          - ∑ᶠ w ∈ S, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w)‖ ≤ C * Real.log (N * (|s.im| + 2)) := by
  obtain ⟨A, hA, hL⟩ := GlobalTheory.LWide.logDeriv_LFunction_strip
  obtain ⟨B, hB, hZ⟩ := GlobalTheory.ZetaWide.main
  refine ⟨max A B, lt_max_of_lt_left hA, fun N _ χ hp s hlo hhi hs hn => ?_⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hlog : 0 ≤ Real.log (N * (|s.im| + 2)) := Real.log_nonneg (by nlinarith [abs_nonneg s.im])
  by_cases hχ : χ = 1
  · have hq : N = 1 := by simpa [DirichletCharacter.IsPrimitive, hχ, conductor_one] using hp.symm
    subst hq
    simp only [LFunction_modOne_eq] at hn ⊢
    simp only [if_pos rfl, Nat.cast_one, one_mul] at hlog ⊢
    obtain ⟨hfin, hcount, hderiv⟩ := hZ s hlo hhi hs hn
    have hab := mul_le_mul_of_nonneg_right (le_max_right A B) hlog
    exact ⟨hfin, hcount.trans hab, hderiv.trans hab⟩
  · have heq : {w : ℂ | ‖w - (2 + s.im * I)‖ ≤ 7/2 ∧ w ≠ 1 ∧ LFunction χ w = 0} =
        {w : ℂ | ‖w - (2 + s.im * I)‖ ≤ 7/2 ∧ LFunction χ w = 0} := by
      ext w
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun hw => LFunction_apply_one_ne_zero hχ (hw ▸ h.2), h.2⟩⟩
    dsimp only
    have hNne : N ≠ 1 := by rintro rfl; exact hχ (DirichletCharacter.level_one χ)
    rw [heq, if_neg hNne, add_zero]
    obtain ⟨hfin, hcount, hderiv⟩ := hL N χ hχ s hlo hhi hn
    have hab := mul_le_mul_of_nonneg_right (le_max_left A B) hlog
    exact ⟨hfin, hcount.trans hab, hderiv.trans hab⟩

theorem _root_.GlobalTheory.ZeroWindow.count_zeros_window : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ t : ℝ,
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧ LFunction χ ρ = 0}.Finite ∧
    ∑ᶠ ρ ∈ {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧ LFunction χ ρ = 0},
      ((analyticOrderNatAt (LFunction χ) ρ : ℕ) : ℝ) ≤ C * Real.log (N * (|t| + 2)) := by
  obtain ⟨C, hC, hdisc⟩ := GlobalTheory.LWide.primitive_disc
  refine ⟨C, hC, fun N _ χ hp t => ?_⟩
  let s : ℂ := ⟨2, t⟩
  have hs : s ≠ 1 := fun h => (by norm_num : (2 : ℝ) ≠ 1) (congrArg Complex.re h)
  obtain ⟨hfin, hsum, _⟩ := hdisc N χ hp s (by norm_num [s]) le_rfl hs
    (LFunction_ne_zero_of_one_le_re χ (Or.inr hs) (by norm_num [s]))
  have hsub : {w : ℂ | 0 < w.re ∧ w.re < 1 ∧ |w.im - t| ≤ 1 ∧ LFunction χ w = 0} ⊆
      {w : ℂ | ‖w - (2 + t * I)‖ ≤ 7/2 ∧ w ≠ 1 ∧ LFunction χ w = 0} := by
    rintro w ⟨h0, h1, ht, hw⟩
    refine ⟨norm_sub_le h0 h1 ht, ?_, hw⟩
    rintro rfl
    simp at h1
  exact ⟨hfin.subset hsub, (finsum_mem_le_of_subset hfin hsub _ (fun _ => Nat.cast_nonneg _)).trans hsum⟩

end GlobalTheory.ZeroWindow
