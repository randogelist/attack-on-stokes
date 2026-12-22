import URHStrong.Spine.PickMap

/-!
Finite disk interpolation. The zero-datum step factors out exactly one
half-plane Blaschke factor. Singular pivots return a constant of modulus one.
-/
set_option autoImplicit false
noncomputable section
namespace URHStrong.PickProof

def Solvable (n : ℕ) : Prop :=
  ∀ (x w : Fin n → ℝ), (∀ i, 0 < x i) → Function.Injective x → ps (K x w) →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F rightDomain ∧
      (∀ s ∈ rightDomain, ‖F s‖ ≤ 1) ∧ ∀ i, F (point (x i)) = (w i : ℂ)

theorem solve_zero {n : ℕ} (ih : Solvable n) {x w : Fin (n+1) → ℝ}
    (hx : ∀ i, 0 < x i) (hi : Function.Injective x) (hp : ps (K x w)) (hw : w 0 = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F rightDomain ∧
      (∀ s ∈ rightDomain, ‖F s‖ ≤ ‖phi (x 0) s‖) ∧
      ∀ i, F (point (x i)) = (w i : ℂ) := by
  let y : Fin n → ℝ := fun i => x i.succ
  have hy : Function.Injective y := by
    intro i j e
    have he : i.succ = j.succ := hi e
    exact Fin.ext (Nat.succ.inj (congrArg (fun k : Fin (n+1) => k.val) he))
  obtain ⟨g, hg, hb, hv⟩ :=
    ih y (drop x w) (fun i => hx i.succ) hy (K_drop hx hi hp hw)
  refine ⟨fun s => phi (x 0) s * g s, (phi_diff (hx 0)).mul hg, ?_, ?_⟩
  · intro s hs
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb s hs)
  intro i
  cases i using Fin.cases with
  | zero => simp [phi_point, ratio, hw]
  | succ j =>
    have hn := ratio_ne (hx 0) (hx j.succ) (fun e => Fin.succ_ne_zero j (hi e))
    change phi (x 0) (point (y j)) * g (point (y j)) = _
    rw [phi_point, hv j, ← Complex.ofReal_mul]
    change ((ratio (x 0) (x j.succ) * (w j.succ / ratio (x 0) (x j.succ)) : ℝ) : ℂ) = _
    rw [mul_div_cancel₀ _ hn]

theorem solve (n : ℕ) : Solvable n := by
  induction n with
  | zero =>
    intro x w _ _ _
    exact ⟨fun _ => 0, differentiableOn_const _, fun _ _ => by simp, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro x w hx hi hp
    rcases (K_bound hx hp 0).eq_or_lt with he | ha
    · refine ⟨fun _ => (w 0 : ℂ), differentiableOn_const _, ?_, ?_⟩
      · intro s _
        rw [Complex.norm_real, Real.norm_eq_abs]
        apply le_of_sq_le_sq _ zero_le_one
        rw [sq_abs, he, one_pow]
      · intro i
        rw [K_constant hx hp he i]
    · let u : Fin (n+1) → ℝ := fun i => reduce (w 0) (w i)
      have hu : u 0 = 0 := by simp [u, reduce]
      have hpu : ps (K x u) := K_reduce hx hp ha
      obtain ⟨g, hg, hb, hv⟩ := solve_zero ih hx hi hpu hu
      have hlt : ∀ s ∈ rightDomain, ‖g s‖ < 1 :=
        fun s hs => (hb s hs).trans_lt (phi_disc (hx 0) hs).2
      refine ⟨fun s => psi (w 0) (g s), psi_diff ha hg hlt,
        fun s hs => (psi_disc ha (hlt s hs)).2.le, ?_⟩
      intro i
      change psi (w 0) (g (point (x i))) = (w i : ℂ)
      rw [hv i]
      exact psi_value ha (K_bound hx hp i)

end URHStrong.PickProof
end
