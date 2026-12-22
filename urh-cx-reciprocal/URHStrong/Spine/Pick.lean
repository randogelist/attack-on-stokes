import URHStrong.Spine.PickCayley

/-! Exact interpolation and the quantitative bound anchored at the node 6. -/
set_option autoImplicit false
noncomputable section
namespace URHStrong
namespace PickProof

private theorem phi_norm (s : ℂ) (hs : s ∈ rightDomain) :
    1 - ‖phi (11/2) s‖^2 = 11 * (2*s.re-1) / ‖s+5‖^2 := by
  have ha : (0:ℝ) < 11/2 := by norm_num
  have he : s - 1/2 + (((11/2 : ℝ)) : ℂ) = s + 5 := by push_cast; ring
  have h := phi_gap (11/2) s
  rw [he] at h
  have hn := (phi_disc ha hs).1
  rw [he] at hn
  have hp := norm_pos_iff.mpr hn
  rw [phi, norm_div, div_pow, he]
  apply (eq_div_iff (pow_ne_zero 2 hp.ne')).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')]
  linarith only [h]

theorem anchored_bound (a : ℝ) (s : ℂ) (hs : s ∈ rightDomain) :
    4*a / (1 - ‖phi (11/2) s‖^2) = 4*a*‖s+5‖^2 / (11*(2*s.re-1)) := by
  rw [phi_norm s hs, div_eq_mul_inv, inv_div, ← mul_div_assoc]

end PickProof

open PickProof

theorem pick_growth (h : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hp : ∀ v : Fin d → ℝ, 0 ≤ URHConditional.quad (URHConditional.kernel h) d v) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f rightDomain ∧
      (∀ s ∈ rightDomain, 0 ≤ (f s).re) ∧
      (∀ i : ℕ, i < d → f (node i) = (h i : ℂ)) ∧
      ∀ s ∈ rightDomain, ‖f s‖ ≤ 4 * h 0 * ‖s+5‖^2 / (11*(2*s.re-1)) := by
  cases d with
  | zero => omega
  | succ n =>
    let x : Fin (n+1) → ℝ := fun i => 11/2 + (i.val : ℝ)
    let y : Fin (n+1) → ℝ := fun i => h i.val
    have hx : ∀ i, 0 < x i := fun i => by unfold x; positivity
    have hi : Function.Injective x := by
      intro i j e
      change 11/2 + (i.val : ℝ) = 11/2 + (j.val : ℝ) at e
      exact Fin.ext (Nat.cast_injective (add_left_cancel e))
    have he (i j : Fin (n+1)) :
        J x y i j = URHConditional.kernel h i.val j.val := by
      unfold J URHConditional.kernel x y
      rw [show (11:ℝ)/2 + i.val + (11/2 + (j.val:ℝ)) =
        11 + (i.val:ℝ) + (j.val:ℝ) by ring]
    have hJ : ps (J x y) := by
      intro v
      simp only [he]
      exact hp v
    obtain ⟨f, hf, hr, hv, hb⟩ := solve_positive hx hi hJ
    refine ⟨f, hf, hr, ?_, ?_⟩
    · intro i hlt
      let j : Fin (n+1) := ⟨i, hlt⟩
      have hj : point (x j) = node i := by
        unfold point x node
        change (((11/2 + (i : ℝ) : ℝ) : ℂ) + 1/2) = _
        push_cast
        ring
      rw [← hj]
      exact hv j
    · intro s hs
      have hx0 : x 0 = 11/2 := by simp [x]
      have hy0 : y 0 = h 0 := by simp [y]
      have ht := hb s hs
      rw [hx0, hy0, anchored_bound _ s hs] at ht
      exact ht

theorem pick_exact (h : ℕ → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hp : ∀ v : Fin d → ℝ, 0 ≤ URHConditional.quad (URHConditional.kernel h) d v) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f rightDomain ∧
      (∀ s ∈ rightDomain, 0 ≤ (f s).re) ∧
      ∀ i : ℕ, i < d → f (node i) = (h i : ℂ) := by
  obtain ⟨f, hf, hr, hv, _⟩ := pick_growth h d hd hp
  exact ⟨f, hf, hr, hv⟩

end URHStrong
end
