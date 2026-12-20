import CXFourthConverse.Contour.Spine.Sweep

/-! A single sequence of regular heights works for every positive integer cutoff. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open Filter
open scoped Topology

structure Supply where
  H : Heights
  upper : ∀ k : ℕ, H.val k ≤ (k:ℝ)+3
  free : ∀ k, sideFree (H.val k)
  B : ℕ → ℝ
  nonneg : ∀ k, 0 ≤ B k
  small : Tendsto (fun k : ℕ => B k / (k:ℝ)) atTop (𝓝 0)
  bound : ∀ k : ℕ, 1 ≤ k → ∀ s : ℂ,
    horizontal k (H.val k) s ∨ western k (H.val k) s → ‖zD s‖ ≤ B k

private def ell (k : ℕ) := Real.log ((k:ℝ)+5)

private theorem small_log (n : ℕ) :
    Tendsto (fun k : ℕ => ell k ^ n / (k:ℝ)) atTop (𝓝 0) := by
  have hup : Tendsto (fun k : ℕ => (k:ℝ)+5) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N,hN⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop N] with k hk
    linarith only [hN, (Nat.cast_le.mpr hk : (N:ℝ) ≤ k)]
  have he (x : ℝ) : 1*(x+5)+ -5 = x := by ring
  simpa only [Function.comp_def, he, ell] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 (-5) n one_ne_zero).comp hup

theorem supply : Nonempty Supply := by
  classical
  obtain ⟨C,hC,h⟩ := GlobalTheory.GoodHeight.exists_height
  have hb := h 1 RHRed.Box.principal RHRed.Box.primitive_one
  rw [principal_eq] at hb
  simp only [Nat.cast_one, one_mul] at hb
  choose U hl hu hh using fun k : ℕ =>
    hb ((k:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let H : Heights := ⟨U,hl⟩
  have upper (k : ℕ) : H.val k ≤ (k:ℝ)+3 := by
    change U k ≤ _
    linarith only [hu k]
  have free (k : ℕ) : sideFree (H.val k) := fun s a b c => (hh k s a b c).1
  obtain ⟨A,hA,hv⟩ := half_bound
  obtain ⟨R,hR,hr⟩ := right_bound
  let M (k : ℕ) := C * ell k ^ 2 + A * ell k
  let B (k : ℕ) := 2*M k + 2*R + 2*(1+ell k)
  have he (k : ℕ) : 0 ≤ ell k :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hm (k : ℕ) : 0 ≤ M k :=
    add_nonneg (mul_nonneg hC.le (sq_nonneg _)) (mul_nonneg hA (he k))
  refine ⟨⟨H,upper,free,B,?_,?_,?_⟩⟩
  · intro k
    have := hm k
    have h' := he k
    unfold B
    positivity
  · have hs := (((small_log 2).const_mul (2*C)).add
        ((small_log 1).const_mul (2*A+2))).add ((small_log 0).const_mul (2*R+2))
    simp only [mul_zero, add_zero] at hs
    refine hs.congr' (Eventually.of_forall fun k => ?_)
    dsimp only [B,M]
    ring
  · intro k hk s hs
    have hkl : (1:ℝ) ≤ k := by exact_mod_cast hk
    have ht : 2 ≤ H.val k := by linarith only [hkl, H.lower k]
    have hkt : (k:ℝ) ≤ H.val k := by linarith only [H.lower k]
    have hhor : ∀ z : ℂ, -(1/2:ℝ) ≤ z.re → z.re ≤ 3 → |z.im| = H.val k →
        ‖zD z‖ ≤ M k := by
      intro z a b c
      have hd : Real.log ((k:ℝ)+2) ≤ ell k := Real.log_le_log (by positivity) (by linarith)
      have hd0 : 0 ≤ Real.log ((k:ℝ)+2) := Real.log_nonneg (by linarith)
      exact (hh k z a b c).2.trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd 2) hC.le).trans
          (le_add_of_nonneg_right (mul_nonneg hA (he k))))
    have hver : ∀ z : ℂ, z.re = -(1/2:ℝ) → |z.im| ≤ H.val k → ‖zD z‖ ≤ M k := by
      intro z a b
      have hd : Real.log (|z.im|+2) ≤ ell k :=
        Real.log_le_log (by positivity) (by linarith only [b,upper k])
      exact (hv z a).trans ((mul_le_mul_of_nonneg_left hd hA).trans
        (le_add_of_nonneg_left (mul_nonneg hC.le (sq_nonneg _))))
    have hlk : Real.log k ≤ ell k := Real.log_le_log (by linarith) (by linarith)
    refine (horizontal_western ht (free k) hR hr (hm k) hhor hver k hk hkt s hs).trans ?_
    unfold B
    linarith only [hlk]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour
end
