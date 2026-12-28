import CanonicalURH.M149Transfer.Spine.Window

/-! The finite extraction step in BX47 and BX49. The same coefficient
vector controls its whole prefix and the late selected slice. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer
namespace Blocks
variable {L : ℕ} (B : Blocks L)

theorem near_minimum (J : ℕ) :
    ∃ q : Coeff L, 0 < mass q ∧ B.cost J q / mass q < 2 * B.mu J := by
  by_contra! h
  have hh : 2 * B.mu J ≤ B.mu J := by
    change 2 * B.mu J ≤ sInf
      {r : ℝ | ∃ q : Coeff L, 0 < mass q ∧ r = B.cost J q / mass q}
    apply le_csInf
    · exact ⟨B.cost J (unitPoly L) / mass (unitPoly L),unitPoly L,by simp,rfl⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact h q hq
  linarith [B.one_le_mu J]

private theorem step_log (j : ℕ) :
    Real.log ((j : ℝ)+2) - Real.log ((j : ℝ)+1) ≤ 1 / ((j : ℝ)+1) := by
  have hp : (0 : ℝ) < (j : ℝ)+1 := by positivity
  have hq : (0 : ℝ) < (j : ℝ)+2 := by positivity
  rw [← Real.log_div hq.ne' hp.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans
  apply le_of_eq
  field_simp <;> ring

/-- A lower bound on every late slice has a logarithmic prefix cost. -/
theorem late_cost (q : Coeff L) (ε : ℝ) (he : 0 < ε) (N J : ℕ) (hJ : N ≤ J)
    (h : ∀ k, N ≤ k → k < J → ε * mass q ≤ B.slice k q) :
    ε * mass q * (Real.log ((J : ℝ)+1) - Real.log ((N : ℝ)+1)) ≤ B.cost J q := by
  induction J, hJ using Nat.le_induction with
  | base =>
    rw [sub_self, mul_zero]
    exact (mass_nonneg q).trans (B.mass_le_cost N q)
  | succ j hj ih =>
    have prev := ih (fun k hk hkj => h k hk (by omega))
    have step := mul_le_mul_of_nonneg_left (step_log j)
      (mul_nonneg he.le (mass_nonneg q))
    have hstep : ε * mass q * (Real.log ((j : ℝ)+2) - Real.log ((j : ℝ)+1)) ≤
        B.slice j q / ((j : ℝ)+1) := by
      apply step.trans
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (h j hj (by omega)) (by positivity)
    have hcost : B.cost (j+1) q = B.cost j q + B.slice j q / ((j : ℝ)+1) := by
      simp only [cost, Finset.sum_range_succ, add_assoc]
    rw [hcost, Nat.cast_succ, show (j : ℝ)+1+1 = (j : ℝ)+2 by ring]
    linarith only [prev,hstep]

/-- A logarithmic gap for the first index t with J ≤ (t+1)².
The natural exponent of the slice indexed by t is t+1. -/
private theorem square_cut {J N : ℕ} (hJ : max 16 ((N+1)^2) ≤ J) :
    ∃ t : ℕ, N ≤ t ∧ t ≤ J ∧ J ≤ (t+1)^2 ∧
      4 * Real.log ((t : ℝ)+1) ≤ 3 * Real.log ((J : ℝ)+1) := by
  have hex : ∃ t : ℕ, J ≤ (t+1)^2 := ⟨J, by nlinarith⟩
  let t := Nat.find hex
  have ht : J ≤ (t+1)^2 := Nat.find_spec hex
  have htJ : t ≤ J := Nat.find_min' hex (by nlinarith : J ≤ (J+1)^2)
  have hN : N ≤ t := by
    have hh := (le_max_right 16 ((N+1)^2)).trans hJ
    by_contra! h
    have hl : (t+1)^2 < (N+1)^2 := by
      have htn : t+1 ≤ N := by omega
      have hm := Nat.mul_le_mul htn htn
      nlinarith
    exact (not_lt_of_ge (hh.trans ht)) hl
  have hsq : t^2 ≤ J := by
    by_cases h : t = 0
    · simp [h]
    · have hlt : ¬ J ≤ (t-1+1)^2 := Nat.find_min hex (show t - 1 < t by omega)
      rw [show t-1+1 = t by omega] at hlt
      exact (lt_of_not_ge hlt).le
  have hreal : (t : ℝ)^2 ≤ J := by exact_mod_cast hsq
  have hj : (16 : ℝ) ≤ J := by exact_mod_cast (show 16 ≤ J by omega)
  have hu : ((t : ℝ)+1)^2 ≤ 4*((J : ℝ)+1) := by
    nlinarith [sq_nonneg ((t : ℝ)-1)]
  have hp : ((t : ℝ)+1)^4 ≤ ((J : ℝ)+1)^3 := by
    calc
      _ = (((t : ℝ)+1)^2)^2 := by ring
      _ ≤ (4*((J : ℝ)+1))^2 := pow_le_pow_left₀ (by positivity) hu _
      _ = 16 * ((J : ℝ)+1)^2 := by ring
      _ ≤ ((J : ℝ)+1) * ((J : ℝ)+1)^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by ring
  refine ⟨t,hN,htJ,ht,?_⟩
  have hs := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at hs
  norm_num at hs
  exact hs

/-- Prefix and slice estimates hold for one and the same direction. -/
def LateSmall : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ J k : ℕ, N ≤ k ∧ k < J ∧ J ≤ (k+1)^2 ∧ ∃ q : Coeff L, 0 < mass q ∧
      B.cost J q / mass q < 2 * B.mu J ∧
      B.cost J q / mass q ≤ ε * Real.log ((J : ℝ)+1) ∧
      B.slice k q ≤ ε * mass q

theorem lateSmall_of_often (h : SmallOften B.mu) : B.LateSmall := by
  intro ε he N
  obtain ⟨J,hJ,hμ⟩ := h (ε/8) (by positivity) (max 16 ((N+1)^2))
  obtain ⟨t,hNt,htJ,ht,hgap⟩ := square_cut hJ
  obtain ⟨q,hq,hnear⟩ := B.near_minimum J
  have hsmall : B.cost J q / mass q < (ε/4) * Real.log ((J : ℝ)+1) := by
    linarith only [hnear,hμ]
  have hpos : 0 ≤ Real.log ((J : ℝ)+1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg J))
  have hk : ∃ k, t ≤ k ∧ k < J ∧ B.slice k q ≤ ε * mass q := by
    by_contra! hb
    have hlow := B.late_cost q ε he t J htJ (fun k hk hkJ => (hb k hk hkJ).le)
    have hu := (div_lt_iff₀ hq).mp hsmall
    have ht' := mul_le_mul_of_nonneg_left hgap (mul_nonneg he.le hq.le)
    linarith only [hlow, hu, ht']
  obtain ⟨k,hk,hkj,hs⟩ := hk
  have hcut : J ≤ (k+1)^2 :=
    ht.trans (pow_le_pow_left₀ (by omega) (by omega : t+1 ≤ k+1) 2)
  exact ⟨J,k,hNt.trans hk,hkj,hcut,q,hq,hnear,
    hsmall.le.trans (mul_le_mul_of_nonneg_right (by linarith) hpos),hs⟩

end Blocks
end UniversalRHTransfer
end
