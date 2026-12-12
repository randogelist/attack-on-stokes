import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Farey

/-!
BX02. Each change of endpoint can be detected in a subinterval by
composition. Two overlapping subintervals that share a nonidentity
step cannot both stay triangular if the whole transition is positive.
-/
namespace KThetaAnchor.Window
open Anchor Farey

private theorem cap_mono : Monotone cap := by
  apply monotone_nat_of_le_succ
  intro i
  have hh := cap_ge_one i
  unfold cap at hh ⊢
  rw [pow_succ]
  linarith only [hh]

private theorem split_sum {u v a b : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) :
    0 < u*a + b*v ↔ 0 < u ∨ 0 < v := by
  constructor
  · intro h
    by_cases h₁ : 0 < u
    · exact Or.inl h₁
    right
    by_contra h₂
    rw [show u = 0 by omega, show v = 0 by omega, zero_mul, mul_zero, add_zero] at h
    exact lt_irrefl _ h
  · rintro (h|h)
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg hb.le hv)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu ha.le) (mul_pos hb h)

variable (F : ∀ i, Pair (cap i)) {x : ℝ} (hf : ∀ i, (F i).Inside x)
include hf

private theorem split_at_index {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) :
    (0 < (T (F i) (F k)).b ↔ 0 < (T (F i) (F j)).b ∨ 0 < (T (F j) (F k)).b) ∧
    (0 < (T (F i) (F k)).c ↔ 0 < (T (F i) (F j)).c ∨ 0 < (T (F j) (F k)).c) := by
  obtain ⟨_,hb,hc,_⟩ := T_nonnegative _ _ (cap_mono h) (hf i) (hf j)
  obtain ⟨_,hb',hc',_⟩ := T_nonnegative _ _ (cap_mono g) (hf j) (hf k)
  obtain ⟨ha,hd⟩ := Farey.diag _ _ (hf i) (hf j)
  obtain ⟨ha',hd'⟩ := Farey.diag _ _ (hf j) (hf k)
  rw [← T_comp (F i) (F j) (F k)]
  constructor
  · exact split_sum hb hb' ha' hd
  · simp only [Mat.mul]
    rw [add_comm]
    exact split_sum hc hc' hd' ha

/-- At least one denominator must change because the cap quadruples. -/
private theorem moving (i : ℕ) :
    0 < (T (F i) (F (i+1))).b ∨ 0 < (T (F i) (F (i+1))).c := by
  let A := F i
  let B := F (i+1)
  let M := T A B
  have h₁ : 1 ≤ M.a := (Farey.diag A B (hf i) (hf (i+1))).1
  have h₂ : 1 ≤ M.d := (Farey.diag A B (hf i) (hf (i+1))).2
  obtain ⟨_,hb,hc,_⟩ := T_nonnegative A B (cap_mono (Nat.le_succ i)) (hf i) (hf (i+1))
  change 0 ≤ M.b at hb
  change 0 ≤ M.c at hc
  change 0 < M.b ∨ 0 < M.c
  by_contra h
  have h₃ : M.b = 0 := by omega
  have h₄ : M.c = 0 := by omega
  have hdet : M.a*M.d = 1 := by
    have hh : M.a*M.d - M.b*M.c = 1 := T_det A B
    simpa only [h₃, zero_mul, sub_zero] using hh
  have ha : M.a = 1 := by
    linarith only [h₁, hdet, mul_le_mul_of_nonneg_left h₂ (by omega : 0 ≤ M.a)]
  have hd : M.d = 1 := by simpa only [ha, one_mul] using hdet
  have hleft : B.b = A.b*M.a + A.d*M.b := by
    simp only [M, T, Mat.mul, basis, inverse]
    linear_combination -B.b * A.det
  have hright : B.d = A.b*M.c + A.d*M.d := by
    simp only [M, T, Mat.mul, basis, inverse]
    linear_combination -B.d * A.det
  simp only [h₃,h₄,ha,hd,mul_one,mul_zero,add_zero,zero_add] at hleft hright
  have hcap : cap (i+1) = 4*cap i := by unfold cap; rw [pow_succ]; ring
  linarith only [B.gap, A.hbB, A.hdB, hleft, hright, hcap, cap_ge_one i]

private theorem overlap {i j : ℕ} (h : i ≤ j)
    (hp : (T (F i) (F (j+2))).Positive) :
    (T (F i) (F (j+1))).Positive ∨ (T (F j) (F (j+2))).Positive := by
  obtain ⟨hlb,hlc⟩ := split_at_index F hf h (Nat.le_succ j)
  obtain ⟨hrb,hrc⟩ := split_at_index F hf (Nat.le_succ j) (Nat.le_succ (j+1))
  obtain ⟨hb,hc⟩ := split_at_index F hf (h.trans (Nat.le_succ j)) (Nat.le_succ (j+1))
  obtain ⟨la,ld⟩ := Farey.diag _ _ (hf i) (hf (j+1))
  obtain ⟨ra,rd⟩ := Farey.diag _ _ (hf j) (hf (j+2))
  rcases moving F hf j with hm | hm
  · rcases hc.mp hp.2.2.1 with h₁|h₂
    · exact Or.inl ⟨la, hlb.mpr (.inr hm), h₁, ld⟩
    · exact Or.inr ⟨ra, hrb.mpr (.inl hm), hrc.mpr (.inr h₂), rd⟩
  · rcases hb.mp hp.2.1 with h₁|h₂
    · exact Or.inl ⟨la, h₁, hlc.mpr (.inr hm), ld⟩
    · exact Or.inr ⟨ra, hrb.mpr (.inr h₂), hrc.mpr (.inl hm), rd⟩

/-- A positive jump of length k ≥ 2 contains a positive two-step jump. -/
theorem BX02_window (j k : ℕ) (hk : 2 ≤ k) (hp : (T (F j) (F (j+k))).Positive) :
    ∃ i ≥ j, i + 2 ≤ j + k ∧ (T (F i) (F (i+2))).Positive := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 2 ≤ k
    · have he : j+k.succ = (j+(k-1))+2 := by omega
      rw [he] at hp
      rcases overlap F hf (show j ≤ j+(k-1) by omega) hp with hl | hr
      · rw [show j+(k-1)+1 = j+k by omega] at hl
        obtain ⟨i,hi,hi',hpos⟩ := ih h hl
        exact ⟨i,hi,by omega,hpos⟩
      · exact ⟨j+(k-1),by omega,by omega,hr⟩
    · have he : k = 1 := by omega
      subst k
      exact ⟨j,le_rfl,le_rfl,hp⟩

end KThetaAnchor.Window
