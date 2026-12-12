import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Anchor
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
BX01. Coordinates are column vectors. The four integer entries of a matrix
are stored in column order. Polynomial substitutions are defined over an
arbitrary commutative ring, including at a zero denominator.
-/
namespace KThetaAnchor.Farey
open KThetaAnchor.Anchor
noncomputable section

variable {B C D : ℤ} {x : ℝ}

structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Mat.det (M : Mat) : ℤ := M.a*M.d - M.b*M.c

def Mat.mul (M N : Mat) : Mat :=
  ⟨M.a*N.a + M.c*N.b, M.b*N.a + M.d*N.b,
   M.a*N.c + M.c*N.d, M.b*N.c + M.d*N.d⟩

def Mat.Positive (M : Mat) : Prop :=
  0 < M.a ∧ 0 < M.b ∧ 0 < M.c ∧ 0 < M.d

def Mat.Nonnegative (M : Mat) : Prop :=
  0 ≤ M.a ∧ 0 ≤ M.b ∧ 0 ≤ M.c ∧ 0 ≤ M.d

def basis (F : Pair B) : Mat := ⟨F.a, F.b, F.c, F.d⟩
def inverse (F : Pair B) : Mat := ⟨-F.d, F.b, F.c, -F.a⟩
def T (F : Pair B) (G : Pair C) : Mat := (inverse F).mul (basis G)
def one : Mat := ⟨1, 0, 0, 1⟩

theorem mul_assoc (L M N : Mat) : (L.mul M).mul N = L.mul (M.mul N) := by
  simp only [Mat.mul]
  congr 1 <;> ring

theorem mul_one (L : Mat) : L.mul one = L := by
  cases L
  simp [Mat.mul, one]

theorem det_mul (L M : Mat) : (L.mul M).det = L.det*M.det := by
  simp only [Mat.det, Mat.mul]
  ring

theorem cancellation (F : Pair B) : (basis F).mul (inverse F) = one := by
  simp only [Mat.mul, basis, inverse, one]
  congr 1
  · linear_combination F.det
  · ring
  · ring
  · linear_combination F.det

theorem T_self (F : Pair B) : T F F = one := by
  simp only [T, Mat.mul, basis, inverse, one]
  congr 1
  · linear_combination F.det
  · ring
  · ring
  · linear_combination F.det

theorem T_det (F : Pair B) (G : Pair C) : (T F G).det = 1 := by
  have hi : (inverse F).det = -1 := by
    simp only [inverse, Mat.det]
    linear_combination -F.det
  have hg : (basis G).det = -1 := by
    simp only [basis, Mat.det]
    linear_combination -G.det
  simp only [T, det_mul, hi, hg] <;> norm_num

theorem T_comp (F : Pair B) (G : Pair C) (J : Pair D) :
    (T F G).mul (T G J) = T F J := by
  unfold T
  rw [← mul_assoc, mul_assoc (inverse F) (basis G), cancellation, mul_one]

theorem T_reverse (F : Pair B) (G : Pair C) :
    (T F G).mul (T G F) = one := by rw [T_comp, T_self]

variable {R : Type*} [CommRing R]

def Mat.act (M : Mat) (v : R × R) : R × R :=
  ((M.a : R)*v.1 + (M.c : R)*v.2, (M.b : R)*v.1 + (M.d : R)*v.2)

theorem act_mul (L M : Mat) (v : R × R) :
    (L.mul M).act v = L.act (M.act v) := by
  apply Prod.ext <;> simp only [Mat.act, Mat.mul, Int.cast_add, Int.cast_mul] <;> ring

theorem act_one (v : R × R) : one.act v = v := by simp [one, Mat.act]

def errorsAt (F : Pair B) (z : R) : R × R := (inverse F).act (z,1)

theorem errorsAt_real (F : Pair B) (z : ℝ) :
    errorsAt F z = (F.right z, F.left z) := by
  apply Prod.ext <;> simp only [errorsAt, Mat.act, inverse, Int.cast_neg,
    Pair.left, Pair.right] <;> ring

theorem recover (F : Pair B) (z : R) :
    (basis F).act (errorsAt F z) = (z,1) := by
  rw [errorsAt, ← act_mul, cancellation, act_one]

theorem errorsAt_transport (F : Pair B) (G : Pair C) (z : R) :
    (T F G).act (errorsAt G z) = errorsAt F z := by
  rw [T, act_mul, recover, errorsAt]

/-- The symmetric matrix is represented by its entries 11, 12, 22. -/
def gram (v : R × R) : R × R × R := (v.1^2, v.1*v.2, v.2^2)

def Mat.congruence (M : Mat) (g : R × R × R) : R × R × R :=
  ((M.a : R)^2*g.1 + (2 : R)*M.a*M.c*g.2.1 + (M.c : R)^2*g.2.2,
   (M.a : R)*M.b*g.1 + ((M.a : R)*M.d + (M.b : R)*M.c)*g.2.1 + (M.c : R)*M.d*g.2.2,
   (M.b : R)^2*g.1 + (2 : R)*M.b*M.d*g.2.1 + (M.d : R)^2*g.2.2)

theorem gram_act (M : Mat) (v : R × R) :
    gram (M.act v) = M.congruence (gram v) := by
  simp only [gram, Mat.act, Mat.congruence]
  congr 1
  · ring
  · congr 1 <;> ring

theorem gram_transport (F : Pair B) (G : Pair C) (z : R) :
    gram (errorsAt F z) = (T F G).congruence (gram (errorsAt G z)) := by
  rw [← errorsAt_transport F G z, gram_act]

def homogenize (Q : Polynomial ℤ) (h : ℕ) (v : R × R) : R :=
  ∑ i ∈ Q.support, (Q.coeff i : R) * v.1^i * v.2^(h-i)

def certificate (F : Pair B) (Q : Polynomial ℤ) (h : ℕ) (v : R × R) : R :=
  homogenize Q h ((basis F).act v)

theorem certificate_eval (F : Pair B) (Q : Polynomial ℤ) (h : ℕ) (z : R) :
    certificate F Q h (errorsAt F z) = Q.eval₂ (Int.castRingHom R) z := by
  rw [certificate, recover, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp [homogenize]

theorem certificate_transport (F : Pair B) (G : Pair C) (Q : Polynomial ℤ)
    (h : ℕ) (v : R × R) :
    certificate G Q h v = certificate F Q h ((T F G).act v) := by
  have hi : one.mul (basis G) = basis G := by simp [one, basis, Mat.mul]
  unfold certificate T
  rw [← act_mul, ← mul_assoc, cancellation, hi]

theorem homogeneous_degree (Q : Polynomial ℤ) {h : ℕ} (hQ : Q.natDegree ≤ h)
    (t : R) (v : R × R) :
    homogenize Q h (t*v.1,t*v.2) = t^h * homogenize Q h v := by
  unfold homogenize
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hle : i ≤ h := (Polynomial.le_natDegree_of_mem_supp i hi).trans hQ
  have hpow : t^i * t^(h-i) = t^h := by rw [← pow_add, Nat.add_sub_of_le hle]
  simp only [mul_pow]
  calc
    _ = (t^i * t^(h-i)) * ((Q.coeff i : R) * v.1^i * v.2^(h-i)) := by ring
    _ = _ := by rw [hpow]

/-- Reflection exchanges the two endpoints, negating their numerators. -/
def flip (F : Pair B) : Pair B where
  a := -F.c
  b := F.d
  c := -F.a
  d := F.b
  hb := F.hd
  hd := F.hb
  hbB := F.hdB
  hdB := F.hbB
  gap := by rw [add_comm]; exact F.gap
  det := by linear_combination F.det

theorem flip_left (F : Pair B) : (flip F).left (-x) = F.right x := by
  simp only [flip, Pair.left, Pair.right, Int.cast_neg]
  ring

theorem flip_inside (F : Pair B) (hf : F.Inside x) : (flip F).Inside (-x) := by
  refine ⟨by rw [flip_left]; exact hf.2, ?_⟩
  have ht := hf.1
  simp only [flip, Pair.right, Int.cast_neg]
  unfold Pair.left at ht
  linarith only [ht]

theorem flip_T (F : Pair B) (G : Pair C) :
    (T (flip F) (flip G)).b = (T F G).c := by
  simp only [T, inverse, basis, Mat.mul, flip]
  ring

private theorem diag (F : Pair B) (G : Pair C) (hf : F.Inside x) (hg : G.Inside x) :
    0 < (T F G).a ∧ 0 < (T F G).d := by
  have hb : (0 : ℝ) < F.b := by exact_mod_cast (show 0 < F.b from F.hb)
  have hd : (0 : ℝ) < F.d := by exact_mod_cast (show 0 < F.d from F.hd)
  have hb' : (0 : ℝ) < G.b := by exact_mod_cast (show 0 < G.b from G.hb)
  have hd' : (0 : ℝ) < G.d := by exact_mod_cast (show 0 < G.d from G.hd)
  have l := mul_pos hb' hf.2
  have r := mul_pos hd hg.1
  have s := mul_pos hd' hf.1
  have t := mul_pos hb hg.2
  unfold Pair.left at r s
  unfold Pair.right at l t
  simp only [T, inverse, basis, Mat.mul]
  constructor
  · have h : (0 : ℝ) < -(F.d : ℝ)*G.a + (F.c : ℝ)*G.b := by linarith only [l,r]
    exact_mod_cast h
  · have h : (0 : ℝ) < (F.b : ℝ)*G.c + -(F.a : ℝ)*G.d := by linarith only [s,t]
    exact_mod_cast h

private theorem bottom_nonneg (F : Pair B) (G : Pair C) (hBC : B ≤ C)
    (hf : F.Inside x) (hg : G.Inside x) : 0 ≤ (T F G).b := by
  have ht : 1 ≤ (T F G).d := (diag F G hf hg).2
  have h : (T F G).d * G.b = F.b + (T F G).b * G.d := by
    simp only [T, inverse, basis, Mat.mul]
    linear_combination F.b * G.det
  by_contra hn
  have ht' : (T F G).b ≤ -1 := by omega
  have hb : 0 ≤ G.b := by have := G.hb; omega
  have hd : 0 ≤ G.d := by have := G.hd; omega
  linarith only [h, G.gap, F.hbB, hBC, mul_le_mul_of_nonneg_right ht hb,
    mul_le_mul_of_nonneg_right ht' hd]

theorem T_nonnegative (F : Pair B) (G : Pair C) (hBC : B ≤ C)
    (hf : F.Inside x) (hg : G.Inside x) : (T F G).Nonnegative := by
  obtain ⟨ha,hd⟩ := diag F G hf hg
  refine ⟨ha.le, bottom_nonneg F G hBC hf hg, ?_, hd.le⟩
  rw [← flip_T]
  exact bottom_nonneg _ _ hBC (flip_inside F hf) (flip_inside G hg)

/-- The last denominator congruent to d modulo b at cap C. -/
def cut (C b d : ℤ) := d + b*((C-d)/b)

theorem cut_bounds (C d : ℤ) {b : ℤ} (hb : 0 < b) :
    cut C b d ≤ C ∧ C < cut C b d + b := by
  have h := Int.emod_add_mul_ediv (C-d) b
  have h₀ := Int.emod_nonneg (C-d) hb.ne'
  have h₁ := Int.emod_lt_of_pos (C-d) hb
  unfold cut
  omega

private theorem lower_test (F : Pair B) (G : Pair C) (hBC : B ≤ C)
    (hf : F.Inside x) (hg : G.Inside x) :
    0 < (T F G).b ↔ (1 : ℝ) < (cut C F.b F.d : ℝ) * F.left x := by
  let M := T F G
  let k := (C-F.d)/F.b
  have hb : 0 < F.b := F.hb
  have hd : 0 < F.d := F.hd
  have hb' : (0 : ℝ) < F.b := by exact_mod_cast hb
  have hk : F.d + F.b*k ≤ C ∧ C < F.d + F.b*k + F.b := cut_bounds C F.d hb
  have ha : 1 ≤ M.a := (diag F G hf hg).1
  have ht : 1 ≤ M.d := (diag F G hf hg).2
  have hsum : G.b = F.b*M.a + F.d*M.b := by
    simp only [M, T, Mat.mul, basis, inverse]
    linear_combination -G.b * F.det
  have hsum' : G.d = F.b*M.c + F.d*M.d := by
    simp only [M, T, Mat.mul, basis, inverse]
    linear_combination -G.d * F.det
  have eqv : (1 : ℝ) < (cut C F.b F.d : ℝ) * F.left x ↔ F.right x < (k : ℝ)*F.left x := by
    change (1 : ℝ) < ((F.d + F.b*k : ℤ) : ℝ)*F.left x ↔ _
    rw [Int.cast_add, Int.cast_mul]
    constructor
    · intro h
      by_contra hn
      have hw : (k : ℝ)*F.left x ≤ F.right x := le_of_not_gt hn
      linarith only [F.normalize x, h, mul_le_mul_of_nonneg_left hw hb'.le]
    · intro h
      linarith only [F.normalize x, mul_lt_mul_of_pos_left h hb']
  rw [eqv]
  have he : G.left x = (M.a : ℝ)*F.left x - (M.b : ℝ)*F.right x ∧
      G.right x = (M.d : ℝ)*F.right x - (M.c : ℝ)*F.left x := by
    have hc : (F.b : ℝ)*F.c - (F.a : ℝ)*F.d = 1 := by exact_mod_cast F.det
    simp only [M, T, Mat.mul, basis, inverse, Int.cast_add, Int.cast_neg, Int.cast_mul,
      Pair.right, Pair.left]
    constructor
    · linear_combination ((G.a : ℝ) - (G.b : ℝ)*x) * hc
    · linear_combination ((G.d : ℝ)*x - (G.c : ℝ)) * hc
  change 0 < M.b ↔ _
  constructor
  · intro hm
    have hb₁ : 1 ≤ M.b := hm
    have ha' : M.a ≤ k := by
      by_contra hn
      have ht' : k + 1 ≤ M.a := by omega
      linarith only [hsum, hk.2, G.hbB, mul_le_mul_of_nonneg_left ht' hb.le,
        mul_le_mul_of_nonneg_left hb₁ hd.le]
    have ha'' : (M.a : ℝ) ≤ k := by exact_mod_cast ha'
    have hb'' : (1 : ℝ) ≤ M.b := by exact_mod_cast hb₁
    linarith only [he.1, hg.1, mul_le_mul_of_nonneg_right ha'' hf.1.le,
      mul_le_mul_of_nonneg_right hb'' hf.2.le]
  · intro h
    have hm : 0 ≤ M.b := bottom_nonneg F G hBC hf hg
    by_contra hn
    have hz : M.b = 0 := by omega
    have hdet : M.a*M.d = 1 := by
      have hdet' : M.a*M.d - M.b*M.c = 1 := T_det F G
      simpa only [hz, zero_mul, sub_zero] using hdet'
    have h₁ : M.a = 1 := by
      linarith only [ha, hdet, mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ M.a)]
    have h₂ : M.d = 1 := by simpa only [h₁, one_mul] using hdet
    rw [hz, h₁] at hsum
    rw [h₂] at hsum'
    have hk' : k ≤ M.c := by
      by_contra hn'
      have ht' : M.c + 1 ≤ k := by omega
      linarith only [G.gap, hsum, hsum', hk.1, mul_le_mul_of_nonneg_left ht' hb.le]
    have hk'' : (k : ℝ) ≤ M.c := by exact_mod_cast hk'
    have hg' := he.2
    rw [h₂, Int.cast_one] at hg'
    linarith only [hg', hg.2, h, mul_le_mul_of_nonneg_right hk'' hf.1.le]

theorem BX01_test (F : Pair B) (G : Pair C) (hBC : B ≤ C)
    (hf : F.Inside x) (hg : G.Inside x) :
    (T F G).Positive ↔
      (1 : ℝ) < (cut C F.b F.d : ℝ)*F.left x ∧
      (1 : ℝ) < (cut C F.d F.b : ℝ)*F.right x := by
  have hflip := lower_test (flip F) (flip G) hBC (flip_inside F hf) (flip_inside G hg)
  rw [flip_T, flip_left] at hflip
  obtain ⟨ha,hd⟩ := diag F G hf hg
  exact ⟨fun h => ⟨(lower_test F G hBC hf hg).mp h.2.1, hflip.mp h.2.2.1⟩,
    fun h => ⟨ha, (lower_test F G hBC hf hg).mpr h.1, hflip.mpr h.2, hd⟩⟩

theorem BX01_window (F : Pair B) (G : Pair (4*B))
    (hf : F.Inside x) (hg : G.Inside x) :
    (1/3 ≤ score B x → (T F G).Positive) ∧
    ((T F G).Positive → 1/4 < score B x) := by
  have hb : 0 < F.b := F.hb
  have hd : 0 < F.d := F.hd
  have hB : 0 < B := hb.trans_le F.hbB
  have hBC : B ≤ 4*B := by omega
  have hb₀ : (0 : ℝ) ≤ B := by exact_mod_cast hB.le
  obtain ⟨hl,hl'⟩ := cut_bounds (4*B) F.d hb
  obtain ⟨hr,hr'⟩ := cut_bounds (4*B) F.b hd
  have hl₀ : (3:ℝ)*B < (cut (4*B) F.b F.d : ℝ) := by
    exact_mod_cast (show 3*B < cut (4*B) F.b F.d by linarith only [hl', F.hbB])
  have hr₀ : (3:ℝ)*B < (cut (4*B) F.d F.b : ℝ) := by
    exact_mod_cast (show 3*B < cut (4*B) F.d F.b by linarith only [hr', F.hdB])
  have hl₁ : (cut (4*B) F.b F.d : ℝ) ≤ (4:ℝ)*B := by exact_mod_cast hl
  have hr₁ : (cut (4*B) F.d F.b : ℝ) ≤ (4:ℝ)*B := by exact_mod_cast hr
  rw [BX01_min F hf, BX01_test F G hBC hf hg]
  constructor
  · intro h
    constructor
    · linarith only [h, mul_lt_mul_of_pos_right hl₀ hf.1,
        mul_le_mul_of_nonneg_left (min_le_left (F.left x) (F.right x)) hb₀]
    · linarith only [h, mul_lt_mul_of_pos_right hr₀ hf.2,
        mul_le_mul_of_nonneg_left (min_le_right (F.left x) (F.right x)) hb₀]
  · rintro ⟨h₁,h₂⟩
    rcases le_total (F.left x) (F.right x) with h|h
    · rw [min_eq_left h]
      linarith only [h₁, mul_le_mul_of_nonneg_right hl₁ hf.1.le]
    · rw [min_eq_right h]
      linarith only [h₂, mul_le_mul_of_nonneg_right hr₁ hf.2.le]

theorem score_positive_below (G : Pair C) (hg : G.Inside x) (hb : 1 ≤ B)
    (hbc : B ≤ C) : 0 < score B x := by
  have hp : (0 : ℝ) < B := by exact_mod_cast (show 0 < B from hb)
  refine lt_of_lt_of_le (mul_pos hp (lt_min hg.1 hg.2)) ?_
  unfold score
  apply le_csInf
  · exact ⟨_, 0, 1, le_rfl, hb, rfl⟩
  · rintro _ ⟨p,q,hq,hq',rfl⟩
    exact mul_le_mul_of_nonneg_left (G.lower hg (p := p) hq (hq'.trans hbc)) hp.le

/-- Both Farey endpoints move at cofinally many of the prescribed caps. -/
def P3 (z : ℝ) : Prop :=
  ∀ J : ℕ, ∃ j ≥ J, ∃ (F : Pair (cap j)) (G : Pair (4*cap j)),
    F.Inside z ∧ G.Inside z ∧ (T F G).Positive

theorem H3_to_P3 (h : H3 x) : P3 x := by
  obtain ⟨t,ht,hs⟩ := h
  have ht₀ : 0 < t := by linarith only [ht]
  intro J
  obtain ⟨j,hj,hj'⟩ := hs J
  obtain ⟨F,hF⟩ := bracket_of_positive (cap_ge_one j) (ht₀.trans hj')
  obtain ⟨k,hk,hk'⟩ := hs (j+1)
  obtain ⟨K,hK⟩ := bracket_of_positive (cap_ge_one k) (ht₀.trans hk')
  have hc : 4*cap j ≤ cap k := by
    have hm : Monotone cap := by
      apply monotone_nat_of_le_succ
      intro i
      have hh := cap_ge_one i
      unfold cap at hh ⊢
      rw [pow_succ]
      linarith only [hh]
    have he : 4*cap j = cap (j+1) := by unfold cap; rw [pow_succ]; ring
    rw [he]
    exact hm hk
  have hb : 1 ≤ 4*cap j := by have := cap_ge_one j; omega
  obtain ⟨G,hG⟩ := bracket_of_positive hb (score_positive_below K hK hb hc)
  exact ⟨j,hj,F,G,hF,hG,(BX01_window F G hF hG).1 (ht.trans hj').le⟩

theorem witnesses_to_P3 {l u : ℕ → ℚ} (hr : Readout x l u)
    (hw : Witnesses l u) : P3 x :=
  H3_to_P3 ((BX32 hr).mpr hw)

end
end KThetaAnchor.Farey
