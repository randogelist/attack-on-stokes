import Mathlib

/-!
Static PreLean for OMA.S_three_equal_sums_of_cubes.main.
No Lean or CI check has been run. The file first derives the equivalence
conditional on Recovery, then supplies a candidate proof of Recovery.
The final reduction is target_iff_mean_and_wide. SquareGap, LinearDefect,
GcdBound and MeanSeparation are equivalent intermediate propositions.
The uniform bound and the global exclusion are open. The finite scans
are separate evidence and are not used in these declarations.
-/

namespace ThreeCubesIndex

def Target : Prop :=
  ∀ a b c t : ℤ, 0 < a → 0 < b → 0 < c → 0 < t →
    ¬ (t ^ 3 + a ^ 3 = (t - 1) ^ 3 + b ^ 3 ∧
       (t - 1) ^ 3 + b ^ 3 = (t - 2) ^ 3 + c ^ 3)

def L (m d z : ℤ) : ℤ :=
  3 * z * (d * (z + d) - m ^ 2) + d ^ 3

def coeff (m d : ℤ) : ℤ :=
  3 * (m ^ 2 - d ^ 2) + Int.sqrt (9 * m)

def disc (m d : ℤ) : ℤ :=
  coeff m d ^ 2 - 12 * d ^ 4

def candidateZ (m d : ℤ) : ℤ :=
  1 + (coeff m d + Int.sqrt (disc m d)) / (6 * d)

def residual (m d z : ℤ) : ℤ :=
  L m d z ^ 2 - 9 * m * z ^ 2 - 3 * (m ^ 3 - 1)

def Centered (m d z u : ℤ) : Prop :=
  0 < d ∧ d < m ∧ 3 ∣ d ∧ m < z ∧ 0 < u ∧
  3 * u ^ 2 + 1 = 3 * m * z ^ 2 + m ^ 3 ∧ 3 * u = L m d z

def Hit (m d z : ℤ) : Prop :=
  0 < d ∧ d < m ∧ 3 ∣ d ∧ m < z ∧ 0 < L m d z ∧ residual m d z = 0

def Recovery : Prop :=
  ∀ m d z u : ℤ, Centered m d z u →
    0 < disc m d ∧ z = candidateZ m d

def GridExclusion : Prop :=
  ∀ m d : ℤ, 0 < disc m d → ¬ Hit m d (candidateZ m d)

theorem centered_identity (m d z u : ℤ) :
    ((u + 1) ^ 3 + (z - m) ^ 3 = u ^ 3 + (z + d) ^ 3 ∧
      u ^ 3 + (z + d) ^ 3 = (u - 1) ^ 3 + (z + m) ^ 3) ↔
    (3 * u ^ 2 + 1 = 3 * m * z ^ 2 + m ^ 3 ∧ 3 * u = L m d z) := by
  unfold L
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · have h : 2 * (3 * u ^ 2 + 1) = 2 * (3 * m * z ^ 2 + m ^ 3) := by
        linear_combination hl + hr
      linarith only [h]
    · have h : 2 * (3 * u) = 2 * (3 * z * (d * (z + d) - m ^ 2) + d ^ 3) := by
        linear_combination hl - hr
      linarith only [h]
  · rintro ⟨hn, hu⟩
    constructor
    · linear_combination hn + hu
    · linear_combination hn - hu

theorem hit_iff_centered (m d z : ℤ) :
    Hit m d z ↔ ∃ u : ℤ, Centered m d z u := by
  constructor
  · rintro ⟨hd, hm, h3, hz, hL, he⟩
    obtain ⟨j, hj⟩ := h3
    have divL : (3 : ℤ) ∣ L m d z := by
      refine ⟨z * (d * (z + d) - m ^ 2) + 9 * j ^ 3, ?_⟩
      unfold L
      rw [hj]
      ring
    obtain ⟨u, hu⟩ := divL
    refine ⟨u, hd, hm, ⟨j, hj⟩, hz, by omega, ?_, hu.symm⟩
    unfold residual at he
    rw [hu] at he
    nlinarith only [he]
  · rintro ⟨u, hd, hm, h3, hz, hu, hn, hL⟩
    refine ⟨hd, hm, h3, hz, by omega, ?_⟩
    unfold residual
    rw [← hL]
    linear_combination 3 * hn

theorem hit_refutes_target {m d z : ℤ} (h : Hit m d z) : ¬ Target := by
  obtain ⟨u, hd, hm, _, hz, hu, hn, hL⟩ := (hit_iff_centered m d z).mp h
  have eq := (centered_identity m d z u).mpr ⟨hn, hL⟩
  intro root
  apply root (z - m) (z + d) (z + m) (u + 1)
    (by omega) (by omega) (by omega) (by omega)
  rw [show u + 1 - 1 = u by omega, show u + 1 - 2 = u - 1 by omega]
  exact eq

private lemma cube_mod_six (x : ℤ) : x ^ 3 % 6 = x % 6 := by
  have h : x % 6 ≡ x [ZMOD 6] := Int.emod_emod x 6
  have hpow : (x % 6) ^ 3 % 6 = x ^ 3 % 6 := h.pow 3
  rw [← hpow]
  have h0 := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
  have h6 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
  interval_cases x % 6 <;> norm_num

theorem center_collision {a b c t : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hl : t ^ 3 + a ^ 3 = (t - 1) ^ 3 + b ^ 3)
    (hr : (t - 1) ^ 3 + b ^ 3 = (t - 2) ^ 3 + c ^ 3) :
    ∃ m d z u : ℤ, Centered m d z u := by
  have mono : StrictMono (fun x : ℤ => x ^ 3) :=
    (by decide : Odd 3).strictMono_pow
  have hbc : b < c := by
    have key : 4 * (c ^ 3 - b ^ 3) = 3 * (2 * t - 3) ^ 2 + 1 := by
      linear_combination -4 * hr
    apply mono.lt_iff_lt.mp
    change b ^ 3 < c ^ 3
    linarith only [key, sq_nonneg (2 * t - 3)]
  have hu : 0 < t - 1 := by
    by_contra hn
    have h1 : t = 1 := by omega
    subst t
    have hdiff : b ^ 3 = a ^ 3 + 1 := by linear_combination -hl
    have hab : a < b := mono.lt_iff_lt.mp (show a ^ 3 < b ^ 3 by linarith)
    have hpow : (a + 1) ^ 3 ≤ b ^ 3 := mono.monotone (show a + 1 ≤ b by omega)
    have hexp : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by ring
    linarith only [ha, hexp, hpow, hdiff, sq_nonneg a]
  have hgap : c - b < b - a := by
    by_contra hn
    have hp : (2 * b - c) ^ 3 ≤ a ^ 3 :=
      mono.monotone (show 2 * b - c ≤ a by omega)
    have key : a ^ 3 + c ^ 3 - 2 * b ^ 3 + 6 * (t - 1) = 0 := by
      linear_combination hl - hr
    have alg : (2 * b - c) ^ 3 + c ^ 3 - 2 * b ^ 3 = 6 * (b * (c - b) ^ 2) := by
      ring
    linarith only [hp, hu, key, alg, mul_nonneg hb.le (sq_nonneg (c - b))]
  have h1 := cube_mod_six a
  have h2 := cube_mod_six b
  have h3 := cube_mod_six c
  have h4 := cube_mod_six t
  have h5 := cube_mod_six (t - 1)
  have h6 := cube_mod_six (t - 2)
  have hr6 : (b - a) % 6 = 1 := by omega
  have hs6 : (c - b) % 6 = 1 := by omega
  obtain ⟨p, hp⟩ : ∃ p : ℤ, b - a = 6 * p + 1 := ⟨(b - a) / 6, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ, c - b = 6 * q + 1 := ⟨(c - b) / 6, by omega⟩
  let m := 3 * (p + q) + 1
  let d := 3 * (p - q)
  let z := b - d
  have ha' : z - m = a := by unfold z m d; omega
  have hb' : z + d = b := by unfold z; omega
  have hc' : z + m = c := by unfold z m d; omega
  refine ⟨m, d, z, t - 1, ?_, ?_, ⟨p - q, rfl⟩, ?_, hu, ?_⟩
  · unfold d; omega
  · unfold d m; omega
  · omega
  · apply (centered_identity m d z (t - 1)).mp
    rw [ha', hb', hc', show t - 1 + 1 = t by omega,
      show t - 1 - 1 = t - 2 by omega]
    exact ⟨hl, hr⟩

theorem target_iff_no_hit : Target ↔ ∀ m d z : ℤ, ¬ Hit m d z := by
  constructor
  · intro root m d z hit
    exact (hit_refutes_target hit) root
  · intro exclude a b c t ha hb hc ht eq
    obtain ⟨m, d, z, u, h⟩ := center_collision ha hb hc ht eq.1 eq.2
    exact exclude m d z ((hit_iff_centered m d z).mpr ⟨u, h⟩)

theorem target_iff_grid (recovery : Recovery) : Target ↔ GridExclusion := by
  constructor
  · intro root m d _ hit
    exact (hit_refutes_target hit) root
  · intro grid a b c t ha hb hc ht eq
    obtain ⟨m, d, z, u, h⟩ := center_collision ha hb hc ht eq.1 eq.2
    obtain ⟨hdisc, he⟩ := recovery m d z u h
    apply grid m d hdisc
    rw [← he]
    exact (hit_iff_centered m d z).mpr ⟨u, h⟩

theorem target_of_grid (recovery : Recovery) (grid : GridExclusion) : Target :=
  (target_iff_grid recovery).mpr grid

/-! BX10p. Integer reconstruction, including the two floor operations.
    Only 0 < d < m < z and 3 ∣ d are needed in the centered system. -/

private lemma rec_sqrt_spec {n : ℤ} (hn : 0 ≤ n) :
    (Int.sqrt n) ^ 2 ≤ n ∧ n < (Int.sqrt n + 1) ^ 2 := by
  have hn' : Nat.sqrt n.toNat ^ 2 ≤ n.toNat ∧
      n.toNat < (Nat.sqrt n.toNat + 1) ^ 2 := Nat.eq_sqrt'.mp rfl
  have h : (Int.sqrt n) ^ 2 ≤ (n.toNat : ℤ) ∧
      (n.toNat : ℤ) < (Int.sqrt n + 1) ^ 2 := by
    unfold Int.sqrt
    exact_mod_cast hn'
  rw [Int.toNat_of_nonneg hn] at h
  exact h

private lemma rec_lt_of_sq {a b : ℤ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) :
    a < b := by
  by_contra! hba
  have hp := mul_nonneg (sub_nonneg.mpr hba) (add_nonneg (hb.trans hba) hb)
  linarith only [h, hp]

private lemma rec_sq_of_lt {a b : ℤ} (ha : 0 ≤ a) (h : a < b) :
    a ^ 2 < b ^ 2 := by
  have hp := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (ha.trans_lt h) ha)
  linarith only [hp]

private lemma rec_size {m d z : ℤ} (hd : 0 < d) (hm : d < m)
    (hz : m < z) (hL : 0 < L m d z) : m ^ 2 < 2 * d * z := by
  have hm0 := hd.trans hm
  have hz0 := hm0.trans hz
  by_cases hc : m ≤ 2 * d
  · linarith only [mul_lt_mul_of_pos_left hz hm0,
      mul_le_mul_of_nonneg_right hc hz0.le]
  · have hs := rec_sq_of_lt (by omega : 0 ≤ 2 * d) (lt_of_not_ge hc)
    have hdz := mul_lt_mul_of_pos_right (hm.trans hz) (show 0 < d ^ 2 by positivity)
    by_contra! hbad
    unfold L at hL
    linarith only [hL, hdz, mul_lt_mul_of_pos_right hs hz0,
      mul_le_mul_of_nonneg_right hbad hz0.le, mul_nonneg (sq_nonneg d) hz0.le]

private lemma rec_brackets {m d z : ℤ} (hd : 3 ≤ d) (hm : d < m)
    (hz : m < z) (hL : 0 < L m d z)
    (hn : L m d z ^ 2 = 9 * m * z ^ 2 + 3 * (m ^ 3 - 1)) :
    L m d (z - 1) < Int.sqrt (9 * m) * (z - 1) ∧
    Int.sqrt (9 * m) * z < L m d z := by
  have hd0 : 0 < d := by omega
  have hm4 : 4 ≤ m := by omega
  have hm0 : 0 < m := hd0.trans hm
  have hz0 : 0 < z := by omega
  have hz1 : 0 < z - 1 := by omega
  have hsz := rec_size hd0 hm hz hL
  have hsq := rec_sq_of_lt (sq_nonneg m) hsz
  have hm3 : 1 < m ^ 3 := by
    have hm2 := rec_sq_of_lt (by decide : (0 : ℤ) ≤ 1) (show 1 < m by omega)
    linarith only [hm2, mul_le_mul_of_nonneg_right hm4 (sq_nonneg m)]
  have hdz : m ^ 3 < d ^ 2 * z ^ 2 := by
    linarith only [hsq, mul_le_mul_of_nonneg_right hm4 (pow_nonneg hm0.le 3)]
  let j := Int.sqrt (9 * m)
  have hj : 0 ≤ j := Int.sqrt_nonneg _
  have hj2 : j ^ 2 ≤ 9 * m ∧ 9 * m < (j + 1) ^ 2 :=
    rec_sqrt_spec (by omega : 0 ≤ 9 * m)
  have hjd : 9 * m + 3 * d ^ 2 < (j + 2 * d) ^ 2 := by
    have hd2 := rec_sq_of_lt (by decide : (0 : ℤ) ≤ 1) (show 1 < d by omega)
    linarith only [hj2.2, hd2, mul_nonneg hj (by omega : 0 ≤ 2 * d - 1)]
  have hi : L m d z < (j + 2 * d) * z := by
    apply rec_lt_of_sq (mul_nonneg (show 0 ≤ j + 2 * d by omega) hz0.le)
    linarith only [hn, hdz, mul_le_mul_of_nonneg_right hjd.le (sq_nonneg z)]
  constructor
  · have hzprod : d ^ 2 < z * (z - 1) := by
      linarith only [mul_lt_mul_of_pos_right (hm.trans hz) hd0,
        mul_le_mul_of_nonneg_left (show d ≤ z - 1 by omega) hz0.le]
    have hstep : z * (L m d (z - 1) - j * (z - 1)) <
        (z - 1) * (L m d z - (j + 2 * d) * z) := by
      unfold L
      linarith only [mul_lt_mul_of_pos_left hzprod hd0]
    change L m d (z - 1) < j * (z - 1)
    by_contra! hb
    exact (not_lt_of_ge (mul_nonneg hz0.le (sub_nonneg.mpr hb)))
      (hstep.trans (mul_neg_of_pos_of_neg hz1 (sub_neg.mpr hi)))
  · change j * z < L m d z
    apply rec_lt_of_sq hL.le
    linarith only [hn, hm3, mul_le_mul_of_nonneg_right hj2.1 (sq_nonneg z)]

private lemma rec_complete_square (m d w : ℤ) :
    (6 * d * w - coeff m d) ^ 2 - disc m d =
      12 * d * (L m d w - Int.sqrt (9 * m) * w) := by
  unfold disc coeff L
  ring

private lemma rec_from_brackets {m d z : ℤ} (hd : 0 < d)
    (hl : L m d (z - 1) < Int.sqrt (9 * m) * (z - 1))
    (hr : Int.sqrt (9 * m) * z < L m d z) :
    0 < disc m d ∧ z = candidateZ m d := by
  have hp : 0 < 12 * d := by omega
  have hl' : (6 * d * (z - 1) - coeff m d) ^ 2 < disc m d := by
    rw [← sub_neg, rec_complete_square]
    exact mul_neg_of_pos_of_neg hp (sub_neg.mpr hl)
  have hr' : disc m d < (6 * d * z - coeff m d) ^ 2 := by
    rw [← sub_pos, rec_complete_square]
    exact mul_pos hp (sub_pos.mpr hr)
  have hdisc := lt_of_le_of_lt (sq_nonneg _) hl'
  have hright : 0 ≤ 6 * d * z - coeff m d := by
    by_contra! hbad
    have hs := rec_sq_of_lt (neg_nonneg.mpr hbad.le)
      (show -(6 * d * z - coeff m d) < -(6 * d * (z - 1) - coeff m d) by
        linarith only [hd])
    linarith only [hl', hr', hs]
  obtain ⟨hlow, hhigh⟩ := rec_sqrt_spec hdisc.le
  have hleft := rec_lt_of_sq
    (show 0 ≤ Int.sqrt (disc m d) + 1 by linarith only [Int.sqrt_nonneg (disc m d)])
    (hl'.trans hhigh)
  have hupper := rec_lt_of_sq hright (lt_of_le_of_lt hlow hr')
  have hdiv : (coeff m d + Int.sqrt (disc m d)) / (6 * d) = z - 1 := by
    apply (Int.ediv_eq_iff_of_pos (by omega : 0 < 6 * d)).mpr
    have hleft' : 6 * d * (z - 1) - coeff m d ≤ Int.sqrt (disc m d) := by omega
    constructor <;> linarith only [hleft', hupper]
  refine ⟨hdisc, ?_⟩
  unfold candidateZ
  rw [hdiv]
  ring

theorem recovery_of_centered : Recovery := by
  rintro m d z u ⟨hd, hm, h3, hz, hu, hn, hL⟩
  obtain ⟨k, hk⟩ := h3
  have hd3 : 3 ≤ d := by omega
  have hpos : 0 < L m d z := by omega
  have hnorm : L m d z ^ 2 = 9 * m * z ^ 2 + 3 * (m ^ 3 - 1) := by
    rw [← hL]
    linear_combination 3 * hn
  obtain ⟨hl, hr⟩ := rec_brackets hd3 hm hz hpos hnorm
  exact rec_from_brackets hd hl hr

theorem target_iff_grid_exact : Target ↔ GridExclusion :=
  target_iff_grid recovery_of_centered

theorem target_from_grid_exclusion (h : GridExclusion) : Target :=
  target_iff_grid_exact.mpr h

/-! BX10g, BX10v. Work over the integers, without fractions. -/

def rootX (m d z : ℤ) : ℤ := d * (z + d) - m ^ 2

def defect (m d z : ℤ) : ℤ := m - rootX m d z ^ 2

def residueH (m d : ℤ) : ℤ := (m - m ^ 4) % d

def smallG (m d z : ℤ) : ℤ := Int.gcd d (defect m d z)

def largeG (m d z : ℤ) : ℤ := Int.gcd d (3 * m * z ^ 2 - 1)

theorem defect_residue {m d z : ℤ} (h0 : 0 ≤ defect m d z) (h1 : defect m d z < d) :
    defect m d z = residueH m d := by
  have hd : d ∣ defect m d z - (m - m ^ 4) := by
    refine ⟨(z + d) * (2 * m ^ 2 - d * (z + d)), ?_⟩
    unfold defect rootX
    ring
  unfold residueH
  exact (Int.emod_eq_of_lt h0 h1).symm.trans
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd))

/-- The factor 2 suffices for uniform bounds, so no parity split is needed. -/
theorem gcd_product_dvd {m d z : ℤ} (hit : Hit m d z) :
    d ∣ smallG m d z * largeG m d z ∧ smallG m d z * largeG m d z ∣ 2 * d := by
  obtain ⟨_, _, ⟨k, hk⟩, _, _, hr⟩ := hit
  let h := defect m d z
  let K := 3 * m * z ^ 2 - 1
  let R := (z + d) ^ 2 - 2 * m ^ 2 + 2 * rootX m d z * m * d * z + m * d ^ 3 * k
  have eq : h * K + 2 * d * m ^ 2 * z = d ^ 2 * R := by
    have eq3 : 3 * (h * K + 2 * d * m ^ 2 * z) = 3 * (d ^ 2 * R) := by
      unfold h K R defect rootX
      unfold residual L at hr
      linear_combination -m * hr + m * d ^ 5 * hk
    linarith only [eq3]
  have dhk : d ∣ h * K := by
    exact ⟨d * R - 2 * m ^ 2 * z, by linarith only [eq]⟩
  let g : ℤ := Int.gcd d h
  let G : ℤ := Int.gcd d K
  change d ∣ g * G ∧ g * G ∣ 2 * d
  constructor
  · have dhG : d ∣ h * G := by
      unfold G
      rw [Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc, ← mul_assoc h K]
      exact dvd_add ((dvd_mul_left d h).mul_right _) (dhk.mul_right _)
    unfold g
    rw [Int.gcd_eq_gcd_ab, add_mul, mul_assoc d, mul_right_comm h]
    exact dvd_add (dvd_mul_right _ _) (dhG.mul_right _)
  · have a : g * G ∣ d * d := mul_dvd_mul (Int.gcd_dvd_left d h) (Int.gcd_dvd_left d K)
    have b : g * G ∣ d * K := mul_dvd_mul (Int.gcd_dvd_left d h) (Int.gcd_dvd_right d K)
    have c : g * G ∣ h * K := mul_dvd_mul (Int.gcd_dvd_right d h) (Int.gcd_dvd_right d K)
    have e : g * G ∣ 2 * d * m ^ 2 * z := by
      rw [show 2 * d * m ^ 2 * z = d * d * R - h * K by linarith only [eq]]
      exact dvd_sub (a.mul_right R) c
    have id : 2 * d = (2 * d * m ^ 2 * z) * (9 * z ^ 3) - d * K * (2 * (K + 2)) := by
      unfold K
      ring
    rw [id]
    exact dvd_sub (e.mul_right _) (b.mul_right _)

theorem gcd_product_bounds {m d z : ℤ} (hit : Hit m d z) :
    d ≤ smallG m d z * largeG m d z ∧ smallG m d z * largeG m d z ≤ 2 * d := by
  have hd := hit.1
  have hp : 0 < smallG m d z * largeG m d z := by
    unfold smallG largeG
    have h₁ := Int.gcd_pos_of_ne_zero_left (defect m d z) hd.ne'
    have h₂ := Int.gcd_pos_of_ne_zero_left (3 * m * z ^ 2 - 1) hd.ne'
    exact_mod_cast mul_pos h₁ h₂
  obtain ⟨h₁,h₂⟩ := gcd_product_dvd hit
  exact ⟨Int.le_of_dvd hp h₁, Int.le_of_dvd (by omega) h₂⟩

/- Integer form of the small-gap estimates. In these lemmas Z = d*z.
   No rank calculation or asymptotic assumption occurs. -/
private theorem env_cube_bound {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    a ^ 3 < b ^ 3 := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hp := mul_pos (sub_pos.mpr hab)
    (show 0 < b ^ 2 + b * a + a ^ 2 by positivity)
  linarith only [hp]

private theorem env_no_square {x d Z : ℤ} (hx : 0 < x) (hd : 0 < d)
    (hd9 : 9 ≤ d ^ 2) (hZ : 0 < Z)
    (hbig : 9 * (x ^ 2) ^ 2 < 10 * Z)
    (hform : Z = (x ^ 2) ^ 2 + x - d ^ 2)
    (he : 3 * ((x ^ 2) ^ 3 - 1) = 6 * x * Z * d ^ 2 + d ^ 6) : False := by
  by_cases h : x ≤ d ^ 2
  · have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ x * Z by positivity)
    have h₂ := mul_lt_mul_of_pos_left hbig (show 0 < x ^ 2 by positivity)
    linarith only [he, h₁, h₂, show 0 ≤ d ^ 6 by positivity,
      show 0 ≤ x ^ 6 by positivity]
  · have hdx : d ^ 2 < x := by omega
    rw [hform] at he
    have hh : 3 * x ^ 5 * (x - 2 * d ^ 2) =
        6 * x * d ^ 2 * (x - d ^ 2) + d ^ 6 + 3 := by
      linarith only [he]
    have hpos : 0 < x - 2 * d ^ 2 := by
      have hp := sub_pos.mpr hdx
      have hR : 0 < 6 * x * d ^ 2 * (x - d ^ 2) + d ^ 6 + 3 := by positivity
      by_contra hn
      have ht := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 3 * x ^ 5 by positivity) (le_of_not_gt hn)
      linarith only [hR, hh, ht]
    have hl := mul_le_mul_of_nonneg_left (show 1 ≤ x - 2 * d ^ 2 by omega)
      (show 0 ≤ x ^ 5 by positivity)
    have hub := mul_lt_mul_of_pos_left hdx (show 0 < x ^ 2 by positivity)
    have hu := env_cube_bound (sq_nonneg d) hdx
    have hsq : 9 ≤ x ^ 2 := by
      have hp : 0 ≤ (x - 3) * (x + 3) := mul_nonneg (by omega) (by omega)
      linarith only [hp]
    have hlb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ x ^ 3 by positivity)
    have hone : 1 ≤ x ^ 3 := by
      have : 0 < x ^ 3 := by positivity
      omega
    linarith only [hh, hl, hub, hu, hlb, hone, show 0 ≤ x * d ^ 4 by positivity]

private theorem env_positive {m d z u : ℤ} (hc : Centered m d z u)
    (hs : d ^ 2 < m) :
    0 < rootX m d z ∧ 0 < defect m d z ∧ 9 * m ^ 2 < 10 * (d * z) ∧
    9 * defect m d z * (d * z) ^ 2 =
      6 * rootX m d z * (d * z) * d ^ 4 + d ^ 8 - 3 * d ^ 2 * (m ^ 3 - 1) := by
  obtain ⟨hd, hdm, hdiv, hmz, hu, hn, hl⟩ := hc
  let x := rootX m d z
  let Z := d * z
  have hd3 : 3 ≤ d := by omega
  have hd9 : 9 ≤ d ^ 2 := by
    have hp : 0 ≤ (d - 3) * (d + 3) := mul_nonneg (by omega) (by omega)
    linarith only [hp]
  have hm : 0 < m := by omega
  have hz : 0 < z := by omega
  have hZ : 0 < Z := mul_pos hd hz
  have hform : Z = m ^ 2 + x - d ^ 2 := by unfold Z x rootX; ring
  change 3 * u = 3 * z * x + d ^ 3 at hl
  have hx : 0 < x := by
    by_contra ho
    have h₁ := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 3 * z by positivity) (le_of_not_gt ho)
    have h₂ := mul_nonneg (show 0 ≤ d ^ 3 - 3 * u by linarith only [hl, h₁])
      (show 0 ≤ d ^ 3 + 3 * u by positivity)
    have h₃ := env_cube_bound (sq_nonneg d) hs
    have h₄ : 1 ≤ m * z ^ 2 := by
      have : 0 < m * z ^ 2 := by positivity
      omega
    linarith only [hn, h₂, h₃, h₄, show 0 ≤ m ^ 3 by positivity]
  have hbig : 9 * m ^ 2 < 10 * Z := by
    have h₁ := mul_le_mul_of_nonneg_right (show 10 ≤ m by omega) hm.le
    linarith only [hx, hs, h₁, hform]
  have hn' : 3 * (m ^ 3 - 1) =
      6 * x * Z * d ^ 2 + d ^ 6 - 9 * (m - x ^ 2) * z ^ 2 := by
    have he : (3 * z * x + d ^ 3) ^ 2 + 3 = 9 * m * z ^ 2 + 3 * m ^ 3 := by
      rw [← hl]
      linear_combination 3 * hn
    unfold Z
    linarith only [he]
  have hq : 9 * (m - x ^ 2) * Z ^ 2 =
      6 * x * Z * d ^ 4 + d ^ 8 - 3 * d ^ 2 * (m ^ 3 - 1) := by
    unfold Z at hn' ⊢
    linear_combination d ^ 2 * hn'
  refine ⟨hx, ?_, hbig, hq⟩
  change 0 < m - x ^ 2
  have hne : m ≠ x ^ 2 := by
    intro he
    rw [he] at hbig hform hn'
    rw [sub_self, mul_zero, zero_mul, sub_zero] at hn'
    exact env_no_square hx hd hd9 hZ hbig hform hn'
  by_contra hn0
  have h₁ := mul_nonpos_of_nonpos_of_nonneg
    (show m - x ^ 2 + 1 ≤ 0 by omega) (sq_nonneg Z)
  have h₂ := mul_lt_mul_of_pos_left hs (show 0 < m ^ 3 by positivity)
  have h₃ := mul_pos (sub_pos.mpr hbig)
    (show 0 < 10 * Z + 9 * m ^ 2 by positivity)
  linarith only [hq, h₁, h₂, h₃, show 0 ≤ m ^ 4 by positivity,
    show 0 ≤ x * Z * d ^ 4 by positivity, show 0 ≤ d ^ 8 by positivity, sq_nonneg d]

theorem centered_envelope {m d z u : ℤ} (hc : Centered m d z u) (hs : d ^ 2 < m) :
    0 < rootX m d z ∧ 0 < defect m d z ∧ defect m d z < d ∧
    m ≤ 2 * rootX m d z ^ 2 ∧
    defect m d z * m ^ 2 < rootX m d z * d ^ 4 ∧
    rootX m d z * d ^ 4 < 4 * defect m d z * m ^ 2 := by
  let x := rootX m d z
  let h := defect m d z
  let Z := d * z
  obtain ⟨hx, hh, hbig, hq⟩ := env_positive hc hs
  change 0 < x at hx
  change 0 < h at hh
  change 9 * m ^ 2 < 10 * Z at hbig
  change 9 * h * Z ^ 2 = 6 * x * Z * d ^ 4 + d ^ 8 - 3 * d ^ 2 * (m ^ 3 - 1) at hq
  have hd := hc.1
  have hm : 0 < m := by linarith only [hs, sq_nonneg d]
  have hz : 0 < z := lt_trans hm hc.2.2.2.1
  have hZ : 0 < Z := mul_pos hd hz
  have hform : Z = m ^ 2 + x - d ^ 2 := by unfold Z x rootX; ring
  have hid : h = m - x ^ 2 := rfl
  have h4 : d ^ 4 < m ^ 2 := by
    have hp := mul_pos (sub_pos.mpr hs) (show 0 < m + d ^ 2 by positivity)
    linarith only [hp]
  have hup : h * m ^ 2 < x * d ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) hZ.le
    have h₂ : d ^ 4 < 2 * x * Z := by
      linarith only [h₁, hbig, h4, hZ]
    have h₃ := mul_lt_mul_of_pos_right h₂ (show 0 < d ^ 4 by positivity)
    have h₄ : 0 ≤ d ^ 2 * (m ^ 3 - 1) := by
      have : 0 < m ^ 3 := by positivity
      exact mul_nonneg (sq_nonneg d) (by omega)
    have h₅ := mul_lt_mul_of_pos_left hbig (show 0 < h * Z by positivity)
    apply lt_of_mul_lt_mul_right _ hZ.le
    linarith only [hq, h₃, h₄, h₅, show 0 ≤ x * Z * d ^ 4 by positivity]
  have hlt : h < x := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg m)
    exact lt_trans hup (mul_lt_mul_of_pos_left h4 hx)
  have hxd : x * d < m := by
    linarith only [hid, hh, hs, sq_nonneg (x - d)]
  have hsmall : h < d := by
    have h₁ := mul_lt_mul_of_pos_right hxd (show 0 < d ^ 3 by positivity)
    have h₂ := mul_lt_mul_of_pos_left hs (show 0 < m * d by positivity)
    apply lt_of_mul_lt_mul_right _ (sq_nonneg m)
    linarith only [hup, h₁, h₂]
  have hsize : m ≤ 2 * x ^ 2 := by
    have hp := mul_nonneg hx.le (show 0 ≤ x - 1 by omega)
    linarith only [hp, hid, hlt]
  refine ⟨hx, hh, hsmall, hsize, hup, ?_⟩
  have hscale : m < x * d ^ 2 := by
    by_contra hn
    have h₁ := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
      (show 0 ≤ m + x * d ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show 1 ≤ h by omega) (sq_nonneg m)
    have h₃ := mul_le_mul_of_nonneg_right (show 1 ≤ x by omega)
      (show 0 ≤ x * d ^ 4 by positivity)
    linarith only [hup, h₁, h₂, h₃]
  have hxy : x < d ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hx.le
    linarith only [hid, hh, hscale]
  have h₁ := mul_lt_mul_of_pos_right hbig (show 0 < x * d ^ 4 by positivity)
  have h₂ := mul_lt_mul_of_pos_right hscale (show 0 < d ^ 2 * m ^ 2 by positivity)
  have h₃ : Z < m ^ 2 := by linarith only [hform, hxy]
  have h₄ := mul_pos (sub_pos.mpr h₃) (show 0 < m ^ 2 + Z by positivity)
  have h₅ := mul_pos hh h₄
  apply lt_of_mul_lt_mul_right _ (sq_nonneg m)
  linarith only [hq, h₁, h₂, h₅, show 0 ≤ d ^ 8 by positivity,
    sq_nonneg d, show 0 ≤ h * m ^ 4 by positivity]

/-! BX10x. The quadratic approximation recovers y = d² to less than one unit. -/

def adjDisc (x h : ℤ) := x ^ 2 + 24 * x ^ 3 * h - 6 * x * h ^ 2

def margin (m x h y : ℤ) :=
  4 * x ^ 2 * (m * y - 2 * x * y ^ 2 + 3 * h * m ^ 2) - 3 * h ^ 2 * m ^ 2

def roundY (m x h : ℤ) :=
  (m * x + Int.sqrt (m ^ 2 * adjDisc x h)) / (4 * x ^ 2)

def meanY (m : ℤ) := roundY m (Int.sqrt m) (m - Int.sqrt m ^ 2)

def meanD (m : ℤ) := Int.sqrt (meanY m)

def meanZ (m : ℤ) := (m ^ 2 + Int.sqrt m) / meanD m - meanD m

private theorem mean_scale {m x h y : ℤ}
    (hx : 0 < x) (hh : 0 < h) (hy : 9 ≤ y) (hs : y < m)
    (hid : h = m - x ^ 2) (hu : h * m ^ 2 < x * y ^ 2) :
    h < x ∧ 3 ≤ x ∧ 5 * m < 3 * x * y := by
  have hm : 0 < m := by omega
  have hl : h < x := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg m)
    exact hu.trans (mul_lt_mul_of_pos_left (rec_sq_of_lt (by omega) hs) hx)
  have hx3 : 3 ≤ x := by
    by_contra! hbad
    have e := rec_sq_of_lt hx.le hbad
    norm_num at e
    omega
  refine ⟨hl, hx3, ?_⟩
  have hm2 := mul_le_mul_of_nonneg_right (show 1 ≤ h by omega) (sq_nonneg m)
  apply rec_lt_of_sq (by positivity)
  linarith only [mul_lt_mul_of_pos_left (lt_of_le_of_lt hm2 hu) hx,
    mul_le_mul_of_nonneg_right hx3 (sq_nonneg m), sq_nonneg m]

private theorem mean_B_bounds {m x h y Z A B : ℤ}
    (hx : 3 ≤ x) (hh : 0 < h) (hy : 9 ≤ y) (hs : y < m)
    (hid : h = m - x ^ 2) (hxy : 5 * m < 3 * x * y)
    (hZ : 9 * m ^ 2 < 10 * Z) (hz : Z = m ^ 2 + x - y)
    (hq : 9 * h * Z ^ 2 = 6 * x * Z * y ^ 2 + y ^ 4 - 3 * y * (m ^ 3 - 1))
    (ha : A = m * y - 2 * x * y ^ 2 + 3 * h * m ^ 2)
    (hb : B = 3 * m ^ 2 * A - y ^ 4) :
    4 * x * y ^ 3 < 5 * B ∧ B < 8 * x * y ^ 3 := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hm : 0 < m := by omega
  have hZ0 : 0 < Z := by linarith only [hZ, sq_nonneg m]
  have hsep : 5 * x < 3 * y := by
    apply lt_of_mul_lt_mul_left _ hx0.le
    linarith only [hid, hh, hxy]
  have hlt : Z < m ^ 2 := by omega
  have hsum : 0 < m ^ 2 + Z := by positivity
  have hp : 0 < m ^ 4 - Z ^ 2 := by
    linarith only [rec_sq_of_lt hZ0.le hlt]
  have hhigh : m ^ 4 - Z ^ 2 < 2 * m ^ 2 * y := by
    linarith only [mul_lt_mul_of_pos_right (show m ^ 2 - Z < y by omega) hsum,
      mul_lt_mul_of_pos_left hlt hy0]
  have e : B * Z ^ 2 = y ^ 4 * (m ^ 4 - Z ^ 2) + 3 * m ^ 4 * y +
      3 * m ^ 2 * y * (y - x) * (2 * x * y * Z - m * (m ^ 2 + Z)) := by
    rw [hb, ha]
    linear_combination m ^ 2 * m ^ 2 * hq +
      3 * m ^ 2 * y * (m * (m ^ 2 + Z) - 2 * x * y * Z) * hz
  have hZ2 : 81 * m ^ 4 < 100 * Z ^ 2 := by
    linarith only [rec_sq_of_lt (by positivity) hZ]
  have low : 3 * m ^ 3 < 2 * x * y * Z := by
    linarith only [mul_lt_mul_of_pos_right hxy hZ0, mul_lt_mul_of_pos_left hZ hm]
  have pair : 2 * x * y * Z < 3 * (2 * x * y * Z - m * (m ^ 2 + Z)) := by
    linarith only [low, mul_lt_mul_of_pos_left hlt hm]
  have hp1 : 0 < 2 * x * y * Z - m * (m ^ 2 + Z) := by
    linarith only [pair, low, show 0 < m ^ 3 by positivity]
  constructor
  · have l1 := mul_lt_mul_of_pos_right (show 2 * y < 5 * (y - x) by omega)
      (show 0 < m ^ 2 * y * (2 * x * y * Z - m * (m ^ 2 + Z)) by positivity)
    have l2 := mul_lt_mul_of_pos_left pair (show 0 < m ^ 2 * y ^ 2 by positivity)
    have l3 := mul_lt_mul_of_pos_left hlt (show 0 < x * y ^ 3 * Z by positivity)
    apply lt_of_mul_lt_mul_right _ (sq_nonneg Z)
    linarith only [e, l1, l2, l3, mul_pos (show 0 < y ^ 4 by positivity) hp,
      show 0 < m ^ 4 * y by positivity]
  · have t1 : y ^ 4 * (m ^ 4 - Z ^ 2) + 3 * m ^ 4 * y < x * y ^ 3 * Z ^ 2 := by
      have hy2 := rec_sq_of_lt hy0.le hs
      have h9 := rec_sq_of_lt (by decide : (0 : ℤ) ≤ 8) (show 8 < y by omega)
      linarith only [mul_lt_mul_of_pos_left hhigh (show 0 < y ^ 4 by positivity),
        mul_lt_mul_of_pos_left hy2 (show 0 < m ^ 2 * y ^ 3 by positivity),
        mul_lt_mul_of_pos_left h9 (show 0 < m ^ 4 * y by positivity),
        mul_lt_mul_of_pos_left hZ2 (show 0 < y ^ 3 by positivity),
        mul_le_mul_of_nonneg_right hx (show 0 ≤ y ^ 3 * Z ^ 2 by positivity),
        show 0 < m ^ 4 * y ^ 3 by positivity]
    have t2 : 3 * m ^ 2 * y * (y - x) * (2 * x * y * Z - m * (m ^ 2 + Z)) <
        7 * x * y ^ 3 * Z ^ 2 := by
      have hyx : 0 < y - x := by omega
      linarith only [mul_pos (show 0 < m ^ 3 * y * (y - x) by positivity) hsum,
        mul_lt_mul_of_pos_right hZ (show 0 < x * y ^ 3 * Z by positivity),
        show 0 < x ^ 2 * m ^ 2 * y ^ 2 * Z by positivity,
        show 0 < x * y ^ 3 * Z ^ 2 by positivity]
    apply lt_of_mul_lt_mul_right _ (sq_nonneg Z)
    linarith only [e, t1, t2]

private theorem mean_margin_aux {m x h y A B : ℤ}
    (hx : 3 ≤ x) (hh : 0 < h) (hy : 9 ≤ y) (hs : y < m)
    (hid : h = m - x ^ 2) (hm2 : m ≤ 2 * x ^ 2)
    (ha : A = m * y - 2 * x * y ^ 2 + 3 * h * m ^ 2)
    (hb : B = 3 * m ^ 2 * A - y ^ 4)
    (hl : 4 * x * y ^ 3 < 5 * B) (hu : B < 8 * x * y ^ 3) :
    x ^ 3 * y ^ 3 < m ^ 2 * margin m x h y ∧
    3 * m ^ 2 * margin m x h y < 40 * x ^ 3 * y ^ 3 := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hm : 0 < m := by omega
  have ha0 : 0 < A := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg m)
    linarith only [hb, hl, show 0 < x * y ^ 3 by positivity, show 0 < y ^ 4 by positivity]
  have ha1 : A < m * y := by
    have h4 : 4 * x ≤ m + 2 := by
      linarith only [hid, show 1 ≤ h by omega,
        mul_nonneg (show 0 ≤ x - 3 by omega) (show 0 ≤ x - 1 by omega)]
    have hxy : 8 * x + y ≤ 3 * m + 4 := by omega
    have hm1 : y ^ 2 ≤ (m - 1) ^ 2 := by
      linarith only [mul_nonneg (show 0 ≤ m - 1 - y by omega) (show 0 ≤ m - 1 + y by omega)]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg m)
    linarith only [hu, hb, mul_le_mul_of_nonneg_right hxy (show 0 ≤ y ^ 3 by positivity),
      mul_le_mul_of_nonneg_right hm1 (show 0 ≤ y * (3 * m + 4) by positivity),
      mul_nonneg hy0.le (show 0 ≤ 5 * m - 4 by omega), show 0 ≤ m ^ 2 * y by positivity]
  have e : 3 * m ^ 2 * margin m x h y =
      4 * x ^ 2 * B + (m * y - A) * (2 * x * y ^ 2 + 3 * h * m ^ 2) := by
    rw [hb, ha]
    unfold margin
    ring
  have hp : 0 < 2 * x * y ^ 2 + 3 * h * m ^ 2 := by positivity
  constructor
  · linarith only [e, mul_pos (sub_pos.mpr ha1) hp,
      mul_lt_mul_of_pos_left hl (show 0 < x ^ 2 by positivity),
      show 0 < x ^ 3 * y ^ 3 by positivity]
  · have hs1 : 2 * x * y ^ 2 + 3 * h * m ^ 2 < 4 * x * y ^ 2 := by
      linarith only [ha1, ha]
    linarith only [e, mul_pos ha0 hp,
      mul_lt_mul_of_pos_left hu (show 0 < x ^ 2 by positivity),
      mul_lt_mul_of_pos_left hs1 (show 0 < m * y by positivity),
      mul_le_mul_of_nonneg_right hm2 (show 0 ≤ x * y ^ 3 by positivity)]

private lemma floor_sq_int {v n : ℤ} (hv : 0 ≤ v) (lo : v ^ 2 ≤ n)
    (hi : n < (v + 1) ^ 2) : Int.sqrt n = v := by
  obtain ⟨hl,hu⟩ := rec_sqrt_spec ((sq_nonneg v).trans lo)
  have hn := Int.sqrt_nonneg n
  have h₁ := rec_lt_of_sq (show 0 ≤ v + 1 by omega) (lt_of_le_of_lt hl hi)
  have h₂ := rec_lt_of_sq (show 0 ≤ Int.sqrt n + 1 by omega) (lt_of_le_of_lt lo hu)
  omega

private theorem mean_round {m x h y : ℤ} (hx : 0 < x) (hy : 9 ≤ y) (hs : y < m)
    (hxy : 5 * m < 3 * x * y)
    (hl : x ^ 3 * y ^ 3 < m ^ 2 * margin m x h y)
    (hu : 3 * m ^ 2 * margin m x h y < 40 * x ^ 3 * y ^ 3) :
    roundY m x h = y := by
  have hy0 : 0 < y := by omega
  have hm : 0 < m := by omega
  have hC : 0 < margin m x h y := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg m)
    linarith only [hl, show 0 < x ^ 3 * y ^ 3 by positivity]
  have hstep : margin m x h y < 4 * x ^ 2 * (4 * x * y - m) := by
    have hc : 3 * margin m x h y < 40 * x ^ 3 * y := by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg m)
      linarith only [hu,
        mul_lt_mul_of_pos_left (rec_sq_of_lt hy0.le hs) (show 0 < x ^ 3 * y by positivity)]
    linarith only [hc, mul_lt_mul_of_pos_left hxy (show 0 < x ^ 2 by positivity),
      show 0 < x ^ 3 * y by positivity]
  have hn : margin m x h (y + 1) < 0 := by
    unfold margin at hstep ⊢
    linarith only [hstep, show 0 < x ^ 3 by positivity]
  let T := m ^ 2 * adjDisc x h
  have eq (a : ℤ) : T - (4 * x ^ 2 * a - m * x) ^ 2 = 2 * x * margin m x h a := by
    unfold T adjDisc margin
    ring
  have hlo : (4 * x ^ 2 * y - m * x) ^ 2 < T := by
    rw [← sub_pos, eq]
    exact mul_pos (by omega) hC
  have hhi : T < (4 * x ^ 2 * (y + 1) - m * x) ^ 2 := by
    rw [← sub_neg, eq]
    exact mul_neg_of_pos_of_neg (by omega) hn
  obtain ⟨a,b⟩ := rec_sqrt_spec (le_trans (sq_nonneg _) hlo.le)
  have hright : 0 ≤ 4 * x ^ 2 * (y + 1) - m * x := by
    linarith only [mul_lt_mul_of_pos_left hxy hx, show 0 < x ^ 2 * y by positivity,
      sq_nonneg x]
  have lo := rec_lt_of_sq (show 0 ≤ Int.sqrt T + 1 by linarith only [Int.sqrt_nonneg T])
    (hlo.trans b)
  have hi := rec_lt_of_sq hright (lt_of_le_of_lt a hhi)
  have lo' : 4 * x ^ 2 * y - m * x ≤ Int.sqrt T := by omega
  change (m * x + Int.sqrt T) / (4 * x ^ 2) = y
  apply (Int.ediv_eq_iff_of_pos (by positivity : 0 < 4 * x ^ 2)).mpr
  constructor <;> linarith only [lo', hi]

theorem centered_mean {m d z u : ℤ} (hc : Centered m d z u) (hs : d ^ 2 < m) :
    Int.sqrt m = rootX m d z ∧ meanY m = d ^ 2 ∧ meanD m = d ∧ meanZ m = z ∧
    residueH m d = defect m d z ∧
    rootX m d z ^ 3 * (d ^ 2) ^ 3 < m ^ 2 * margin m (rootX m d z) (defect m d z) (d ^ 2) ∧
    3 * m ^ 2 * margin m (rootX m d z) (defect m d z) (d ^ 2) <
      40 * rootX m d z ^ 3 * (d ^ 2) ^ 3 := by
  let x := rootX m d z
  let h := defect m d z
  let y := d ^ 2
  obtain ⟨hx,hh,hlt,hm2,hup,_⟩ := centered_envelope hc hs
  obtain ⟨_,_,hZ,hq⟩ := env_positive hc hs
  have hd := hc.1
  have h3 := hc.2.2.1
  have hd3 : 3 ≤ d := by omega
  have hy : 9 ≤ y := by
    unfold y
    linarith only [mul_nonneg (show 0 ≤ d - 3 by omega) (show 0 ≤ d + 3 by omega)]
  have hid : h = m - x ^ 2 := rfl
  have he : 9 * h * (d * z) ^ 2 = 6 * x * (d * z) * y ^ 2 + y ^ 4 - 3 * y * (m ^ 3 - 1) := by
    unfold h x y
    linarith only [hq]
  have hz : d * z = m ^ 2 + x - y := by unfold x rootX y; ring
  have hu : h * m ^ 2 < x * y ^ 2 := by unfold h x y; linarith only [hup]
  obtain ⟨hl,hx3,hxy⟩ := mean_scale hx hh hy hs hid hu
  let A := m * y - 2 * x * y ^ 2 + 3 * h * m ^ 2
  let B := 3 * m ^ 2 * A - y ^ 4
  have ha : A = m * y - 2 * x * y ^ 2 + 3 * h * m ^ 2 := rfl
  have hb : B = 3 * m ^ 2 * A - y ^ 4 := rfl
  obtain ⟨b₁,b₂⟩ := mean_B_bounds hx3 hh hy hs hid hxy hZ hz he ha hb
  obtain ⟨c₁,c₂⟩ := mean_margin_aux hx3 hh hy hs hid hm2 ha hb b₁ b₂
  have rx : Int.sqrt m = x := by
    change h < x at hl
    change 0 < h at hh
    change 0 < x at hx
    apply floor_sq_int hx.le
    · linarith only [hh, hid]
    · linarith only [hid, hl, hx]
  have ry : meanY m = y := by
    unfold meanY
    rw [rx]
    exact mean_round hx hy hs hxy c₁ c₂
  have rd : meanD m = d := by
    unfold meanD
    rw [ry]
    exact floor_sq_int hd.le (le_refl (d ^ 2)) (rec_sq_of_lt hd.le (show d < d + 1 by omega))
  have rz : meanZ m = z := by
    unfold meanZ
    rw [rx,rd,show m ^ 2 + x = d * (z + d) by unfold x rootX; ring]
    rw [Int.mul_ediv_cancel_left _ hd.ne']
    ring
  exact ⟨rx,ry,rd,rz,(defect_residue hh.le hlt).symm,c₁,c₂⟩

/-! The exact split of WX10. All candidates use integer operations. -/

def MeanHit (m : ℤ) : Prop :=
  meanD m ^ 2 < m ∧ meanY m = meanD m ^ 2 ∧
  residueH m (meanD m) = m - Int.sqrt m ^ 2 ∧ Hit m (meanD m) (meanZ m)

def WideExclusion : Prop :=
  ∀ m d : ℤ, m ≤ d ^ 2 → 0 < disc m d → ¬ Hit m d (candidateZ m d)

theorem small_hit_recovery {m d z : ℤ} (p : Hit m d z) (s : d ^ 2 < m) :
    MeanHit m ∧ meanD m = d ∧ meanZ m = z := by
  obtain ⟨u,hc⟩ := (hit_iff_centered m d z).mp p
  obtain ⟨rx,ry,rd,rz,rh,_⟩ := centered_mean hc s
  refine ⟨?_,rd,rz⟩
  unfold MeanHit
  rw [rd,rz,ry,rx]
  exact ⟨s,rfl,rh,p⟩

theorem small_hit_unique {m d z d' z' : ℤ}
    (p : Hit m d z) (s : d ^ 2 < m) (p' : Hit m d' z') (s' : d' ^ 2 < m) :
    d = d' ∧ z = z' := by
  obtain ⟨_,e₁,e₂⟩ := small_hit_recovery p s
  obtain ⟨_,e₃,e₄⟩ := small_hit_recovery p' s'
  exact ⟨e₁.symm.trans e₃,e₂.symm.trans e₄⟩

theorem target_iff_mean_and_wide :
    Target ↔ (∀ m : ℤ, ¬ MeanHit m) ∧ WideExclusion := by
  constructor
  · intro root
    exact ⟨fun _ h => hit_refutes_target h.2.2.2 root,
      fun _ _ _ _ h => hit_refutes_target h root⟩
  · rintro ⟨small,wide⟩
    apply target_iff_grid_exact.mpr
    intro m d hdisc hit
    rcases lt_or_ge (d ^ 2) m with hs | hw
    · exact small m (small_hit_recovery hit hs).1
    · exact wide m d hw hdisc hit

/-! Uniform constants are positive integers. The square-root statement
    is m ≤ C d², so it covers the wide branch with any C ≥ 1. -/

def SquareGap : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ m d z : ℤ, Hit m d z → m ≤ C * d ^ 2

def LinearDefect : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ m d z : ℤ, Hit m d z → d ^ 2 < m →
    rootX m d z ≤ C * defect m d z

def GcdBound : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ m d z : ℤ, Hit m d z → d ^ 2 < m →
    smallG m d z * largeG m d z ≤ C * defect m d z

def MeanSeparation : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ m : ℤ, MeanHit m →
    Int.sqrt m ^ 3 * meanY m ≤
      C * margin m (Int.sqrt m) (m - Int.sqrt m ^ 2) (meanY m)

theorem linear_of_square (gap : SquareGap) : LinearDefect := by
  obtain ⟨C,hC,H⟩ := gap
  refine ⟨4 * C ^ 2, by positivity, ?_⟩
  intro m d z hit s
  obtain ⟨u,hc⟩ := (hit_iff_centered m d z).mp hit
  obtain ⟨_,hh,_,_,_,hu⟩ := centered_envelope hc s
  have hm := hit.1.trans hit.2.1
  have h := H m d z hit
  have h2 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ C * d ^ 2 + m by positivity)
  have hd := hit.1
  apply le_of_mul_le_mul_right _ (show 0 < d ^ 4 by positivity)
  linarith only [hu, mul_nonneg hh.le h2]

theorem gcd_of_linear (gap : LinearDefect) : GcdBound := by
  obtain ⟨C,hC,H⟩ := gap
  refine ⟨4 * C, by positivity, ?_⟩
  intro m d z hit s
  obtain ⟨u,hc⟩ := (hit_iff_centered m d z).mp hit
  obtain ⟨hx,_,_,hm,_,_⟩ := centered_envelope hc s
  have hdx : d < 2 * rootX m d z := by
    apply rec_lt_of_sq (by positivity)
    linarith only [s, hm, sq_nonneg (rootX m d z)]
  linarith only [hdx, H m d z hit s, (gcd_product_bounds hit).2]

theorem square_of_gcd (gap : GcdBound) : SquareGap := by
  obtain ⟨C,hC,H⟩ := gap
  refine ⟨C,hC,?_⟩
  intro m d z hit
  rcases lt_or_ge (d ^ 2) m with s | w
  · obtain ⟨u,hc⟩ := (hit_iff_centered m d z).mp hit
    obtain ⟨_,hh,_,_,hu,_⟩ := centered_envelope hc s
    have hd := hit.1
    have hm := hd.trans hit.2.1
    have hdh := (gcd_product_bounds hit).1.trans (H m d z hit s)
    have hxd : rootX m d z * d < m := by
      unfold defect at hh
      linarith only [hh,s,sq_nonneg (rootX m d z - d)]
    apply le_of_mul_le_mul_right _ (show 0 < m * d by positivity)
    linarith only [mul_le_mul_of_nonneg_right hdh (sq_nonneg m),
      mul_lt_mul_of_pos_left hu hC,
      mul_lt_mul_of_pos_left hxd (show 0 < C * d ^ 3 by positivity)]
  · linarith only [w,mul_le_mul_of_nonneg_right (show 1 ≤ C by omega) (sq_nonneg d)]

theorem square_iff_linear : SquareGap ↔ LinearDefect :=
  ⟨linear_of_square, fun h => square_of_gcd (gcd_of_linear h)⟩

theorem square_iff_gcd : SquareGap ↔ GcdBound :=
  ⟨fun h => gcd_of_linear (linear_of_square h), square_of_gcd⟩

theorem square_iff_mean_separation : SquareGap ↔ MeanSeparation := by
  constructor
  · rintro ⟨C,hC,H⟩
    refine ⟨C ^ 2, by positivity, ?_⟩
    intro m p
    have hit := p.2.2.2
    obtain ⟨u,hc⟩ := (hit_iff_centered _ _ _).mp hit
    obtain ⟨rx,ry,_,_,_,hl,_⟩ := centered_mean hc p.1
    rw [rx,ry]
    change rootX m (meanD m) (meanZ m) ^ 3 * meanD m ^ 2 ≤
      C ^ 2 * margin m (rootX m (meanD m) (meanZ m))
        (defect m (meanD m) (meanZ m)) (meanD m ^ 2)
    have hx := (centered_envelope hc p.1).1
    have hd := hit.1
    have hm := hd.trans hit.2.1
    have h := H _ _ _ hit
    have h2 := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ C * meanD m ^ 2 + m by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < m ^ 2 by positivity)
    linarith only [mul_lt_mul_of_pos_left hl (show 0 < C ^ 2 by positivity),
      mul_nonneg (show 0 ≤ rootX m (meanD m) (meanZ m) ^ 3 * meanD m ^ 2 by positivity) h2]
  · rintro ⟨C,hC,H⟩
    refine ⟨4 * C, by positivity, ?_⟩
    intro m d z hit
    rcases lt_or_ge (d ^ 2) m with s | w
    · obtain ⟨u,hc⟩ := (hit_iff_centered _ _ _).mp hit
      obtain ⟨rx,ry,_,_,_,_,hu⟩ := centered_mean hc s
      have h := H m (small_hit_recovery hit s).1
      rw [rx,ry] at h
      change rootX m d z ^ 3 * d ^ 2 ≤ C * margin m (rootX m d z) (defect m d z) (d ^ 2) at h
      have hx := (centered_envelope hc s).1
      have hd := hit.1
      have hm := hd.trans hit.2.1
      have hs : 3 * m ^ 2 < 40 * C * d ^ 4 := by
        apply lt_of_mul_lt_mul_right _ (show 0 ≤ rootX m d z ^ 3 * d ^ 2 by positivity)
        linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg m),
          mul_lt_mul_of_pos_left hu hC]
      have hC2 := mul_nonneg hC.le (show 0 ≤ C - 1 by omega)
      have hsq : m ^ 2 < (4 * C * d ^ 2) ^ 2 := by
        linarith only [hs,mul_nonneg hC2 (show 0 ≤ d ^ 4 by positivity),
          show 0 < C * d ^ 4 by positivity]
      exact (rec_lt_of_sq (by positivity) hsq).le
    · linarith only [w,mul_le_mul_of_nonneg_right (show 1 ≤ 4 * C by omega) (sq_nonneg d)]

end ThreeCubesIndex
