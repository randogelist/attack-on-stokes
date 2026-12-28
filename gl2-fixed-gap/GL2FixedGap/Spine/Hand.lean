import GL2FixedGap.Spine.Defs

/-!
BX02. Short polynomial proofs independent of the finite sign tables.
The total proof transports the parent's bound by preserving the product
and translating the mean. The directional proof also detects a squared
gap greater than one on the same set of rows.
-/

set_option autoImplicit false
noncomputable section
namespace GL2FixedGap

open GL2Improvement Filter

variable {ι : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {x y : ι → ℝ}

/-- The right hand side of (4), for a gap in the absolute eigenvalues. -/
def handBound (t : ℝ) : ℝ :=
  (1098 - 5518 * (t^2/2) - 3274 * (t^2/2)^2 + 2052 * (t^2/2)^3) / 4036

def shiftedPoly (u p : ℝ) : ℝ :=
  54 * (139 - 38*u) * (u^2-p) - (27*p - 68*u + 24)^2

private theorem shifted_negative {u p : ℝ} (hl : -(1:ℝ)/2 ≤ u)
    (hu : u ≤ 0) (hp : 0 ≤ p) : shiftedPoly u p ≤ 0 := by
  have h₁ : 0 ≤ (u+1/2)*u^2 :=
    mul_nonneg (by linarith only [hl]) (sq_nonneg _)
  have h₂ : 0 ≤ (u+1/2)*(-u) :=
    mul_nonneg (by linarith only [hl]) (neg_nonneg.mpr hu)
  have h₃ : 0 ≤ (163-106*u)*p :=
    mul_nonneg (by linarith only [hu]) hp
  unfold shiftedPoly
  linarith only [hu, h₁, h₂, h₃, sq_nonneg p]

private theorem shifted_large_prod {u p : ℝ} (hp : u^2 ≤ p) :
    shiftedPoly u p ≤ 0 := by
  have hq : 0 ≤ 27*u^2 - 106*u + 163 := by
    linarith only [sq_nonneg (27*u-53)]
  have he : shiftedPoly u p =
      -(27*u^2-68*u+24)^2 - 54*(27*u^2-106*u+163)*(p-u^2) -
      729*(p-u^2)^2 := by
    unfold shiftedPoly
    ring
  rw [he]
  have h₁ := mul_nonneg hq (sub_nonneg.mpr hp)
  linarith only [h₁, sq_nonneg (27*u^2-68*u+24), sq_nonneg (p-u^2)]

set_option maxHeartbeats 600000 in
/-- If the shifted mean and the original product can be realized by a
nonnegative pair, the earlier short polynomial estimate applies. -/
private theorem shifted_cap {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hl : p ≤ u^2) : shiftedPoly u p ≤ 4036 := by
  let r := Real.sqrt (u^2-p)
  have hr : r^2 = u^2-p := Real.sq_sqrt (sub_nonneg.mpr hl)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : r ≤ u := by
    by_contra! h
    linarith only [mul_pos (sub_pos.mpr h) (show 0 < r+u by linarith only [h, hu]), hr, hp]
  have ha : avg (u+r) (u-r) = u := by unfold avg; ring
  have hb : prod (u+r) (u-r) = p := by
    unfold prod
    linarith only [hr]
  calc
    shiftedPoly u p = shortPoly (u+r) (u-r) := by
      simp only [shiftedPoly, shortPoly, gap, ha, hb]
    _ ≤ 4036 * mismatch (u+r) (u-r) :=
      GL2Improvement.short_le _ _ (add_nonneg hu hr₀) (sub_nonneg.mpr hr₁)
    _ ≤ 4036 := by unfold mismatch; split <;> norm_num

set_option maxHeartbeats 800000 in
theorem shifted_hit {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shiftedPoly (avg a b - t^2/2) (prod a b) ≤ 4036 * totalHit t a b := by
  let u := avg a b - t^2/2
  have hp : 0 ≤ prod a b := mul_nonneg ha hb
  have hzero : (0 : ℝ) ≤ 4036 * totalHit t a b := by
    unfold totalHit
    split <;> norm_num
  have hl : -(1:ℝ)/2 ≤ u := by
    dsimp [u, avg]
    linarith only [ha, hb, pow_le_pow_left₀ ht ht' 2]
  rcases le_total u 0 with hu | hu
  · exact (shifted_negative hl hu hp).trans hzero
  rcases le_or_gt (u^2) (prod a b) with h | h
  · exact (shifted_large_prod h).trans hzero
  have hs : (Real.sqrt a * Real.sqrt b)^2 = prod a b := by
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, prod]
  have hslt : Real.sqrt a * Real.sqrt b < u := by
    by_contra! hle
    have hpw := pow_le_pow_left₀ hu hle 2
    rw [hs] at hpw
    exact (not_lt_of_ge hpw) h
  have hit : t < |Real.sqrt a - Real.sqrt b| := by
    by_contra! hle
    have hh := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at hh
    dsimp [u, avg] at hslt
    linarith only [hh, hslt, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [totalHit, if_pos hit, mul_one]
  exact shifted_cap hu hp h.le

set_option maxHeartbeats 800000 in
theorem shifted_mean (T : Table M x y) (h : ℝ) :
    Moment M (fun i => shiftedPoly (avg (x i) (y i) - h) (prod (x i) (y i)))
      (1098 - 5518*h - 3274*h^2 + 2052*h^3) := by
  have ha := T.shortMean.add (T.a2.scale (6156*h))
  have hb := ha.sub (T.a.scale (6156*h^2 + 5764*h))
  have hc := hb.add (T.mass.scale (2052*h^3 + 2882*h^2 - 3264*h))
  apply (hc.sub (T.p.scale (5724*h))).changeRow
  · intro i
    unfold shiftedPoly shortPoly gap
    ring
  · ring

theorem BX02_total (T : Table M x y) (P : PositiveMean M)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Minor atTop (fun X => M X (fun i => totalHit t (x i) (y i))) (handBound t) :=
  GL2Improvement.certificate P (shifted_mean T (t^2/2)) (k := 4036)
    (by norm_num) rfl (fun i => shifted_hit (hx i) (hy i) ht ht')

/-- Directional polynomial valid for either fourth-lift flag. -/
def handDir (a b : ℝ) : ℝ :=
  3*(a-b-1)*(a-b/5)^2 - a^2*(a-2)^2

set_option maxHeartbeats 800000 in
/-- A positive value detects both strict gaps at once. -/
theorem handDir_support {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < handDir a b) :
    1 < a-b ∧ 3/8 < Real.sqrt a - Real.sqrt b ∧ handDir a b ≤ 432/5 := by
  have hpos : a^2*(a-2)^2 < 3*(a-b-1)*(a-b/5)^2 := sub_pos.mp h
  have hd : 1 < a-b := by
    by_contra! hn
    have hr : 3*(a-b-1)*(a-b/5)^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hn))
        (sq_nonneg _)
    have hl := mul_nonneg (sq_nonneg a) (sq_nonneg (a-2))
    exact not_lt_of_ge (hr.trans hl) hpos
  have hsq : (a-b/5)^2 ≤ a^2 :=
    pow_le_pow_left₀ (by linarith only [hd, hb]) (by linarith only [hb]) 2
  have hbig : handDir a b ≤ a^2 * (3*(a-b-1) - (a-2)^2) := by
    unfold handDir
    linarith only [mul_le_mul_of_nonneg_left hsq
      (show 0 ≤ 3*(a-b-1) by linarith only [hd])]
  have hgain : 0 < 3*(a-b-1) - (a-2)^2 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hn))
      (h.trans_le hbig)
  refine ⟨hd, ?_, ?_⟩
  · by_contra! hle
    have hr : 1 ≤ Real.sqrt a := by
      by_contra! hn
      linarith only [mul_pos (sub_pos.mpr hn)
        (show 0 < 1+Real.sqrt a by positivity), Real.sq_sqrt ha, hd, hb]
    have hs : (Real.sqrt a-3/8)^2 ≤ (Real.sqrt b)^2 :=
      pow_le_pow_left₀ (by linarith only [hr]) (by linarith only [hle]) 2
    have hbnd : a-b ≤ a/4 + 27/64 := by
      linarith only [hs, Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt a-3/2)]
    linarith only [hbnd, hgain, sq_nonneg (a-19/8)]
  · calc
      handDir a b ≤ a^2 * (3*(a-b-1) - (a-2)^2) := hbig
      _ ≤ a^2 * (-a^2+7*a-7) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb]) (sq_nonneg _)
      _ ≤ 432/5 := by
        have hsq₁ := mul_nonneg (sq_nonneg (a-9/2)) (sq_nonneg (a+1))
        linarith only [hsq₁, sq_nonneg (a-21/5)]

theorem handDir_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    handDir a b ≤ (432/5) * dirHit (3/8) a b := by
  by_cases h : 0 < handDir a b
  · obtain ⟨_, hit, hcap⟩ := handDir_support ha hb h
    rw [dirHit, if_pos hit, mul_one]
    exact hcap
  · exact (le_of_not_gt h).trans (by unfold dirHit; split <;> norm_num)

set_option maxHeartbeats 800000 in
theorem handDir_mean (T : Raw M x y) :
    Moment M (fun i => handDir (x i) (y i)) (8/5) := by
  have h₁ := ((T.x3.scale 7).sub (T.x2.scale 7)).sub T.x4
  have h₂ := (h₁.sub (T.x2y.scale (21/5))).add (T.xy2.scale (33/25))
  have h₃ := (h₂.sub (T.y3.scale (3/25))).add (T.xy.scale (6/5))
  apply (h₃.sub (T.y2.scale (3/25))).changeRow
  · intro i
    unfold handDir
    ring
  · norm_num

theorem BX02_direction (T : Raw M x y) (P : PositiveMean M)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    Minor atTop (fun X => M X (fun i => dirHit (3/8) (x i) (y i))) (1/54) :=
  GL2Improvement.certificate P (handDir_mean T) (k := 432/5)
    (by norm_num) (by norm_num) (fun i => handDir_le (hx i) (hy i))

/-- The two inequalities hold at the same rows. -/
def jointHit (a b : ℝ) : ℝ :=
  if 1 < a-b ∧ 3/8 < Real.sqrt a - Real.sqrt b then 1 else 0

theorem BX02_joint (T : Raw M x y) (P : PositiveMean M)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    Minor atTop (fun X => M X (fun i => jointHit (x i) (y i))) (1/54) := by
  refine GL2Improvement.certificate P (handDir_mean T) (k := 432/5)
    (by norm_num) (by norm_num) ?_
  intro i
  by_cases h : 0 < handDir (x i) (y i)
  · obtain ⟨hd, ht, hcap⟩ := handDir_support (hx i) (hy i) h
    rw [jointHit, if_pos (And.intro hd ht), mul_one]
    exact hcap
  · exact (le_of_not_gt h).trans (by unfold jointHit; split <;> norm_num)

end GL2FixedGap
end
