import CollatzDeltaOne.Spine.Reserve

/-!
The local rank estimates in §21.5 suffice for the two signs used by
Single.main. Take the infimum of the ranks at and above Q. This avoids
assuming convergence of the stopped masses and avoids choosing a limit.
The two local bounds still need the projected-law estimates of §21.5.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single
open Filter
set_option autoImplicit false
set_option maxHeartbeats 1500000

def shifted : ℝ := Reserve.x₀ - 11/50

def stepLoss (x : ℝ) : ℝ :=
  47040 * Real.sqrt x * Real.exp (x / 2 - 9 * Reserve.a x / 2) +
    4 * Real.exp (-5 * x)

/-- B=0, M=1, on one interval r ≤ t ≤ 1.01r. The intermediate
rank is floor(0.805r). The two bounds are used on different domains. -/
structure LocalEstimates (g : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ g j
  coarse : ∀ r t : ℕ, Real.exp shifted ≤ (r : ℝ) → r ≤ t → 100*t ≤ 101*r →
    |g t - g r| ≤ Reserve.coarse (Real.log r) / 50 + stepLoss (Real.log r)
  fine : ∀ r t : ℕ, Q ≤ r → r ≤ t → 100*t ≤ 101*r →
    |g t - g r| ≤ Reserve.fine (Real.log r) * Real.sqrt (g (805*r/1000)) / 50 +
      stepLoss (Real.log r)

private theorem local_sum {g F : ℕ → ℝ} {r : ℕ} (hr : 10000 ≤ r)
    (hd : ∀ i : ℕ, r ≤ i → F (101*i/100) ≤ 49/50 * F i)
    (hl : ∀ i j : ℕ, r ≤ i → i ≤ j → 100*j ≤ 101*i → |g j - g i| ≤ F i / 50)
    (j : ℕ) (hj : r ≤ j) : |g j - g r| ≤ F r := by
  have aux (n : ℕ) : ∀ i : ℕ, r ≤ i → i ≤ j → j ≤ i+n → |g j-g i| ≤ F i := by
    induction n with
    | zero =>
      intro i hi hij hn
      have h := hl i j hi hij (by omega)
      linarith only [h, abs_nonneg (g j-g i)]
    | succ n ih =>
      intro i hi hij hn
      by_cases h : 100*j ≤ 101*i
      · linarith only [hl i j hi hij h, abs_nonneg (g j-g i)]
      · let k := 101*i/100
        have hk : i < k := by dsimp [k]; omega
        have he : k ≤ j := by dsimp [k]; omega
        have hb := ih k (hi.trans hk.le) he (by omega)
        have hc := hl i k hi hk.le (by dsimp [k]; omega)
        have hdk : F k ≤ 49/50 * F i := hd i hi
        linarith only [abs_sub_le (g j) (g k) (g i), hb, hc, hdk]
  exact aux j r le_rfl hj (by omega)

private theorem signs_of_diameter {g : ℕ → ℝ}
    (hn : ∀ j, 0 ≤ g j)
    (hQ : Real.exp shifted ≤ (Q : ℝ))
    (hc : ∀ i j : ℕ, Real.exp shifted ≤ (i : ℝ) → i ≤ j →
      |g j - g i| ≤ Reserve.coarse shifted + 1/10^30)
    (hf : ∀ e : ℝ, 0 ≤ e → (∀ i : ℕ, Real.exp shifted ≤ (i : ℝ) → g i ≤ e) →
      ∀ j : ℕ, Q ≤ j →
        |g j - g Q| ≤ Reserve.fine Reserve.x₀ * Real.sqrt e + 1/10^30) :
    ∃ b e : ℝ, Reserve.Comparison (g Q) b e ∧
      ∀ᶠ j in atTop, Reserve.Comparison (2*b-g j) b e := by
  let S := g '' Set.Ici Q
  let b := sInf S
  let C := Reserve.coarse shifted + 1/10^30
  have hs : S.Nonempty := ⟨g Q, Q, Set.mem_Ici.mpr (le_refl Q), rfl⟩
  have h0 : ∀ x ∈ S, (0:ℝ) ≤ x := by
    rintro _ ⟨i,_,rfl⟩
    exact hn i
  have hb : 0 ≤ b := le_csInf hs h0
  have hlo (i : ℕ) (hi : Q ≤ i) : b ≤ g i :=
    csInf_le (show BddBelow S from ⟨0,h0⟩) (show g i ∈ S from ⟨i,hi,rfl⟩)
  have he (i : ℕ) (hi : Real.exp shifted ≤ (i : ℝ)) : g i ≤ b+C := by
    apply sub_le_iff_le_add.mp
    apply le_csInf hs
    rintro _ ⟨j,hj,rfl⟩
    have hj' : Real.exp shifted ≤ (j : ℝ) :=
      hQ.trans (Nat.cast_le.mpr (show Q ≤ j from hj))
    rcases le_total i j with hij | hji
    · have h : |g j-g i| ≤ C := hc i j hi hij
      linarith only [(abs_le.mp h).1]
    · have h : |g i-g j| ≤ C := hc j i hj' hji
      linarith only [(abs_le.mp h).2]
  have hE := (hn Q).trans (he Q hQ)
  have hf' := hf (b+C) hE he
  let D := Reserve.fine Reserve.x₀ * Real.sqrt (b+C) + 1/10^30
  have hD : 0 ≤ D := (abs_nonneg _).trans (hf' Q le_rfl)
  have hq : g Q - D ≤ b := by
    apply le_csInf hs
    rintro _ ⟨j,hj,rfl⟩
    have h : |g j-g Q| ≤ D := hf' j hj
    linarith only [(abs_le.mp h).1]
  have herr : b+C-b ≤ C := by linarith
  refine ⟨b,b+C,⟨hb,hE,?_,herr⟩,?_⟩
  · change g Q - b ≤ D
    linarith only [hq]
  · filter_upwards [eventually_ge_atTop Q] with j hj
    refine ⟨hb,hE,?_,herr⟩
    change 2*b-g j-b ≤ D
    linarith only [hlo j hj,hD]

private def ratio (x y : ℝ) : ℝ := Real.exp (-9*(y-x)/4)

private theorem sqrt_scaled {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : b ≤ a * (1+d/8)^2) :
    Real.sqrt b ≤ Real.sqrt a * (1+d/8) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt ha]
  exact h

private theorem scale_two {a b c d t : ℝ} (k : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (ha : 0 ≤ a)
    (hab : b ≤ a * (1+t/8)) (hcd : d ≤ c * (1+t/8))
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    k*b*d ≤ k*a*c * Real.exp (t/4) := by
  have he : (1+t/8)^2 ≤ Real.exp (t/4) := by
    have hh : 1+t/8 ≤ Real.exp (t/8) := by linarith only [Real.add_one_le_exp (t/8)]
    refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
    rw [sq, ← Real.exp_add, show t/8+t/8 = t/4 by ring]
  calc
    _ ≤ k*(a*(1+t/8))*(c*(1+t/8)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hab hk) hcd hd (by positivity)
    _ = k*a*c * (1+t/8)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

private theorem scale_exp {x y a b u v : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ a * Real.exp ((y-x)/4)) (hv : v + (y-x)/4 ≤ u - 9*(y-x)/4) :
    b * Real.exp v ≤ a * Real.exp u * ratio x y := by
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  unfold ratio
  rw [mul_assoc, ← Real.exp_add, mul_assoc a (Real.exp u), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hv])) ha

/-- Uniform log decay, with slack on the smaller range x ≥ 27.5. -/
private theorem decay {x y : ℝ} (hx : 55/2 ≤ x) (hxy : x ≤ y) :
    Reserve.coarse y ≤ Reserve.coarse x * ratio x y ∧
    Reserve.fine y ≤ Reserve.fine x * ratio x y ∧
    stepLoss y ≤ stepLoss x * ratio x y := by
  let t := y-x
  have ht : 0 ≤ t := sub_nonneg.mpr hxy
  have hy : y = x+t := by unfold t; ring
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hy0 : 0 ≤ y := hx0.trans hxy
  have hax : 34 ≤ Reserve.a x := by
    unfold Reserve.a
    nlinarith only [hx,sq_nonneg (x-55/2)]
  have had : x-7/2 ≤ Reserve.a x := by
    unfold Reserve.a
    nlinarith only [hx,sq_nonneg (x-55/2)]
  have hax0 : 0 ≤ Reserve.a x := by linarith only [hax]
  have hdiff : Reserve.a x + (24/7)*(y-x) ≤ Reserve.a y := by
    unfold Reserve.a
    nlinarith only [sq_nonneg (y-x), mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx)]
  have hs : Real.sqrt y ≤ Real.sqrt x * (1+t/8) := by
    apply sqrt_scaled hx0 ht
    nlinarith only [hy,mul_nonneg (sub_nonneg.mpr hx) ht,ht,mul_nonneg hx0 (sq_nonneg t)]
  have hq : Real.sqrt (Real.sqrt y) ≤ Real.sqrt (Real.sqrt x) * (1+t/8) := by
    apply sqrt_scaled (Real.sqrt_nonneg _) ht
    exact hs.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [ht,sq_nonneg t]) (Real.sqrt_nonneg _))
  have hr : Real.sqrt (Reserve.a y) ≤ Real.sqrt (Reserve.a x) * (1+t/8) := by
    apply sqrt_scaled hax0 ht
    have h₁ : (x-7/2)/7 ≤ Reserve.a x / 4 := by linarith only [had,hax]
    have h₂ : (1:ℝ)/14 ≤ Reserve.a x / 64 := by linarith only [hax]
    have he : Reserve.a y = Reserve.a x + (x-7/2)/7*t + (1/14:ℝ)*t^2 := by
      rw [hy]
      unfold Reserve.a
      ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right h₁ ht,
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg t)]
  refine ⟨?_,?_,?_⟩
  · unfold Reserve.coarse
    rw [Real.sqrt_mul hy0, Real.sqrt_mul hx0]
    simp only [← mul_assoc]
    refine scale_exp (by positivity) ?_ ?_
    · exact scale_two _ (by norm_num) ht (Real.sqrt_nonneg _)
        hs hr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · linarith only [hdiff,hxy]
  · unfold Reserve.fine
    refine scale_exp (by positivity) ?_ ?_
    · exact scale_two _ (by norm_num) ht (Real.sqrt_nonneg _)
        hq hr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · linarith only [hdiff,hxy]
  · unfold stepLoss
    rw [add_mul]
    apply add_le_add
    · refine scale_exp (by positivity) ?_ ?_
      · have h1 : (1:ℝ) ≤ 1 * (1+t/8) := by linarith only [ht]
        simpa only [mul_one] using
          scale_two 47040 (by norm_num) ht (Real.sqrt_nonneg _)
            hs h1 (by norm_num) (by norm_num)
      · linarith only [hdiff,hxy]
    · refine scale_exp (by norm_num) ?_ ?_
      · exact le_mul_of_one_le_right (by norm_num)
          (Real.one_le_exp_iff.mpr (by linarith only [hxy]))
      · linarith only [hxy]

private theorem two_pow_exp (n : ℕ) : (2:ℝ)^n ≤ Real.exp (n : ℝ) := by
  have hh : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh n
  rw [← Real.exp_nat_mul, mul_one] at h
  exact h

private theorem initial_loss {x : ℝ} (hx : 55/2 ≤ x) :
    50 * stepLoss x ≤ 1/10^30 := by
  have h₁ : ∀ v : ℝ, v ≤ -130 → Real.exp v ≤ (1:ℝ) / 2^130 := by
    intro v hv
    have hh : (2:ℝ)^130 ≤ Real.exp 130 := by simpa using two_pow_exp 130
    refine (Real.exp_le_exp.mpr hv).trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hh
  have h₂ : stepLoss (55/2) ≤ 1/10^30 / 50 := by
    have hs : Real.sqrt (55/2) ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    unfold stepLoss
    calc
      _ ≤ 47040 * 6 * ((1:ℝ)/2^130) + 4 * (1/2^130) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
          (h₁ _ (by norm_num [Reserve.a])) (Real.exp_pos _).le (by norm_num))
          (mul_le_mul_of_nonneg_left (h₁ _ (by norm_num)) (by norm_num))
      _ ≤ _ := by norm_num
  have h₃ : ratio (55/2) x ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hx])
  have h₄ : 0 ≤ stepLoss (55/2) := by unfold stepLoss; positivity
  have h₅ := (decay (le_refl (55/2)) hx).2.2.trans (mul_le_of_le_one_right h₄ h₃)
  linarith only [h₅,h₂]

private theorem large_rank {i : ℕ} (hi : 55/2 ≤ Real.log i) : 10000 ≤ i := by
  have hip : 0 < (i : ℝ) := by
    by_cases h : i = 0
    · subst i; norm_num at hi
    · exact_mod_cast Nat.pos_of_ne_zero h
  have ht : (2:ℝ)^15 ≤ Real.exp 15 := by simpa using two_pow_exp 15
  have hz : (10000:ℝ) ≤ (i : ℝ) := by
    rw [← Real.exp_log hip]
    exact (by norm_num : (10000:ℝ) ≤ 2^15).trans
      (ht.trans (Real.exp_le_exp.mpr (by linarith only [hi])))
  exact_mod_cast hz

private theorem ratio_step {i : ℕ} (hi : 10000 ≤ i) :
    ratio (Real.log i) (Real.log ((101*i/100 : ℕ) : ℝ)) ≤ 49/50 := by
  let k := 101*i/100
  have hmul : 10099*(i : ℝ) ≤ 10000*(k : ℝ) := by
    exact_mod_cast (show 10099*i ≤ 10000*k by dsimp [k]; omega)
  have hi0 : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hk0 : 0 < (k : ℝ) := by linarith only [hmul,hi0]
  have hh := Real.log_le_sub_one_of_pos (div_pos hi0 hk0)
  rw [Real.log_div hi0.ne' hk0.ne'] at hh
  have hdiv : (i : ℝ) / k ≤ 10000/10099 :=
    (div_le_iff₀ hk0).mpr (by linarith only [hmul])
  let d := 9 * (Real.log k - Real.log i) / 4
  have he : (50/49 : ℝ) ≤ Real.exp d := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    unfold d
    linarith only [hh,hdiv]
  change Real.exp (-9*(Real.log k - Real.log i)/4) ≤ 49/50
  rw [show -9*(Real.log k - Real.log i)/4 = -d by unfold d; ring,
    Real.exp_neg, ← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) he).trans (by norm_num)

private theorem from_local {g : ℕ → ℝ} {F : ℝ → ℝ}
    (hn : ∀ x, 0 ≤ F x)
    (hd : ∀ x y, 55/2 ≤ x → x ≤ y → F y ≤ F x * ratio x y)
    (x : ℝ) (hx : 55/2 ≤ x) (r : ℕ) (hr : Real.exp x ≤ (r : ℝ))
    (hl : ∀ i j : ℕ, r ≤ i → i ≤ j → 100*j ≤ 101*i →
      |g j - g i| ≤ F (Real.log i) / 50 + stepLoss (Real.log i))
    (j : ℕ) (hj : r ≤ j) :
    |g j - g r| ≤ F x + 1/10^30 := by
  have hr0 : 0 < (r : ℝ) := (Real.exp_pos _).trans_le hr
  have hxr : x ≤ Real.log r := (Real.le_log_iff_exp_le hr0).mpr hr
  have hr' := large_rank (hx.trans hxr)
  let A (i : ℕ) := F (Real.log i) + 50 * stepLoss (Real.log i)
  have ha (i : ℕ) (hi : r ≤ i) : A (101*i/100) ≤ 49/50 * A i := by
    let k := 101*i/100
    have hi0 : 0 < (i : ℝ) := hr0.trans_le (Nat.cast_le.mpr hi)
    have h₁ : 55/2 ≤ Real.log i :=
      (hx.trans hxr).trans (Real.log_le_log hr0 (Nat.cast_le.mpr hi))
    have h₂ : Real.log i ≤ Real.log k :=
      Real.log_le_log hi0 (Nat.cast_le.mpr (by dsimp [k]; omega))
    have h₃ := ratio_step (hr'.trans hi)
    have h₄ := (hd _ _ h₁ h₂).trans (mul_le_mul_of_nonneg_left h₃ (hn _))
    have h₅ := (decay h₁ h₂).2.2.trans (mul_le_mul_of_nonneg_left h₃
      (show 0 ≤ stepLoss (Real.log i) by unfold stepLoss; positivity))
    change F (Real.log k) + 50 * stepLoss (Real.log k) ≤
      49/50 * (F (Real.log i) + 50 * stepLoss (Real.log i))
    linarith only [h₄,h₅]
  have hL : ∀ i j : ℕ, r ≤ i → i ≤ j → 100*j ≤ 101*i → |g j-g i| ≤ A i / 50 := by
    intro i j hi hij ht
    dsimp only [A]
    linarith only [hl i j hi hij ht]
  have h₁ : ratio x (Real.log r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hxr])
  have h₂ := (hd x _ hx hxr).trans (mul_le_of_le_one_right (hn x) h₁)
  exact (local_sum hr' ha hL j hj).trans (add_le_add h₂ (initial_loss (hx.trans hxr)))

private theorem exp_rank : Real.exp Reserve.x₀ = (Q : ℝ) := by
  unfold Reserve.x₀ Q
  rw [show (40:ℝ) = ((40:ℕ) : ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

private theorem restart_at {i : ℕ} {x : ℝ} (hi : Q ≤ i) (hx : Real.exp x ≤ (i:ℝ)) :
    Real.exp (x-11/50) ≤ ((805*i/1000 : ℕ) : ℝ) := by
  have hh : (511/500 : ℝ) ≤ Real.exp (11/500) := by
    linarith only [Real.add_one_le_exp (11/500)]
  have he : (10000/8048:ℝ) ≤ Real.exp (11/50) := by
    calc
      _ ≤ (511/500:ℝ)^10 := by norm_num
      _ ≤ Real.exp (11/500)^10 := pow_le_pow_left₀ (by norm_num) hh 10
      _ = Real.exp (11/50) := by
        rw [← Real.exp_nat_mul]
        norm_num
  have hi' : 10000 ≤ i := le_trans (by norm_num [Q]) hi
  have hz : 8048 * (i : ℝ) ≤ 10000 * ((805*i/1000 : ℕ) : ℝ) := by
    exact_mod_cast (show 8048*i ≤ 10000*(805*i/1000) by omega)
  rw [Real.exp_sub]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  exact hx.trans ((by linarith only [hz] :
      (i : ℝ) ≤ ((805*i/1000 : ℕ) : ℝ) * (10000/8048)).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))

private theorem restart {i : ℕ} (hi : Q ≤ i) :
    Real.exp shifted ≤ ((805*i/1000 : ℕ) : ℝ) :=
  restart_at hi (exp_rank.le.trans (Nat.cast_le.mpr hi))

theorem nc113_signs {g : ℕ → ℝ} (h : LocalEstimates g) :
    ∃ b e : ℝ, Reserve.Comparison (g Q) b e ∧
      ∀ᶠ j in atTop, Reserve.Comparison (2*b-g j) b e := by
  have hlo : 55/2 ≤ shifted := by
    unfold shifted
    linarith only [Reserve.x₀_bounds.1]
  have hhi : shifted ≤ Reserve.x₀ := sub_le_self _ (by norm_num)
  have he := (Real.exp_le_exp.mpr hhi).trans_eq exp_rank
  apply signs_of_diameter h.nonneg he
  · intro i j hi hij
    exact from_local (g := g) (F := Reserve.coarse) (fun x => by unfold Reserve.coarse; positivity)
      (fun _ _ h₁ h₂ => (decay h₁ h₂).1) shifted hlo i hi
      (fun r t hr => h.coarse r t (hi.trans (Nat.cast_le.mpr hr))) j hij
  · intro e _ he' j hj
    let F (x : ℝ) := Reserve.fine x * Real.sqrt e
    have hn (x : ℝ) : 0 ≤ F x := by unfold F Reserve.fine; positivity
    have hd (x y : ℝ) (hx : 55/2 ≤ x) (hxy : x ≤ y) : F y ≤ F x * ratio x y := by
      unfold F
      rw [mul_right_comm (Reserve.fine x)]
      exact mul_le_mul_of_nonneg_right (decay hx hxy).2.1 (Real.sqrt_nonneg _)
    refine from_local (g := g) hn hd Reserve.x₀ (hlo.trans hhi) Q exp_rank.le ?_ j hj
    intro r t hr hrt ht
    refine (h.fine r t hr hrt ht).trans (add_le_add ?_ le_rfl)
    unfold F
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (he' _ (restart hr)))
        (by unfold Reserve.fine; positivity)) (by norm_num)

/-- A shrinking diameter, with the full step loss retained. Replacing
it by a fixed numerical error here would not prove convergence. -/
theorem nc113_rate {g : ℕ → ℝ} (h : LocalEstimates g) {r : ℕ}
    (hr : Real.exp shifted ≤ (r:ℝ)) (j : ℕ) (hj : r ≤ j) :
    |g j - g r| ≤ (Reserve.coarse shifted + 50 * stepLoss shifted) *
        (Real.exp shifted / (r:ℝ)) := by
  let A (x : ℝ) := Reserve.coarse x + 50 * stepLoss x
  have hn (x : ℝ) : 0 ≤ A x := by unfold A Reserve.coarse stepLoss; positivity
  have hx : 55/2 ≤ shifted := by unfold shifted; linarith only [Reserve.x₀_bounds.1]
  have hd {x y : ℝ} (hx' : shifted ≤ x) (hxy : x ≤ y) : A y ≤ A x * ratio x y := by
    obtain ⟨hc,_,hl⟩ := decay (hx.trans hx') hxy
    unfold A
    linarith only [hc,hl]
  have hs (i : ℕ) (hi : r ≤ i) : shifted ≤ Real.log i :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le
      (hr.trans (Nat.cast_le.mpr hi)))).mpr (hr.trans (Nat.cast_le.mpr hi))
  have hr' := large_rank (hx.trans (hs r le_rfl))
  have hstep (i : ℕ) (hi : r ≤ i) :
      A (Real.log (101*i/100 : ℕ)) ≤ 49/50 * A (Real.log i) := by
    have hi₀ := (Real.exp_pos _).trans_le (hr.trans (Nat.cast_le.mpr hi))
    have hlog := Real.log_le_log hi₀ (Nat.cast_le.mpr (show i ≤ 101*i/100 by omega))
    rw [mul_comm (49/50:ℝ)]
    exact (hd (hs i hi) hlog).trans (mul_le_mul_of_nonneg_left (ratio_step (hr'.trans hi)) (hn _))
  have he (i k : ℕ) (hi : r ≤ i) (hik : i ≤ k) (hk : 100*k ≤ 101*i) :
      |g k - g i| ≤ A (Real.log i) / 50 := by
    unfold A
    linarith only [h.coarse i k (hr.trans (Nat.cast_le.mpr hi)) hik hk]
  refine (local_sum (F := fun i => A (Real.log i)) hr' hstep he j hj).trans ?_
  refine (hd le_rfl (hs r le_rfl)).trans (mul_le_mul_of_nonneg_left ?_ (hn shifted))
  have hr₀ := (Real.exp_pos _).trans_le hr
  refine le_trans (b := Real.exp (shifted - Real.log r)) ?_ ?_
  · unfold ratio
    exact Real.exp_le_exp.mpr (by linarith only [hs r le_rfl])
  · rw [Real.exp_sub,Real.exp_log hr₀]

/-- The two NC113 bounds at any starting scale x ≥ log Q. E can
be any upper bound for the masses from x-0.22 onward. -/
theorem nc113_pair {g : ℕ → ℝ} (h : LocalEstimates g) (x E : ℝ) (hx : Reserve.x₀ ≤ x)
    (hE : 0 ≤ E) (hub : ∀ i : ℕ, Real.exp (x-11/50) ≤ (i:ℝ) → g i ≤ E)
    (r : ℕ) (hr : Real.exp x ≤ (r:ℝ)) (j : ℕ) (hj : r ≤ j) :
    |g j-g r| ≤ min (Reserve.coarse x) (Reserve.fine x * Real.sqrt E) + 1/10^30 := by
  have hx' : 55/2 ≤ x := by linarith only [hx,Reserve.x₀_bounds.1]
  have hs : shifted ≤ x := by unfold shifted; linarith only [hx]
  have hQ : Q ≤ r := Nat.cast_le.mp (exp_rank.symm.le.trans ((Real.exp_le_exp.mpr hx).trans hr))
  apply sub_le_iff_le_add.mp
  refine le_min (sub_le_iff_le_add.mpr ?_) (sub_le_iff_le_add.mpr ?_)
  · exact from_local (g := g) (F := Reserve.coarse) (fun _ => by unfold Reserve.coarse; positivity)
      (fun _ _ h₁ h₂ => (decay h₁ h₂).1) x hx' r hr
      (fun i k hi => h.coarse i k (((Real.exp_le_exp.mpr hs).trans hr).trans
        (Nat.cast_le.mpr hi))) j hj
  · have hn (z : ℝ) : 0 ≤ Reserve.fine z * Real.sqrt E := by unfold Reserve.fine; positivity
    refine from_local (g := g) (F := fun z => Reserve.fine z * Real.sqrt E) hn
      (fun u v h₁ h₂ => ?_) x hx' r hr ?_ j hj
    · rw [mul_right_comm (Reserve.fine u)]
      exact mul_le_mul_of_nonneg_right (decay h₁ h₂).2.1 (Real.sqrt_nonneg _)
    · intro i k hi hik hk
      have hh := hub _ (restart_at (hQ.trans hi) (hr.trans (Nat.cast_le.mpr hi)))
      refine (h.fine i k (hQ.trans hi) hik hk).trans (add_le_add ?_ le_rfl)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh)
        (by unfold Reserve.fine; positivity)) (by norm_num)

end CollatzDeltaOne.Positive.Single
end
