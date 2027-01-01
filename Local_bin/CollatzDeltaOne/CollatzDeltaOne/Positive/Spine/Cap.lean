import CollatzDeltaOne.Positive.Spine.Cuts

/-! A good prefix has bounded affine translation. For each odd count
and each residue of the endpoint, its offsets are separated by a
full power of three. -/
noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem good_bound {p : ℕ} {w : Word p} (hw : Good w) : 5*wt w ≤ 3*p+15 := by
  cases p with
  | zero => simp [wt]
  | succ p => exact hw.2

private theorem scale3 {a p : ℕ} (h : 8*a ≤ 5*p) : (3:ℕ)^a ≤ 2^p := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (5:ℕ) ≠ 0)).mp
  calc
    _ = ((3:ℕ)^5)^a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2^8)^a := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm p 5]
      exact Nat.pow_le_pow_right (by decide) h

private theorem offset_step (p a b : ℕ) :
    2 * (p*a*b) + (a*b)*2 = (p+1)*a*(b*2) := by
  rw [Nat.add_mul p 1 a, Nat.one_mul, Nat.add_mul (p*a) a, Nat.mul_comm 2 (p*a*b),
    Nat.mul_assoc (p*a) b 2, Nat.mul_assoc a b 2]

theorem good_offset {p : ℕ} {w : Word p} (hw : Good w) :
    offset w ≤ (p*3^3)*2^p := by
  induction p with
  | zero => simp [offset]
  | succ p ih =>
    have hv : Good (Fin.tail w) := hw.1
    have hh := good_bound hv
    have hs : (3:ℕ)^wt (Fin.tail w) ≤ 3^3 * 2^p := by
      refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 3)
        (show wt (Fin.tail w) ≤ 3 + (wt (Fin.tail w)-3) by omega)) ?_
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (scale3 (by omega))
    have hb : (w 0).toNat ≤ 1 := by cases w 0 <;> decide
    rw [offset, pow_succ (2:ℕ) p]
    refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (ih hv)) (Nat.mul_le_mul hs hb)) ?_
    calc
      _ ≤ 2 * (p * 3^3 * 2^p) + (3^3 * 2^p) * 2 :=
        Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (by decide : 1 ≤ 2))
      _ = _ := offset_step p (3^3) (2^p)

/-- The good-word barrier saves at least one binary digit every 25
steps. The unused allowance absorbs the next summand even when the
quotient by 25 changes. -/
private def unitCost (p : ℕ) : ℕ := 3^3 * 2^(p-p/25)

private def slack (p : ℕ) : ℕ := (50 - p%25) * unitCost p

private theorem slack_step (p : ℕ) :
    unitCost p + slack (p+1) ≤ 2 * slack p := by
  unfold slack
  by_cases h : p%25 = 24
  · have he : unitCost (p+1) = unitCost p := by
      unfold unitCost
      rw [show p+1-(p+1)/25 = p-p/25 by omega]
    rw [he, h, show (p+1)%25 = 0 by omega]
    omega
  · have he : unitCost (p+1) = unitCost p * 2 := by
      unfold unitCost
      rw [show p+1-(p+1)/25 = (p-p/25)+1 by omega, pow_succ (2:ℕ) (p-p/25), Nat.mul_assoc]
    rw [he, Nat.mul_comm (unitCost p) 2, ← Nat.mul_assoc, ← Nat.mul_assoc 2 (50-p%25),
      Nat.add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem good_slack {p : ℕ} {w : Word p} (hw : Good w) :
    offset w + slack p ≤ (50*3^3)*2^p := by
  induction p with
  | zero => simp [offset, slack, unitCost]
  | succ p ih =>
    have hv : Good (Fin.tail w) := hw.1
    have hh := good_bound hv
    have hs : (3:ℕ)^wt (Fin.tail w) ≤ unitCost p := by
      refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 3)
        (show wt (Fin.tail w) ≤ 3 + (wt (Fin.tail w)-3) by omega)) ?_
      unfold unitCost
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (scale3 (by omega))
    have hb : (w 0).toNat ≤ 1 := by cases w 0 <;> decide
    have ho := Nat.mul_le_mul hs hb
    rw [Nat.mul_one] at ho
    have hi := ih hv
    have hr := slack_step p
    rw [offset, pow_succ (2:ℕ) p, ← Nat.mul_assoc]
    omega

theorem good_offset_bounded {p : ℕ} {w : Word p} (hw : Good w) :
    offset w ≤ (min p 50 * 3^3)*2^p := by
  rcases le_total p 50 with h | h
  · rw [min_eq_left h]
    exact good_offset hw
  · rw [min_eq_right h]
    exact (Nat.le_add_right _ _).trans (good_slack hw)

def point {p : ℕ} (y : ℕ) (w : Word p) : ℕ :=
  (2^p*y - offset w) / 3^wt w

def starts (p y : ℕ) := (good p).filter (Legal y)

theorem start_good {p y : ℕ} {w : Word p} (hw : w ∈ starts p y) : Good w :=
  (mem_filter.mp (mem_filter.mp hw).1).2

theorem point_eq {p y : ℕ} (hy : p*3^40 ≤ y) {w : Word p} (hw : w ∈ starts p y) :
    2^p*y = offset w + 3^wt w * point y w := by
  have hy : p*3^3 ≤ y := (Nat.mul_le_mul_left p (by decide : 3^3 ≤ 3^40)).trans hy
  have hle : offset w ≤ 2^p*y :=
    (good_offset (start_good hw)).trans ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hy))
  have hm : 2^p*y ≡ offset w [MOD 3^wt w] := (mem_filter.mp hw).2
  have hd : 3^wt w ∣ 2^p*y-offset w := (Nat.modEq_iff_dvd' hle).mp hm.symm
  rw [point, Nat.mul_div_cancel' hd, Nat.add_sub_of_le hle]

def cap (p : ℕ) : ℝ := ((p:ℝ)+1) * (((min p 50 : ℕ):ℝ)*3^3+1)

def Fits (p b : ℕ) : Prop := 40000 ≤ p ∧ 45*b ≤ p

private theorem pack {p y b : ℕ} (hb : Fits p b) (hy : p*3^40 ≤ y)
    (i v : ℕ) (S : Finset (Word p)) (hs : S ⊆ starts p y)
    (hi : ∀ w ∈ S, wt w = i) (hv : ∀ w ∈ S, point y w % 3^b = v) :
    (S.card:ℝ) * ((3:ℝ)^i / 2^p) ≤ (((min p 50 : ℕ):ℝ)*3^3+1)/3^b := by
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · rw [h, card_empty, Nat.cast_zero, zero_mul]
    positivity
  let D := 3^(i+b)
  have hp : D ≤ 2^p := by
    have hl := good_bound (start_good (hs hw))
    rw [hi w hw] at hl
    obtain ⟨hp,hb⟩ := hb
    exact scale3 (by omega)
  let f (z : Word p) := offset z / D
  have inj : Set.InjOn f (↑S : Set (Word p)) := by
    intro u hu v' hv' he
    have hm : point y u ≡ point y v' [MOD 3^b] := (hv u hu).trans (hv v' hv').symm
    have hx : 3^i*point y u ≡ 3^i*point y v' [MOD D] := by
      dsimp [D]
      rw [pow_add]
      exact hm.mul_left' _
    have ha := point_eq hy (hs hu)
    have hc := point_eq hy (hs hv')
    rw [hi u hu] at ha
    rw [hi v' hv'] at hc
    have hz : offset u ≡ offset v' [MOD D] := by
      apply Nat.ModEq.add_right_cancel hx
      rw [← ha, ← hc]
    apply offset_injective u v' ((hi u hu).trans (hi v' hv').symm)
    change offset u / D = offset v' / D at he
    change offset u % D = offset v' % D at hz
    calc
      _ = offset u % D + D * (offset u / D) := (Nat.mod_add_div _ _).symm
      _ = offset v' % D + D * (offset v' / D) := by rw [he,hz]
      _ = _ := Nat.mod_add_div _ _
  let M := min p 50 * 3^3 * 2^p
  have hsub : S.image f ⊆ range (M / D + 1) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (good_offset_bounded (start_good (hs hu)))))
  have hcard := card_le_card hsub
  rw [card_image_of_injOn inj, card_range] at hcard
  have hn : S.card * (3^i * 3^b) ≤ (min p 50 * 3^3+1)*2^p := by
    rw [← pow_add, Nat.add_mul, one_mul]
    refine (Nat.mul_le_mul_right D hcard).trans ?_
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self M D) hp
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact_mod_cast hn

private theorem group_by {α : Type} (S : Finset α) (F : α → ℝ) (g : α → ℕ)
    (n : ℕ) (hg : ∀ w ∈ S, g w < n) :
    (∑ w ∈ S, F w) = ∑ i ∈ range n, ∑ w ∈ S.filter (fun w => g w = i), F w := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  simp [hg w hw]

theorem cap_sum {p y b : ℕ} (hb : Fits p b) (hy : p*3^40 ≤ y)
    (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) (hm : ∀ z, f (z % 3^b) = f z) :
    (∑ w ∈ starts p y, (3:ℝ)^wt w / 2^p * f (point y w)) ≤
      cap p / 3^b * ∑ v ∈ range (3^b), f v := by
  let S := starts p y
  let F (w : Word p) := (3:ℝ)^wt w / 2^p * f (point y w)
  let T (i v : ℕ) := (S.filter fun w => wt w = i).filter fun w => point y w % 3^b = v
  have he : (∑ w ∈ S, F w) =
      ∑ i ∈ range (p+1), ∑ v ∈ range (3^b), ∑ w ∈ T i v, F w := by
    rw [group_by S F wt (p+1) (fun w _ => Nat.lt_succ_of_le (wt_le w))]
    refine sum_congr rfl fun i _ => ?_
    exact group_by _ F (fun w => point y w % 3^b) (3^b) (fun w _ => Nat.mod_lt _ (by positivity))
  change (∑ w ∈ S, F w) ≤ _
  rw [he]
  let a := (((min p 50 : ℕ):ℝ)*3^3+1)/3^b
  calc
    _ ≤ ∑ _i ∈ range (p+1), ∑ v ∈ range (3^b), a * f v := by
      refine sum_le_sum fun i _ => sum_le_sum fun v _ => ?_
      have hs (w) (hw : w ∈ T i v) := mem_filter.mp (mem_filter.mp hw).1
      have hv (w) (hw : w ∈ T i v) := (mem_filter.mp hw).2
      have hn := pack hb hy i v (T i v) (fun w h => (hs w h).1) (fun w h => (hs w h).2) hv
      calc
        _ = ∑ _w ∈ T i v, ((3:ℝ)^i / 2^p) * f v := by
          refine sum_congr rfl fun w hw => ?_
          unfold F
          rw [(hs w hw).2, ← hm (point y w), hv w hw]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hn (hf _)
    _ = _ := by
      rw [← mul_sum, sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
      unfold a cap
      rw [← mul_assoc, ← mul_div_assoc]

private theorem legal_join {m y : ℕ} (hy : m*3^40 ≤ y)
    {w : Word m} (hw : w ∈ good m) (d j x : ℕ) :
    (2^(d+m)*y ≡ 2^d*offset w+3^wt w*x [MOD 3^(j+wt w)]) ↔
      Legal y w ∧ 2^d*point y w ≡ x [MOD 3^j] := by
  rw [pow_add (2:ℕ) d m, Nat.mul_assoc (2^d) (2^m) y,
    Nat.add_comm j (wt w), pow_add (3:ℕ) (wt w) j]
  have hl : (2^d*(2^m*y) ≡ 2^d*offset w+3^wt w*x [MOD 3^wt w * 3^j]) →
      Legal y w := by
    intro h
    have hh := h.of_dvd (dvd_mul_right (3^wt w) (3^j))
    have hz : 3^wt w*x ≡ 0 [MOD 3^wt w] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have ht := hh.trans (hz.add_left (2^d*offset w))
    rw [Nat.add_zero] at ht
    have hc : Nat.Coprime (3^wt w) (2^d) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one ht
  by_cases h : Legal y w
  · have he := point_eq hy (show w ∈ starts m y from mem_filter.mpr ⟨hw,h⟩)
    rw [he, Nat.mul_add, Nat.mul_left_comm (2^d) (3^wt w), and_iff_right h]
    constructor
    · intro hm
      have hx := Nat.ModEq.add_left_cancel' (2^d*offset w) hm
      exact Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^wt w ≠ 0) hx
    · intro hm
      exact (hm.mul_left' _).add_left _
  · exact iff_of_false (fun he => h (hl he)) (fun he => h he.1)

private theorem cut_term (m d y j x : ℕ) (hy : m*3^40 ≤ y) {w : Word m} (hw : w ∈ good m) :
    probe (d+m) y (j+wt w) (2^d*offset w+3^wt w*x) =
      if Legal y w then (3:ℝ)^wt w / 2^m * probe d (point y w) j x else 0 := by
  unfold probe
  by_cases h : Legal y w
  · rw [if_pos h]
    by_cases hz : 2^d*point y w ≡ x [MOD 3^j]
    · rw [if_pos ((legal_join hy hw d j x).mpr ⟨h,hz⟩), if_pos hz,
        pow_add (3:ℝ) j (wt w), pow_add (2:ℝ) d m,
        mul_comm ((3:ℝ)^wt w / 2^m) ((3:ℝ)^j / 2^d), div_mul_div_comm]
    · rw [if_neg (fun e => hz ((legal_join hy hw d j x).mp e).2), if_neg hz, mul_zero]
  · rw [if_neg h, if_neg (fun e => h ((legal_join hy hw d j x).mp e).1)]

theorem cut_eq (m d y : ℕ) (hy : m*3^40 ≤ y) :
    cut m d y = ∑ w ∈ starts m y, (3:ℝ)^wt w / 2^m *
      mass (univ : Finset (Word d)) (point y w) := by
  unfold cut readout starts
  rw [sum_filter]
  refine sum_congr rfl fun w hw => ?_
  unfold extend
  simp_rw [mass_as_probe]
  by_cases he : Legal y w
  · rw [if_pos he, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [cut_term _ _ _ _ _ hy hw, if_pos he]
  · rw [if_neg he]
    refine sum_eq_zero fun u _ => ?_
    rw [cut_term _ _ _ _ _ hy hw, if_neg he]

theorem fixed_word {p y b : ℕ} (hb : Fits p b) (hy : p*3^40 ≤ y)
    (j x : ℕ) (hj : j ≤ b) :
    (∑ w ∈ good p, probe (b+p) y (j+wt w) (2^b*offset w+3^wt w*x)) ≤ cap p / 2^b := by
  let f (z : ℕ) := probe b z j x
  have hm (z : ℕ) : f (z % 3^j) = f z := by
    have hr := (Nat.mod_modEq z (3^j)).mul_left (2^b)
    have he : (2^b*(z % 3^j) ≡ x [MOD 3^j]) ↔ 2^b*z ≡ x [MOD 3^j] :=
      ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
    simp only [f,probe,he]
  have hs : (∑ z ∈ range (3^j), f z) ≤ (3:ℝ)^j / 2^b := by
    let T := (range (3^j)).filter (fun z => 2^b*z ≡ x [MOD 3^j])
    have hc : T.card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      have ha := mem_filter.mp hu
      have hv' := mem_filter.mp hv
      have hcop : Nat.Coprime (3^j) (2^b) :=
        ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
      exact (Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one
        (ha.2.trans hv'.2.symm)).eq_of_lt_of_lt (mem_range.mp ha.1) (mem_range.mp hv'.1)
    unfold f probe
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (show (T.card : ℝ) ≤ 1 by exact_mod_cast hc)
  have hb' : Fits p j := ⟨hb.1, (Nat.mul_le_mul_left 45 hj).trans hb.2⟩
  have hh := cap_sum hb' hy f (fun z => probe_nn _ _ _ _) hm
  calc
    _ = ∑ w ∈ starts p y, (3:ℝ)^wt w / 2^p * f (point y w) := by
      unfold starts
      rw [sum_filter]
      exact sum_congr rfl fun w hw => cut_term _ _ _ _ _ hy hw
    _ ≤ _ := hh.trans ((mul_le_mul_of_nonneg_left hs (by unfold cap; positivity)).trans_eq
      (by rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity : (3:ℝ)^j ≠ 0)]))

end CollatzDeltaOne.Positive
end
