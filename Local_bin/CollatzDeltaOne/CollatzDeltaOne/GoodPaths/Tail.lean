import CollatzDeltaOne.GoodPaths.Estimates
import CollatzDeltaOne.GoodPaths.Survival

/-! A one-sided comparison suffices. A large value of the restricted
mass persists on its entire residue class, uniformly in the new depth. -/
namespace CollatzDeltaOne.GoodPaths
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem rate_cost :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℕ, (l:ℝ)^9 * rate^l ≤ B := by
  obtain ⟨B,hB,h⟩ := CollatzUniformPrefixBound.geom_cost 9 rate_bounds.1 rate_bounds.2
  refine ⟨B,hB,fun l => le_trans ?_ (h l)⟩
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg rate_bounds.1.le l)
  exact pow_le_pow_left₀ (Nat.cast_nonneg l) (le_add_of_nonneg_right zero_le_one) 9

/-- Only the longer path needs a loss estimate. -/
private theorem two_cuts (m l y : ℕ) (h : 64*(l+(l+1)) ≤ m) :
    D (m+l+l) y - D (m+l+l+1) y ≤
       ((m:ℝ)+l+1)^2 * avg (l+1) (jump l) +
       ((m:ℝ)+1)^2 * avg (l+(l+1)) (loss l (l+(l+1))) := by
  have ha := below_cut (m+l) l y
  have hb := above_cut m l (l+1) y
  rw [← Nat.add_assoc (m+l) l 1] at hb
  have hc := (abs_le.mp (cut_jump (m+l) l y)).1
  have hs : 64*(l+1) ≤ m+l :=
    (Nat.mul_le_mul_left 64 (Nat.le_add_left _ _)).trans (h.trans (Nat.le_add_right _ _))
  have hd := smooth (t := m+l) (q := l+1) hs
    (jump l) (per_jump l) (fun n _ => abs_nonneg _) y
  rw [Nat.cast_add] at hd
  have he := smooth h _ (per_loss l (l+(l+1))) (fun n _ => loss_nonneg _ _ n) y
  linarith only [ha,hb,hc,hd,he]

private theorem clear_scale {x z u v l a b : ℝ}
    (hx : 1 ≤ x) (hz : 1 ≤ z) (hl : 1 ≤ l)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hux : u ≤ x) (hvx : v ≤ x)
    (hxz : x ≤ z) (hzl : z ≤ 325*l) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (u^2 * a + v^2 * b) * (x*z) ≤ 325^4 * (l^9*a + l^9*b) := by
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have h4 : z^4 ≤ (325:ℝ)^4*l^9 := by
    refine le_trans (pow_le_pow_left₀ hz0 hzl 4) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 4 ≤ 9)) (by positivity)
  calc
    _ ≤ (z^2*a + z^2*b)*(z*z) := by
      exact mul_le_mul (add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu (hux.trans hxz) 2) ha)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv (hvx.trans hxz) 2) hb))
        (mul_le_mul_of_nonneg_right hxz hz0) (by positivity) (by positivity)
    _ = z^4*(a+b) := by ring
    _ ≤ 325^4*l^9*(a+b) := mul_le_mul_of_nonneg_right h4 (add_nonneg ha hb)
    _ = _ := by rw [← mul_add, mul_assoc]

private theorem avg_nn {f : ℕ → ℝ} (q : ℕ) (hf : ∀ n : ℕ, 0 ≤ f n) :
    0 ≤ avg q f :=
  div_nonneg (sum_nonneg fun n _ => hf n) (by positivity : 0 ≤ (3:ℝ)^q)

/-- Keep the coefficient abstract during denominator clearing. -/
private theorem split_cost (E t : ℝ) (ht : 0 ≤ t) :
    E / ((t+1)*(t+2)) = E / (t+1) - E / (t+2) := by
  field_simp <;> ring

/-- At the largest admissible cut, t+2 ≤ 325*l even for l=1.
The second inequality gives exactly the hypothesis used by two_cuts. -/
private theorem cut_bounds (t : ℕ) (ht : 256 ≤ t) :
    let l := (t-64)/130
    let m := t-l-l
    1 ≤ l ∧ 64*(l+(l+1)) ≤ m ∧ m+l+l = t ∧ t+2 ≤ 325*l := by
  dsimp only
  omega

theorem one_sided : ∃ E : ℝ, 0 ≤ E ∧ ∀ t : ℕ, 256 ≤ t → ∀ y : ℕ,
    D t y - D (t+1) y ≤ E / ((t:ℝ)+1) - E / ((t:ℝ)+2) := by
  obtain ⟨C,hC,hj⟩ := jump_decay
  obtain ⟨B,hB,hr⟩ := rate_cost
  refine ⟨325^4*(C+B),by positivity,?_⟩
  intro t ht y
  let l := (t-64)/130
  let m := t-l-l
  have cuts : 1 ≤ l ∧ 64*(l+(l+1)) ≤ m ∧ m+l+l = t ∧ t+2 ≤ 325*l :=
    cut_bounds t ht
  obtain ⟨hl,hm,he,hzNat⟩ := cuts
  have h := two_cuts m l y hm
  rw [he] at h
  refine h.trans ?_
  let a := avg (l+1) (jump l)
  let b := avg (l+(l+1)) (loss l (l+(l+1)))
  have ha : 0 ≤ a := avg_nn (f := jump l) _ (fun n => abs_nonneg _)
  have hb : 0 ≤ b := avg_nn _ (loss_nonneg _ _)
  have ht' : (m:ℝ)+l+l = t := by exact_mod_cast he
  have hrl : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hz : (t:ℝ)+2 ≤ 325*(l:ℝ) := by
    exact_mod_cast hzNat
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have ht0 : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
  have hxt : (1:ℝ) ≤ (t:ℝ)+1 := le_add_of_nonneg_left ht0
  have hxz : (t:ℝ)+1 ≤ (t:ℝ)+2 :=
    add_le_add (le_refl (t:ℝ)) (by norm_num : (1:ℝ) ≤ 2)
  have hmt : (m:ℝ)+l ≤ (t:ℝ) := by
    rw [← ht']
    exact le_add_of_nonneg_right (Nat.cast_nonneg l)
  have hmt' : (m:ℝ) ≤ (t:ℝ) := le_trans
    (le_add_of_nonneg_right (Nat.cast_nonneg l)) hmt
  have hs := clear_scale (x := (t:ℝ)+1) (z := (t:ℝ)+2)
    (u := (m:ℝ)+l+1) (v := (m:ℝ)+1) hxt (hxt.trans hxz) hrl
    (by positivity) (by positivity) (add_le_add hmt le_rfl)
    (add_le_add hmt' le_rfl) hxz hz ha hb
  have hs' : (l:ℝ)^9 * b ≤ B :=
    (mul_le_mul_of_nonneg_left (mean_loss (l := l) (t := l+(l+1)) (Nat.le_add_right _ _))
      (by positivity : 0 ≤ (l:ℝ)^9)).trans (hr l)
  have hi := hs.trans (mul_le_mul_of_nonneg_left (add_le_add (hj l hl) hs')
    (by positivity : (0:ℝ) ≤ 325^4))
  exact le_trans ((le_div_iff₀ (by positivity : 0 < ((t:ℝ)+1)*((t:ℝ)+2))).mpr hi)
    (le_of_eq (split_cost _ _ ht0))

private theorem average_witness (t : ℕ) :
    ∃ a : ℕ, 0 < a ∧ 1/7 ≤ D t a := by
  by_contra! h
  have hp : (0:ℕ) < 3^t := by positivity
  have hn : (Icc 1 (3^t:ℕ)).Nonempty :=
    ⟨1,mem_Icc.mpr ⟨le_rfl,hp⟩⟩
  have hs : (∑ a ∈ Icc 1 (3^t), D t a) < (∑ _a ∈ Icc 1 (3^t:ℕ), (1:ℝ)/7) :=
    sum_lt_sum_of_nonempty hn (fun a ha => h a (mem_Icc.mp ha).1)
  have ht : 1/7 ≤ avg t (D t) := mean_good t
  unfold avg at ht
  rw [le_div_iff₀ (by positivity : 0 < (3:ℝ)^t), mul_comm] at ht
  have hcard : (Icc 1 (3^t:ℕ)).card = 3^t := by
    simp [Nat.card_Icc]
  apply not_lt_of_ge ht
  simpa only [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using hs

theorem Per.residue {q : ℕ} {f : ℕ → ℝ} (h : Per q f)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (he : n % (3^q) = m % (3^q)) :
    f n = f m := by
  have heq : n + m / 3^q * 3^q = m + n / 3^q * 3^q := by
    have h1 := Nat.mod_add_div n (3^q)
    have h2 := Nat.mod_add_div m (3^q)
    rw [Nat.mul_comm (m / 3^q), Nat.mul_comm (n / 3^q)]
    rw [he] at h1
    calc
      _ = (m % 3^q + 3^q * (n / 3^q)) + 3^q * (m / 3^q) :=
        congrArg (fun z => z + 3^q * (m / 3^q)) h1.symm
      _ = (m % 3^q + 3^q * (m / 3^q)) + 3^q * (n / 3^q) := Nat.add_right_comm _ _ _
      _ = _ := congrArg (fun z => z + 3^q * (n / 3^q)) h2
  exact (h.mul_shift n (m / 3^q) hn).symm.trans
    ((congrArg f heq).trans (h.mul_shift m (n / 3^q) hm))

theorem common_cell :
    ∃ t a : ℕ, 0 < a ∧ ∀ y : ℕ, 0 < y → y % (3^t) = a % (3^t) →
      ∀ u : ℕ, t ≤ u → 1/14 ≤ D u y := by
  obtain ⟨E,hE,h⟩ := one_sided
  obtain ⟨N,hN⟩ := exists_nat_ge (14*E)
  let t := N+256
  have ht : 256 ≤ t := Nat.le_add_left _ _
  obtain ⟨a,ha,ha'⟩ := average_witness t
  refine ⟨t,a,ha,?_⟩
  intro y hy hr u hu
  have hey := (per_D (per_loss 0 t)).residue hy ha hr
  have hsmall : E / ((t:ℝ)+1) ≤ 1/14 := by
    rw [div_le_iff₀ (by positivity)]
    dsimp [t]
    push_cast
    linarith
  have lo : 1/14 + E / ((u:ℝ)+1) ≤ D u y := by
    induction u,hu using Nat.le_induction with
    | base => linarith only [hey,ha',hsmall]
    | succ u hu ih =>
      have hstep := h u (ht.trans hu) y
      rw [Nat.cast_succ, show (u:ℝ)+1+1 = (u:ℝ)+2 by ring]
      linarith only [hstep,ih]
  have hden : 0 ≤ (u:ℝ) + 1 := add_nonneg (Nat.cast_nonneg u) zero_le_one
  have hrem : 0 ≤ E / ((u:ℝ)+1) := div_nonneg hE hden
  exact le_trans (le_add_of_nonneg_right hrem) lo

end
end CollatzDeltaOne.GoodPaths
