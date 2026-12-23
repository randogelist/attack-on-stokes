import FRONTIER10B.Spine.C10

/-! A deliberately simple uniform mesh. Both numerators are bounded in
advance, so the search has a finite domain. The simultaneous rounding
uses the spare 1/12 left by the strict-block construction. -/
set_option autoImplicit false
namespace FRONTIER10B.C10
open URHConditional URHConditional.Registry URHConditional.StageOne Finset

variable {c : Code} {n : ℕ}

def cap (c : Code) (n : ℕ) : ℕ := ⌈|sample c n 0|⌉₊ + 2
def mesh (c : Code) (n : ℕ) : ℕ := 12 * (cap c n + 1) * n^7

def decode (D : ℕ) (u v : Fin n → ℕ) : Atoms n :=
  ⟨fun j => (u j : ℚ) / D, fun j => (v j : ℚ) / D⟩

def FiniteFit (c : Code) (n : ℕ) : Prop :=
  ∃ (u : Fin n → Fin (mesh c n + 1))
    (v : Fin n → Fin (cap c n * mesh c n + 1)),
    check c n 2 (decode (mesh c n) (fun j => (u j).val) (fun j => (v j).val)) = true

theorem finite_sound (h : FiniteFit c n) : Fit c n := by
  obtain ⟨u,v,h⟩ := h
  let p := decode (mesh c n) (fun j => (u j).val) (fun j => (v j).val)
  exact ⟨n, le_rfl, p, (check_iff c n 2 p).mp h⟩

private theorem floor_bounds (D : ℕ) (hD : 0 < D) (z : ℚ) (hz : 0 ≤ z) :
    let a := (⌊z*D⌋₊ : ℚ) / D
    0 ≤ a ∧ a ≤ z ∧ z - a ≤ 1 / D := by
  change 0 ≤ (⌊z*D⌋₊ : ℚ) / D ∧ (⌊z*D⌋₊ : ℚ) / D ≤ z ∧
    z - (⌊z*D⌋₊ : ℚ) / D ≤ 1 / D
  have hp : (0 : ℚ) < D := by exact_mod_cast hD
  have hl := Nat.floor_le (mul_nonneg hz hp.le)
  refine ⟨by positivity, (div_le_iff₀ hp).mpr hl, ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp, add_comm]
  exact (Nat.lt_floor_add_one (z * D)).le

private theorem weight_cap {p : Atoms n} (hp : Accept c n (23/12) p) (j : Fin n) :
    p.wt j ≤ (cap c n : ℚ) := by
  have h0 := hp.1
  have h1 : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : |sample c n 0 - model p 0| ≤ 23 / 12 / (n : ℚ)^3 := hp.2.2 ⟨0,h0⟩
  have hu : 23 / 12 / (n : ℚ)^3 ≤ 2 := by
    have hc : (1 : ℚ) ≤ (n : ℚ)^3 := one_le_pow₀ h1
    rw [div_le_iff₀ (by positivity : 0 < (n : ℚ)^3)]
    linarith
  have ha := (abs_le.mp (he.trans hu)).1
  rw [model_zero] at ha
  have ht := Finset.single_le_sum (f := p.wt) (fun l _ => (hp.2.1 l).2.2) (mem_univ j)
  unfold cap
  push_cast
  linarith only [ha, ht, le_abs_self (sample c n 0), Nat.le_ceil |sample c n 0|]

private theorem mesh_error (i : Fin n) {t s w v e K : ℚ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t-s ≤ e)
    (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w-v ≤ e) (hk : w ≤ K) :
    |w * κ t i.val - v * κ s i.val| ≤ (K+1) * (n : ℚ)^3 * e := by
  have he : 0 ≤ e := (sub_nonneg.mpr hst).trans ht
  have hin : i.val + 1 ≤ n := i.isLt
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hx := one_le_x i.val
  have hx0 : 0 ≤ x i.val := zero_le_one.trans hx
  have hi : x i.val ≤ (n : ℚ) := by
    have hi' : (i.val : ℚ) + 1 ≤ n := by exact_mod_cast hin
    unfold x
    linarith only [hi', Nat.cast_nonneg (α := ℚ) i.val]
  have hc : 0 ≤ x i.val ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hx)
  have hd (z : ℚ) (hz : 0 ≤ z) : 1 ≤ den z i.val :=
    le_add_of_nonneg_right (mul_nonneg hc hz)
  have ht0 := hs.trans hst
  have hds := hd s hs
  have hdt := hd t ht0
  have hn3 : (n : ℚ) ≤ (n : ℚ)^3 := by
    simpa using (pow_le_pow_right₀ hn (show 1 ≤ 3 by decide))
  have hkappa : 0 ≤ κ t i.val := div_nonneg hx0 (den_pos ht0 i.val).le
  have hkappa' : κ t i.val ≤ (n : ℚ)^3 := by
    exact (div_le_self hx0 hdt).trans (hi.trans hn3)
  have hdiff : |κ s i.val - κ t i.val| ≤ (n : ℚ)^3 * e := by
    have hden : 1 ≤ den s i.val * den t i.val := one_le_mul_of_one_le_of_one_le hds hdt
    have heq : κ s i.val - κ t i.val =
        (x i.val * (x i.val ^ 2 - 1)) * (t-s) / (den s i.val * den t i.val) := by
      have h₁ := den_pos hs i.val
      have h₂ := den_pos ht0 i.val
      unfold κ
      field_simp <;> unfold den <;> ring
    have hst' := sub_nonneg.mpr hst
    have hnum : x i.val * (x i.val ^ 2 - 1) ≤ (n : ℚ)^3 := by
      have h3 := pow_le_pow_left₀ hx0 hi 3
      linarith only [h3, hx0]
    have hpoly := mul_nonneg (mul_nonneg hx0 hc) hst'
    have hd0 : 0 ≤ den s i.val * den t i.val := zero_le_one.trans hden
    rw [heq, abs_of_nonneg (div_nonneg hpoly hd0)]
    exact (div_le_self hpoly hden).trans
      (mul_le_mul hnum ht hst' (by positivity))
  rw [show w * κ t i.val - v * κ s i.val =
        (w-v) * κ t i.val - v * (κ s i.val - κ t i.val) by ring]
  have triangle (a b : ℚ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  refine (triangle _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hvw),
    abs_of_nonneg hkappa, abs_of_nonneg hv]
  have h₁ := mul_le_mul hw hkappa' hkappa he
  have h₂ := mul_le_mul (hvw.trans hk) hdiff (abs_nonneg _) (hv.trans (hvw.trans hk))
  linarith only [h₁,h₂]

/-- Bounded integer data at a fixed size. The count cap is built into
the type, with repetitions and zero weights permitted. -/
theorem finite_of_slack {p : Atoms n} (hp : Accept c n (23/12) p) : FiniteFit c n := by
  let D := mesh c n
  have hn := hp.1
  have hD : 0 < D := by unfold D mesh; positivity
  have hu (j : Fin n) : ⌊p.node j * D⌋₊ ≤ D :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) (hp.2.1 j).2.1)
  have hv (j : Fin n) : ⌊p.wt j * D⌋₊ ≤ cap c n * D := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (weight_cap hp j) (by positivity)
  let u : Fin n → Fin (D+1) :=
    fun j => ⟨⌊p.node j * D⌋₊, Nat.lt_succ_of_le (hu j)⟩
  let v : Fin n → Fin (cap c n * D+1) :=
    fun j => ⟨⌊p.wt j * D⌋₊, Nat.lt_succ_of_le (hv j)⟩
  let q := decode D (fun j => (u j).val) (fun j => (v j).val)
  have hb (j : Fin n) : 0 ≤ q.node j ∧ q.node j ≤ p.node j ∧
      p.node j - q.node j ≤ 1 / D := floor_bounds D hD _ (hp.2.1 j).1
  have hw (j : Fin n) : 0 ≤ q.wt j ∧ q.wt j ≤ p.wt j ∧
      p.wt j - q.wt j ≤ 1 / D := floor_bounds D hD _ (hp.2.1 j).2.2
  refine ⟨u,v,(check_iff c n 2 q).mpr ⟨hn, ?_, ?_⟩⟩
  · intro j
    exact ⟨(hb j).1, (hb j).2.1.trans (hp.2.1 j).2.1, (hw j).1⟩
  intro i
  have he : |model p i.val - model q i.val| ≤ 1/12 / (n : ℚ)^3 := by
    unfold model
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, ((cap c n : ℚ)+1) * (n : ℚ)^3 * (1 / (D : ℚ)) := by
        exact Finset.sum_le_sum fun j _ => mesh_error i (hb j).1 (hb j).2.1 (hb j).2.2
          (hw j).1 (hw j).2.1 (hw j).2.2 (weight_cap hp j)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold D mesh
        push_cast
        field_simp <;> ring
  exact (abs_sub_le _ (model p i.val) _).trans
    ((add_le_add (hp.2.2 i) he).trans (le_of_eq (by ring)))

theorem cofinal_iff_finite (u : Row) (hs : Size u) :
    Cofinal u ↔ ∀ n, u.cutoff ≤ n → FiniteFit u.code n := by
  constructor
  · intro h n hn
    obtain ⟨p,hp⟩ := slack_of_cofinal u hs h hn
    exact finite_of_slack hp
  · intro h
    exact (cofinal_iff_all_fits u hs).mpr fun n hn => finite_sound (h n hn)

def dictionary (c : Code) (n : ℕ) : Finset ℚ :=
  (range (mesh c n + 1)).image (fun a : ℕ => (a : ℚ) / mesh c n)

/-- A dual witness on this whole dictionary excludes cofinality. -/
theorem not_cofinal_of_separator (u : Row) (hs : Size u) (hn : u.cutoff ≤ n)
    (y : Fin n → ℚ) (hy : Separates u.code n 2 (dictionary u.code n) y) : ¬ Cofinal u := by
  intro h
  obtain ⟨v,w,hvw⟩ := (cofinal_iff_finite u hs).mp h n hn
  let p := decode (mesh u.code n) (fun j => (v j).val) (fun j => (w j).val)
  refine dual_no_accept hy p ?_ ((check_iff u.code n 2 p).mp hvw)
  intro j
  exact Finset.mem_image.mpr ⟨(v j).val, Finset.mem_range.mpr (v j).isLt, rfl⟩

end FRONTIER10B.C10
