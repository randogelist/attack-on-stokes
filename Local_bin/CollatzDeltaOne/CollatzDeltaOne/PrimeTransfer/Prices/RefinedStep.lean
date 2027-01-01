import CollatzDeltaOne.PrimeTransfer.Prices.RefinedEnergy

/-! The free-step charge splits into a prefix mass and the ordinary cap.
Only the prefix mass will require averaging at closure. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private theorem linear_cap {a t : ℕ} (h : a ≤ t) :
    cap a ≤ ((3:ℝ)^3+1)*50*((t:ℝ)+1) := by
  have hp : ((min a 50 : ℕ):ℝ) ≤ 50 := by
    exact_mod_cast ((min_le_right a 50).trans (by decide : (50:ℕ) ≤ 50))
  have he : ((min a 50 : ℕ):ℝ)*3^3 + 1 ≤ ((3:ℝ)^3+1)*50 := by
    rw [add_mul, mul_comm ((3:ℝ)^3), one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hp (by positivity)) (by norm_num)
  unfold cap
  rw [mul_comm]
  exact mul_le_mul he (add_le_add (Nat.cast_le.mpr h) le_rfl) (by positivity) (by positivity)

private theorem scale (s : ℕ) {D x d c v E A : ℝ} (hD : 0 < D) (hd : D ≤ d) (hx : 0 < x)
    (ht : x ≤ 101*d) (hc : 0 ≤ c) (hv : v ≤ c*50*x) (he : 0 ≤ E)
    (h : d^(s+3) * E ≤ A) : v*E ≤ (c*50*101^3) * A / D^s / x^2 := by
  have hd0 : 0 < d := hD.trans_le hd
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ ≤ c*50*x*E*x^2*D^s := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv he) (by positivity))
      (by positivity)
    _ = c*50*E * x^3 * D^s := by ring
    _ ≤ c*50*E * (101*d)^3 * d^s :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ht 3) (by positivity))
        (pow_le_pow_left₀ hD.le hd s) (by positivity) (by positivity)
    _ = (c*50*101^3) * (d^(s+3) * E) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem cut_sizes {t d m p : ℕ} (ht : 50000 ≤ t)
    (hlo : d*100 ≤ t) (hm : m = t-d) (hp : p = m-d) :
    Fits m (d+1) ∧ Fits p (d+1+d) ∧ d+p = m ∧ m ≤ t ∧ p ≤ t := by
  have hmt : m ≤ t := hm.le.trans (Nat.sub_le _ _)
  have hpm : p ≤ m := hp.le.trans (Nat.sub_le _ _)
  have hfit : Fits p (d+1+d) := ⟨by omega, by omega⟩
  have hsmall : 45*(d+1) ≤ p :=
    (Nat.mul_le_mul_left 45 (Nat.le_add_right (d+1) d)).trans hfit.2
  have hdm : d ≤ m := by
    have hu : d+1 ≤ 45*(d+1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (d+1) (by decide : 1 ≤ 45)
    exact (Nat.le_succ d).trans (hu.trans (hsmall.trans hpm))
  exact ⟨⟨hfit.1.trans hpm, hsmall.trans hpm⟩, hfit,
    by rw [hp, Nat.add_sub_of_le hdm], hmt, hpm.trans hmt⟩

/-- At the next length either the tested prefix or the free suffix grows. -/
private theorem cut_next {t d m : ℕ} (hd : d = t/100) (hm : m = t-d) :
    ((t+1)/100 = d ∧ t+1-(t+1)/100 = m+1) ∨
    ((t+1)/100 = d+1 ∧ t+1-(t+1)/100 = m) := by
  have hdiv : (t+1)/100 = d ∨ (t+1)/100 = d+1 := by omega
  rcases hdiv with hx | hx
  · refine Or.inl ⟨hx, ?_⟩
    rw [hx, hm]
    exact Nat.succ_sub (hd.le.trans (Nat.div_le_self t 100))
  · refine Or.inr ⟨hx, ?_⟩
    rw [hx, hm] <;> exact Nat.succ_sub_succ t d

private theorem two_changes (t y d m p : ℕ) (ht : 50000 ≤ t) (hd0 : 2^77 ≤ d)
    (hd : d = t/100) (hm : m = t-d) (hp : p = m-d) :
    value t y ≤ value (t+1) y +
      (charge m y * (budget / (d:ℝ)^6) + cap p * (99/100:ℝ)^(d+1)) := by
  have hlo : d*100 ≤ t := by rw [hd]; exact Nat.div_mul_le_self t 100
  obtain ⟨hfree, hloss, hsplit, hmt, hpt⟩ := cut_sizes ht hlo hm hp
  let z := y + 3^(t+1) * (t*3^40)
  have hz : t*3^40 ≤ z := by
    calc
      _ = 1 * (t*3^40) := (one_mul _).symm
      _ ≤ 3^(t+1) * (t*3^40) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by positivity))
      _ ≤ z := Nat.le_add_left _ _
  have he : z ≡ y [MOD 3^(t+1)] := by
    unfold z
    change (y + 3^(t+1) * (t*3^40)) % 3^(t+1) = y % 3^(t+1)
    rw [Nat.add_mod]
    simp
  have he' : z ≡ y [MOD 3^t] := he.of_dvd (pow_dvd_pow _ (Nat.le_succ t))
  rw [← value_mod he', ← value_mod he]
  have h₁ := weighted_free hfree ((Nat.mul_le_mul_right (3^40) hmt).trans hz) hd0
  have hcharge : charge m z = charge m y := by
    unfold charge
    rw [mass_congr (good m) (he'.of_dvd (pow_dvd_pow _ hmt))]
  rw [hcharge] at h₁
  have h₂ := barrier_loss p d z hloss ((Nat.mul_le_mul_right (3^40) hpt).trans hz)
  rw [hsplit] at h₂
  have hs : cut m (d+1) z ≤ value (t+1) z + cap p * (99/100:ℝ)^(d+1) := by
    unfold value
    rcases cut_next hd hm with ⟨hf, hm'⟩ | ⟨hf, hm'⟩
    · rw [hm', hf]
      exact h₂
    · rw [hm', hf]
      exact le_add_of_nonneg_right (by unfold cap; positivity)
  have hv : value t z = cut m d z := by unfold value; rw [← hd, hm]
  rw [hv]
  refine h₁.trans ((add_le_add hs (le_refl _)).trans_eq ?_)
  rw [add_assoc, add_comm (cap p * (99/100:ℝ)^(d+1))]

def D : ℕ := 2^77
def chainStart : ℕ := 100 * D
def K : ℝ := (1400*101^3*budget + 1400*101^3*geom 6 (99/100)) / (D:ℝ)^3

theorem K_nonneg : 0 ≤ K := by
  obtain ⟨hb,_⟩ := geom_bound 6 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  unfold K budget boost C
  positivity

theorem reserve_bound : K / (chainStart:ℝ) ≤ 91/1000 := by
  norm_num [K, chainStart, D, budget, C, boost, geom,
    ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

theorem weighted_rate (t y : ℕ) (ht : chainStart ≤ t) :
    value t y ≤ value (t+1) y +
      K / ((t:ℝ)+1)^2 * (mass (good (t-t/100)) y + 1) := by
  obtain ⟨_,hgeom⟩ := geom_bound 6 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  change 100*D ≤ t at ht
  have hD : 500 ≤ D := by decide
  let d := t/100
  let m := t-d
  let p := m-d
  have h₀ : 50000 ≤ t := by omega
  have hd : D ≤ d := by unfold d; omega
  have hd' : (D:ℝ) ≤ d := Nat.cast_le.mpr hd
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have htd : (t:ℝ)+1 ≤ 101*(d:ℝ) := by
    exact_mod_cast (show t+1 ≤ 101*d by unfold d; omega)
  have hd0 : 0 < (d:ℝ) := hp.trans_le hd'
  have he : (d:ℝ)^(3+3) * (budget / (d:ℝ)^6) ≤ budget := by
    exact le_of_eq (by norm_num <;> field_simp <;> ring)
  have hg : (d:ℝ)^(3+3) * (99/100:ℝ)^(d+1) ≤ geom 6 (99/100) := by
    refine le_trans ?_ (hgeom (d+1))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    rw [Nat.cast_succ]
    linarith
  have hm : m ≤ t := Nat.sub_le _ _
  have hpt : p ≤ t := (Nat.sub_le m d).trans hm
  let v : ℝ := 28*50*((t:ℝ)+1)
  let M := mass (good m) y
  have hM : 0 ≤ M := mass_pos m y
  have hv : 0 ≤ v := by unfold v; positivity
  have hb : 0 ≤ budget := by unfold budget C boost; positivity
  have hw : boost^2 ≤ v := by
    have hrt : (chainStart:ℝ) ≤ t := Nat.cast_le.mpr ht
    unfold v
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hrt (le_refl 1)) (by norm_num : (0:ℝ) ≤ 28*50))
    norm_num [chainStart, D, boost]
  have hc (a : ℕ) (ha : a ≤ t) : cap a ≤ v :=
    (linear_cap ha).trans_eq (by unfold v; ring)
  have hc' : charge m y ≤ v*(M+1) := by
    rw [mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right hw hM) (hc m hm)
  have hp' : cap p ≤ v*(M+1) :=
    (hc p hpt).trans (le_mul_of_one_le_right hv (by linarith))
  have h₁ := scale 3 hp hd' (by positivity : 0 < (t:ℝ)+1) htd (by norm_num : (0:ℝ) ≤ 28)
    (le_refl v) (div_nonneg hb (by positivity)) he
  have h₂ := scale 3 hp hd' (by positivity : 0 < (t:ℝ)+1) htd (by norm_num : (0:ℝ) ≤ 28)
    (le_refl v) (by positivity) hg
  refine (two_changes t y d m p h₀ hd rfl rfl rfl).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ v*(M+1)*(budget/(d:ℝ)^6) + v*(M+1)*(99/100:ℝ)^(d+1) :=
      add_le_add (mul_le_mul_of_nonneg_right hc' (by positivity))
        (mul_le_mul_of_nonneg_right hp' (by positivity))
    _ = (v*(budget/(d:ℝ)^6) + v*(99/100:ℝ)^(d+1))*(M+1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
      (by positivity : 0 ≤ M+1)).trans_eq (by
        change _ = K / ((t:ℝ)+1)^2 * (M+1)
        unfold K
        ring)

#print axioms reserve_bound
#print axioms weighted_rate

end CollatzDeltaOne.Positive.Windows.Refined
end
