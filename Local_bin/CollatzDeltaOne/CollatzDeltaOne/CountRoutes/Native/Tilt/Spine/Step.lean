import CollatzDeltaOne.CountRoutes.Native.Tilt.Spine.Energy

/-!
Use the stride-34 barrier argument of NarrowStep at D = 10^19.
The coefficient of the mass fits under 1400(t+1) already at 34D.
The reserve at that start is bounded by 23/100.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined.CountRoutesTilt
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

private theorem scale {x d c v E A : ℝ} (hd : 0 < d) (hx : 0 < x)
    (ht : x ≤ (3401/100:ℝ)*d) (hc : 0 ≤ c) (hv : v ≤ c*50*x) (he : 0 ≤ E)
    (h : d^5 * E ≤ A) : v*E ≤ (c*50*(3401/100:ℝ)^5) * A / x^4 := by
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ c*50*x*E*x^4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv he) (by positivity)
    _ = c*50*E * x^5 := by ring
    _ ≤ c*50*E * ((3401/100:ℝ)*d)^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ht 5) (by positivity)
    _ = (c*50*(3401/100:ℝ)^5) * (d^5 * E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem probe_mod {t y z i : ℕ} (h : y ≡ z [MOD 3^t])
    (hi : i ≤ t) (x : ℕ) : probe t y i x = probe t z i x := by
  have hh := (h.of_dvd (pow_dvd_pow (3:ℕ) hi)).mul_left (2^t)
  have he : 2^t*y ≡ x [MOD 3^i] ↔ 2^t*z ≡ x [MOD 3^i] :=
    ⟨fun hy => hh.symm.trans hy, fun hz => hh.trans hz⟩
  simp only [probe, he]

private theorem sample_mod {t y z : ℕ} (h : y ≡ z [MOD 3^t]) : Weighted.sample 34 t y = Weighted.sample 34 t z := by
  have hh : y ≡ z [MOD 3^(t/34 + (t-t/34))] := by
    rw [Nat.add_sub_of_le (Nat.div_le_self t 34)]
    exact h
  unfold Weighted.sample cut readout
  refine sum_congr rfl ?_
  intro w _
  unfold extend
  refine sum_congr rfl ?_
  intro u _
  exact probe_mod hh (Nat.add_le_add (wt_le u) (wt_le w)) _

private theorem cut_sizes {t d m p : ℕ} (ht : 50000 ≤ t)
    (hlo : d*34 ≤ t) (hm : m = t-d) (hp : p = m-d/100) :
    Narrow.Fits m (d+1) ∧ Narrow.Fits p (d/100+1+d) ∧ d/100+p = m ∧ m ≤ t ∧ p ≤ t := by
  unfold Narrow.Fits
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega, by omega⟩

/-- At the next length either the tested prefix or the free suffix grows. -/
private theorem cut_next {t d m : ℕ} (hd : d = t/34) (hm : m = t-d) :
    ((t+1)/34 = d ∧ t+1-(t+1)/34 = m+1) ∨
    ((t+1)/34 = d+1 ∧ t+1-(t+1)/34 = m) := by
  have hdiv : (t+1)/34 = d ∨ (t+1)/34 = d+1 := by omega
  rcases hdiv with hx | hx
  · refine Or.inl ⟨hx, ?_⟩
    rw [hx, hm]
    exact Nat.succ_sub (hd.le.trans (Nat.div_le_self t 34))
  · refine Or.inr ⟨hx, ?_⟩
    rw [hx, hm] <;> exact Nat.succ_sub_succ t d

private theorem two_changes (t y d m p : ℕ) (ht : 50000 ≤ t) (hd0 : 10000000000000000000 ≤ d)
    (hd : d = t/34) (hm : m = t-d) (hp : p = m-d/100) :
    Weighted.sample 34 t y ≤ Weighted.sample 34 (t+1) y +
      (tiltCharge m y * (tiltBudget / (d:ℝ)^5) + cap p * (99/100:ℝ)^(d/100+1)) := by
  have hlo : d*34 ≤ t := by rw [hd]; exact Nat.div_mul_le_self t 34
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
  rw [← sample_mod he', ← sample_mod he]
  have h₁ := tilted_free hfree ((Nat.mul_le_mul_right (3^40) hmt).trans hz) hd0
  have hcharge : tiltCharge m z = tiltCharge m y := by
    unfold tiltCharge
    rw [mass_congr (good m) (he'.of_dvd (pow_dvd_pow _ hmt))]
  rw [hcharge] at h₁
  have h₂ := Narrow.barrier_loss p d (d/100) z hloss ((Nat.mul_le_mul_right (3^40) hpt).trans hz)
  rw [hsplit] at h₂
  have hs : cut m (d+1) z ≤ Weighted.sample 34 (t+1) z + cap p * (99/100:ℝ)^(d/100+1) := by
    unfold Weighted.sample
    rcases cut_next hd hm with ⟨hf, hm'⟩ | ⟨hf, hm'⟩
    · rw [hm', hf]
      exact h₂
    · rw [hm', hf]
      exact le_add_of_nonneg_right (by unfold cap; positivity)
  have hv : Weighted.sample 34 t z = cut m d z := by unfold Weighted.sample; rw [← hd, hm]
  rw [hv]
  refine h₁.trans ((add_le_add hs (le_refl _)).trans_eq ?_)
  rw [add_assoc, add_comm (cap p * (99/100:ℝ)^(d/100+1))]

def D : ℕ := 10000000000000000000
def chainStart : ℕ := 34 * D
def K : ℝ := 1400*(3401/100:ℝ)^5*tiltBudget + 1400*(3401/100:ℝ)^5*(100^5*geom 5 (99/100))

theorem K_nonneg : 0 ≤ K := by
  obtain ⟨hb,_⟩ := geom_bound 5 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  unfold K tiltBudget tiltBoost C
  positivity

theorem reserve_bound : K / (3*(chainStart:ℝ)^3) ≤ 227352356/1000000000 := by
  norm_num [K, chainStart, D, tiltBudget, C, tiltBoost, geom,
    ConditionalClosure.Reciprocal20.expConstant, Nat.factorial]

theorem weighted_rate (t y : ℕ) (ht : chainStart ≤ t) :
    Weighted.sample 34 t y ≤ Weighted.sample 34 (t+1) y +
      K / ((t:ℝ)+1)^4 * (mass (good (t-t/34)) y + 1) := by
  obtain ⟨_,hgeom⟩ := geom_bound 5 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  change 34*D ≤ t at ht
  have hD : 5000 ≤ D := by decide
  let d := t/34
  let m := t-d
  let p := m-d/100
  have h₀ : 50000 ≤ t := by omega
  have hd : D ≤ d := by unfold d; omega
  have hd' : (D:ℝ) ≤ d := Nat.cast_le.mpr hd
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have htd : (t:ℝ)+1 ≤ (3401/100:ℝ)*(d:ℝ) := by
    have hc : (100:ℝ)*((t:ℝ)+1) ≤ 3401*(d:ℝ) := by
      exact_mod_cast (show 100*(t+1) ≤ 3401*d by unfold d; omega)
    linarith only [hc]
  have hd0 : 0 < (d:ℝ) := hp.trans_le hd'
  have he : (d:ℝ)^(2+3) * (tiltBudget / (d:ℝ)^5) ≤ tiltBudget := by
    exact le_of_eq (by norm_num <;> field_simp <;> ring)
  have hg : (d:ℝ)^(2+3) * (99/100:ℝ)^(d/100+1) ≤ 100^5*geom 5 (99/100) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hgeom (d/100+1)) (by norm_num : (0:ℝ) ≤ 100^5))
    rw [← mul_assoc, ← mul_pow (100:ℝ) _ 5]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast (show d ≤ 100*(d/100+1+1) by omega)
  have hm : m ≤ t := Nat.sub_le _ _
  have hpt : p ≤ t := (Nat.sub_le m (d/100)).trans hm
  let v : ℝ := 28*50*((t:ℝ)+1)
  let M := mass (good m) y
  have hM : 0 ≤ M := mass_pos m y
  have hv : 0 ≤ v := by unfold v; positivity
  have hb : 0 ≤ tiltBudget := by unfold tiltBudget C tiltBoost; positivity
  have hw : tiltBoost^2 ≤ v := by
    have hrt : (chainStart:ℝ) ≤ t := Nat.cast_le.mpr ht
    unfold v
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hrt (le_refl 1)) (by norm_num : (0:ℝ) ≤ 28*50))
    norm_num [chainStart, D, tiltBoost]
  have hc (a : ℕ) (ha : a ≤ t) : cap a ≤ v :=
    (linear_cap ha).trans_eq (by unfold v; ring)
  have hc' : tiltCharge m y ≤ v*(M+1) := by
    rw [mul_add, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_right hw hM) (hc m hm)
  have hp' : cap p ≤ v*(M+1) :=
    (hc p hpt).trans (le_mul_of_one_le_right hv (by linarith))
  have h₁ := scale hd0 (by positivity : 0 < (t:ℝ)+1) htd (by norm_num : (0:ℝ) ≤ 28)
    (le_refl v) (div_nonneg hb (by positivity)) he
  have h₂ := scale hd0 (by positivity : 0 < (t:ℝ)+1) htd (by norm_num : (0:ℝ) ≤ 28)
    (le_refl v) (by positivity) hg
  refine (two_changes t y d m p h₀ ((by decide : 10000000000000000000 ≤ D).trans hd) rfl rfl rfl).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ v*(M+1)*(tiltBudget/(d:ℝ)^5) + v*(M+1)*(99/100:ℝ)^(d/100+1) :=
      add_le_add (mul_le_mul_of_nonneg_right hc' (by positivity))
        (mul_le_mul_of_nonneg_right hp' (by positivity))
    _ = (v*(tiltBudget/(d:ℝ)^5) + v*(99/100:ℝ)^(d/100+1))*(M+1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
      (by positivity : 0 ≤ M+1)).trans_eq (by
        change _ = K / ((t:ℝ)+1)^4 * (M+1)
        unfold K
        ring)

end CollatzDeltaOne.Positive.Windows.Refined.CountRoutesTilt
end
