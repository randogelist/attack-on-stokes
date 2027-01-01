import CollatzDeltaOne.Positive.Spine.Free
import CollatzDeltaOne.Positive.Spine.Loss
import CollatzDeltaOne.Positive.Spine.Close
import CollatzUniformPrefixBound.Spine.Primitive

/-!
For d = floor(t/100), first append one free step. If d has not changed,
move the barrier forward by one as well. Periodicity lets both estimates
use the same sufficiently large representative of the terminal residue.
-/

noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem probe_mod {t y z i : ℕ} (h : y ≡ z [MOD 3^t])
    (hi : i ≤ t) (x : ℕ) : probe t y i x = probe t z i x := by
  have hh := (h.of_dvd (pow_dvd_pow (3:ℕ) hi)).mul_left (2^t)
  have he : 2^t*y ≡ x [MOD 3^i] ↔ 2^t*z ≡ x [MOD 3^i] :=
    ⟨fun hy => hh.symm.trans hy, fun hz => hh.trans hz⟩
  simp only [probe, he]

theorem value_mod {t y z : ℕ} (h : y ≡ z [MOD 3^t]) : value t y = value t z := by
  have hh : y ≡ z [MOD 3^(t/100 + (t-t/100))] := by
    rw [Nat.add_sub_of_le (Nat.div_le_self t 100)]
    exact h
  unfold value cut readout
  refine sum_congr rfl ?_
  intro w _
  unfold extend
  refine sum_congr rfl ?_
  intro u _
  exact probe_mod hh (Nat.add_le_add (wt_le u) (wt_le w)) _

/-- Check the two cut sizes without the analytic terms or the lifted residue. -/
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

theorem two_changes (t y d m p : ℕ) (ht : 50000 ≤ t)
    (hd : d = t/100) (hm : m = t-d) (hp : p = m-d) :
    value t y ≤ value (t+1) y +
      (cap m * err d / 2^d + cap p * (99/100:ℝ)^(d+1)) := by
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
  have h₁ := free_step m d z hfree ((Nat.mul_le_mul_right (3^40) hmt).trans hz)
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

/-- The coefficient is evaluated once, independently of t and the two errors. -/
def rateScale : ℝ := 19452264734491086083200000000

theorem rateScale_eq : rateScale = ((3:ℝ)^40+1) * 200^4 := by
  norm_num [rateScale]

private theorem scale_window (t : ℕ) (ht : 50000 ≤ t) :
    1 ≤ t/100 ∧ t+1 ≤ 200*(t/100) := by
  have hp : 0 < (100:ℕ) := by decide
  have hd : 1 ≤ t/100 := (Nat.le_div_iff_mul_le hp).mpr
    ((by decide : 1*100 ≤ (50000:ℕ)).trans ht)
  refine ⟨hd, ?_⟩
  calc
    t+1 ≤ (t/100+1)*100 :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (t/100))
    _ ≤ (t/100 + t/100)*100 := Nat.mul_le_mul_right 100 (Nat.add_le_add le_rfl hd)
    _ = 200*(t/100) := by
      rw [← two_mul, mul_comm (2 * (t/100)), ← mul_assoc, show (100:ℕ)*2 = 200 by decide]

/-- Scalar inequalities keep the arithmetic on powers out of the word sums. -/
private theorem cap_scalar {a t b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hb : 0 ≤ b) :
    (a+1) * (a*b+1) ≤ (b+1) * (t+1)^2 := by
  have ht := ha.trans hat
  have hu := hat.trans (le_add_of_nonneg_right zero_le_one)
  have hv : a*b+1 ≤ (t+1)*b + (t+1) :=
    add_le_add (mul_le_mul_of_nonneg_right hu hb) (le_add_of_nonneg_left ht)
  calc
    _ ≤ (t+1) * ((t+1)*b + (t+1)) :=
      mul_le_mul (add_le_add hat (le_refl 1)) hv (by positivity) (by positivity)
    _ = (t+1) * ((t+1)*(b+1)) := by rw [mul_add (t+1) b 1, mul_one]
    _ = _ := by rw [← mul_assoc, ← sq, mul_comm]

private theorem scale_scalar {C k x u v E A : ℝ} (hC : 0 ≤ C) (hx : 0 < x)
    (hcap : v ≤ C*x^2) (hsize : x ≤ k*u) (hE : 0 ≤ E) (he : u^4*E ≤ A) :
    v*E ≤ C*k^4*A/x^2 := by
  apply (le_div_iff₀ (pow_pos hx 2)).mpr
  calc
    _ ≤ C*x^2 * E * x^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap hE) (sq_nonneg _)
    _ = C*(x^4*E) := by
      rw [mul_right_comm (C*x^2) E, mul_assoc C (x^2) (x^2), ← pow_add, mul_assoc C]
    _ ≤ C*((k*u)^4*E) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hsize 4) hE) hC
    _ = C*k^4*(u^4*E) := by
      rw [mul_pow]
      simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg hC (by positivity))

/-- Both errors have fourth-power decay in d. Two powers pay for the cap. -/
private theorem scaled {a t d : ℕ} (ha : a ≤ t) (hd : t+1 ≤ 200*d)
    {E A : ℝ} (hE : 0 ≤ E) (he : (d:ℝ)^4 * E ≤ A) :
    cap a * E ≤ rateScale * A / ((t:ℝ)+1)^2 := by
  have hat : (a:ℝ) ≤ t := Nat.cast_le.mpr ha
  have htd : (t:ℝ)+1 ≤ 200*(d:ℝ) := by exact_mod_cast hd
  rw [rateScale_eq]
  exact scale_scalar (C := (3:ℝ)^40+1) (k := 200) (x := (t:ℝ)+1) (u := (d:ℝ))
    (v := cap a) (by positivity) (by positivity)
    (le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul (Nat.cast_le.mpr (min_le_left a 50))
        (by norm_num : (3:ℝ)^3 ≤ 3^40) (by positivity) (by positivity)) le_rfl)
      (by positivity)) (cap_scalar (Nat.cast_nonneg a) hat (by positivity : 0 ≤ (3:ℝ)^40)))
    htd hE he

/-- It suffices to control the discrepancy at indices reached after the start. -/
theorem rate_from {D : ℕ} {A B : ℝ}
    (herr : ∀ t : ℕ, D ≤ t → (t : ℝ)^4 * err t ≤ A * (2 : ℝ)^t)
    (hgeom : ∀ n : ℕ, D ≤ n → ((n:ℝ)+1)^4 * (99/100:ℝ)^n ≤ B) :
    ∀ t : ℕ, 50000 ≤ t → D ≤ t/100 → ∀ y : ℕ,
    value t y ≤ value (t+1) y + (rateScale*A + rateScale*B) / ((t:ℝ)+1)^2 := by
  intro t ht hD y
  let d := t/100
  let m := t-d
  let p := m-d
  obtain ⟨_,htd⟩ := scale_window t ht
  have hE : 0 ≤ err d := by
    unfold err
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have he : (d:ℝ)^4 * (err d / 2^d) ≤ A := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (2:ℝ)^d)]
    exact herr d hD
  have hg : (d:ℝ)^4 * (99/100:ℝ)^(d+1) ≤ B := by
    refine le_trans ?_ (hgeom (d+1) (hD.trans (Nat.le_succ d)))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    have hd' : (d:ℝ) ≤ ((d+1:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_succ d)
    exact hd'.trans (le_add_of_nonneg_right zero_le_one)
  have hm : m ≤ t := Nat.sub_le _ _
  have hp : p ≤ t := (Nat.sub_le m d).trans hm
  have h₁ := scaled (E := err d / 2^d) hm htd (div_nonneg hE (by positivity)) he
  have h₂ := scaled (E := (99/100:ℝ)^(d+1)) hp htd (by positivity) hg
  rw [← mul_div_assoc] at h₁
  rw [add_div]
  exact (two_changes t y d m p ht rfl rfl rfl).trans
    (add_le_add le_rfl (add_le_add h₁ h₂))

theorem rate_of_constants {A B : ℝ}
    (herr : ∀ t : ℕ, 1 ≤ t → (t : ℝ)^4 * err t ≤ A * (2 : ℝ)^t)
    (hgeom : ∀ n : ℕ, ((n:ℝ)+1)^4 * (99/100:ℝ)^n ≤ B) :
    ∀ t : ℕ, 50000 ≤ t → ∀ y : ℕ,
    value t y ≤ value (t+1) y + (rateScale*A + rateScale*B) / ((t:ℝ)+1)^2 := by
  intro t ht
  exact rate_from (D := 1) herr (fun n _ => hgeom n) t ht (scale_window t ht).1

theorem rate : ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ t ≥ N, ∀ y : ℕ,
    value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2 := by
  obtain ⟨A,hA,herr⟩ := joint_of_primitive 4 (primitive_decay (4+3))
  obtain ⟨B,hB,hgeom⟩ := geom_cost 4 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  refine ⟨rateScale*A + rateScale*B, by unfold rateScale; positivity, 50000,
    rate_of_constants herr hgeom⟩

end CollatzDeltaOne.Positive
end
