import RRHerglotzFrontier.Spine.Selection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
The compression estimate reads two scalar error bounds.
The two Cauchy factors have squared norms at most 4/3 and 1/10.
A rational product bound avoids extracting either square root.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace URHConditional.RRHerglotzFrontier

def PrefixAccuracy : Prop :=
  ∀ (L : Input) (m : ℕ), eligible L m → ∀ i : ℕ,
    |(approxValue L m i : ℝ) - axis L (6+i)| ≤ (87 : ℝ) / (320 * (m : ℝ)^2) / 2^i

def InterpolationAccuracy : Prop :=
  ∀ (L : Input) (m : ℕ), eligible L m → ∀ i j : Fin m,
    |(((approxValue L m i.val + approxValue L m j.val) /
      (11 + (i.val : ℚ) + (j.val : ℚ)) : ℚ) : ℝ) -
      (reconstructed L m i j : ℝ)| ≤ 1 / (100*(m : ℝ)^3)

namespace Compress

def geo (i : ℕ) : ℝ := 1 / 2^i
def den (i : ℕ) : ℝ := 1 / (11+(i:ℝ))

theorem geo_sq (m : ℕ) : (∑ i : Fin m, (geo i.val)^2) ≤ 4/3 := by
  have aux : (∑ i : Fin m, (geo i.val)^2) + (4/3)*(geo m)^2 = 4/3 := by
    induction m with
    | zero => norm_num [geo]
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h : geo (m+1) = geo m / 2 := by
        unfold geo
        rw [pow_succ]
        ring
      rw [h]
      linear_combination ih
  exact le_trans (le_add_of_nonneg_right (by positivity)) aux.le

theorem den_sq (m : ℕ) : (∑ i : Fin m, (den i.val)^2) ≤ 1/10 := by
  have aux : (∑ i : Fin m, (den i.val)^2) + 1/(10+(m:ℝ)) ≤ 1/10 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
      have h : (den m)^2 + 1/(10+((m:ℝ)+1)) ≤ 1/(10+(m:ℝ)) := by
        unfold den
        rw [show 10+((m:ℝ)+1) = 11+(m:ℝ) by ring]
        field_simp
        <;> nlinarith
      linarith only [ih, h]
  exact le_trans (le_add_of_nonneg_right (by positivity)) aux

theorem cs {m : ℕ} (x : Fin m → ℝ) (w : ℕ → ℝ) (c : ℝ)
    (hw : (∑ i : Fin m, (w i.val)^2) ≤ c) :
    (∑ i : Fin m, w i.val * |x i|)^2 ≤ c * normSq x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i => w i.val) (fun i => |x i|)
  simp only [sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem one_sq {m : ℕ} (x : Fin m → ℝ) :
    (∑ i, |x i|)^2 ≤ (m : ℝ) * normSq x := by
  have h := cs x (fun _ => 1) m (by simp)
  simpa only [one_mul] using h

theorem cs_pair {m : ℕ} (x : Fin m → ℝ) :
    (∑ i : Fin m, geo i.val * |x i|) * (∑ j : Fin m, den j.val * |x j|) ≤ 11/30 * normSq x := by
  have hg := cs x geo (4/3) (geo_sq m)
  have hd := cs x den (1/10) (den_sq m)
  have h0 : 0 ≤ normSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := sq_nonneg
    (3 * (∑ i : Fin m, geo i.val * |x i|) - 11 * (∑ j : Fin m, den j.val * |x j|))
  linear_combination (9/66) * hg + (121/66) * hd + (1/66) * hs + (1/660) * h0

private theorem sum_pair {m : ℕ} (a : ℝ) (u v : Fin m → ℝ) :
    (∑ i, ∑ j, a * (u i * v j)) = a * ((∑ i, u i) * (∑ j, v j)) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem perturbed {m : ℕ} (x : Fin m → ℝ) (e : Fin m → Fin m → ℝ)
    (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (herr : ∀ i j : Fin m, |e i j| ≤
      c * (geo i.val * den j.val) + c * (den i.val * geo j.val) + d) :
    |∑ i, ∑ j, x i * e i j * x j| ≤ (2*c*(11/30)+d*m) * normSq x := by
  let u (i : Fin m) := geo i.val * |x i|
  let v (i : Fin m) := den i.val * |x i|
  let w (i : Fin m) := |x i|
  have hprod : (∑ i, u i) * (∑ j, v j) ≤ 11/30 * normSq x := cs_pair x
  have hw : (∑ i, w i)^2 ≤ (m : ℝ) * normSq x := one_sq x
  calc
    _ ≤ ∑ i, ∑ j, (c * (u i * v j) + c * (v i * u j) + d * (w i * w j)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (herr i j) (abs_nonneg _)) (abs_nonneg _)).trans ?_
      dsimp only [u, v, w]
      exact le_of_eq (by ring)
    _ = c * ((∑ i, u i) * (∑ j, v j)) + c * ((∑ i, v i) * (∑ j, u j)) +
        d * ((∑ i, w i) * (∑ j, w j)) := by
      simp only [Finset.sum_add_distrib]
      rw [sum_pair c u v, sum_pair c v u, sum_pair d w w]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hprod hc
      have h₂ := mul_le_mul_of_nonneg_left hw hd
      linear_combination 2 * h₁ + h₂

private theorem entry (hp : PrefixAccuracy) (hi : InterpolationAccuracy)
    (L : Input) (m : ℕ) (he : eligible L m) (i j : Fin m) :
    |exactGrid L i.val j.val - (reconstructed L m i j : ℝ)| ≤
      87 / (320*(m : ℝ)^2) * (geo i.val * den j.val) +
      87 / (320*(m : ℝ)^2) * (den i.val * geo j.val) + 1 / (100*(m : ℝ)^3) := by
  let c : ℝ := 87 / (320*(m : ℝ)^2)
  let a (r : Fin m) : ℝ := axis L (6 + r.val)
  let b (r : Fin m) : ℝ := approxValue L m r.val
  let t : ℝ := 11 + (i.val : ℝ) + (j.val : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have pref (r : Fin m) : |a r - b r| ≤ c * geo r.val := by
    rw [abs_sub_comm]
    exact (hp L m he r.val).trans (le_of_eq (by unfold geo c; ring))
  have p := hi L m he i j
  push_cast at p
  have q : |(b i + b j) / t - (reconstructed L m i j : ℝ)| ≤
      1 / (100*(m : ℝ)^3) := p
  have hex : exactGrid L i.val j.val = (a i + a j) / t := by
    unfold exactGrid shift
    dsimp only [a, t]
    ring
  rw [hex]
  refine (abs_sub_le _ ((b i + b j) / t) _).trans (add_le_add ?_ q)
  rw [← sub_div, show a i + a j - (b i + b j) = (a i-b i)+(a j-b j) by ring,
    abs_div, abs_of_pos ht]
  refine (div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add (pref i) (pref j))) ht.le).trans ?_
  rw [add_div]
  refine add_le_add ?_ ?_
  · have hb : 11 + (j.val : ℝ) ≤ t := by
      dsimp only [t]
      linarith [show (0:ℝ) ≤ i.val by positivity]
    refine (div_le_div_of_nonneg_left (by unfold c geo; positivity)
      (by positivity) hb).trans ?_
    unfold den c
    exact le_of_eq (by ring)
  · have hb : 11 + (i.val : ℝ) ≤ t := by
      dsimp only [t]
      linarith [show (0:ℝ) ≤ j.val by positivity]
    refine (div_le_div_of_nonneg_left (by unfold c geo; positivity)
      (by positivity) hb).trans ?_
    unfold den c
    exact le_of_eq (by ring)

theorem error (hp : PrefixAccuracy) (hi : InterpolationAccuracy)
    (L : Input) (m : ℕ) (he : eligible L m) (x : Fin m → ℝ) (hx : x ≠ 0) :
    |quad (exactGrid L) m x - approxQuad L m x| <
      21 / (100*(m : ℝ)^2) * normSq x := by
  let e (i j : Fin m) := exactGrid L i.val j.val - (reconstructed L m i j : ℝ)
  have heq : quad (exactGrid L) m x - approxQuad L m x =
      ∑ i, ∑ j, x i * e i j * x j := by
    unfold quad approxQuad
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold e
    ring
  have hnull : 0 < normSq x := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2)
    (le_trans (le_max_left 2 L.d) he)
  rw [heq]
  refine lt_of_le_of_lt (perturbed x e (87/(320*(m:ℝ)^2)) (1/(100*(m:ℝ)^3))
    (by positivity) (by positivity) (entry hp hi L m he)) ?_
  apply mul_lt_mul_of_pos_right _ hnull
  field_simp
  <;> norm_num

end Compress

theorem compression (hp : PrefixAccuracy) (hi : InterpolationAccuracy) : E09 := by
  intro L m he
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := selection L m he
  exact ⟨h₁,h₂,h₃,h₄,h₅,Compress.error hp hi L m he⟩

end URHConditional.RRHerglotzFrontier
end
