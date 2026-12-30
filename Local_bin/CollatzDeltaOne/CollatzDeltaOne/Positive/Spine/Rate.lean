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

private theorem two_changes (t y d m p : ℕ) (ht : 50000 ≤ t)
    (hd : d = t/100) (hm : m = t-d) (hp : p = m-d) :
    value t y ≤ value (t+1) y +
      (cap m * err d / 2^d + cap p * (99/100:ℝ)^(d+1)) := by
  let z := y + 3^(t+1) * (t*3^40)
  have hz : t*3^40 ≤ z := by
    calc
      _ = 1 * (t*3^40) := (one_mul _).symm
      _ ≤ 3^(t+1) * (t*3^40) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by positivity))
      _ ≤ z := Nat.le_add_left _ _
  have he : z ≡ y [MOD 3^(t+1)] := by
    unfold z
    rw [Nat.add_modulus_mul_modEq_iff] <;> exact Nat.ModEq.rfl
  have he' : z ≡ y [MOD 3^t] := he.of_dvd (pow_dvd_pow _ (Nat.le_succ t))
  rw [← value_mod he', ← value_mod he]
  have h₁ := free_step m d z (by unfold Fits; constructor <;> omega)
    ((Nat.mul_le_mul_right _ (show m ≤ t by omega)).trans hz)
  have h₂ := barrier_loss p d z (by unfold Fits; constructor <;> omega)
    ((Nat.mul_le_mul_right _ (show p ≤ t by omega)).trans hz)
  rw [show d+p = m by omega] at h₂
  have hs : cut m (d+1) z ≤ value (t+1) z + cap p * (99/100:ℝ)^(d+1) := by
    unfold value
    rcases (show (t+1)/100 = d ∨ (t+1)/100 = d+1 by omega) with h | h
    · rw [show t+1-(t+1)/100 = m+1 by omega, h]
      exact h₂
    · rw [show t+1-(t+1)/100 = m by omega, h]
      exact le_add_of_nonneg_right (by unfold cap; positivity)
  have hv : value t z = cut m d z := by unfold value; rw [← hd, hm]
  rw [hv]
  linarith only [h₁, hs]

def rateScale : ℝ := ((3:ℝ)^40+1) * 200^4

/-- Both errors have fourth-power decay in d. Two powers pay for the cap. -/
private theorem scaled {a t d : ℕ} (ha : a ≤ t) (hd : t+1 ≤ 200*d)
    {E A : ℝ} (hE : 0 ≤ E) (he : (d:ℝ)^4 * E ≤ A) :
    cap a * E ≤ rateScale * A / ((t:ℝ)+1)^2 := by
  have hat : (a:ℝ) ≤ t := by exact_mod_cast ha
  have htd : (t:ℝ)+1 ≤ 200*(d:ℝ) := by exact_mod_cast hd
  have hc : cap a ≤ ((3:ℝ)^40+1) * ((t:ℝ)+1)^2 := by
    have hu : (a:ℝ) ≤ (t:ℝ)+1 := hat.trans (le_add_of_nonneg_right (by norm_num))
    have hv : (a:ℝ)*3^40+1 ≤ ((t:ℝ)+1)*3^40 + ((t:ℝ)+1) :=
      add_le_add (mul_le_mul_of_nonneg_right hu (by positivity))
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    calc
      cap a ≤ ((t:ℝ)+1) * (((t:ℝ)+1)*3^40 + ((t:ℝ)+1)) :=
        mul_le_mul (add_le_add hat (le_refl 1)) hv (by positivity) (by positivity)
      _ = _ := by ring
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (((3:ℝ)^40+1) * ((t:ℝ)+1)^2) * E * ((t:ℝ)+1)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hE) (by positivity)
    _ = ((3:ℝ)^40+1) * (((t:ℝ)+1)^4 * E) := by ring
    _ ≤ ((3:ℝ)^40+1) * ((200*(d:ℝ))^4 * E) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htd 4) hE)
        (by positivity)
    _ = rateScale * ((d:ℝ)^4 * E) := by unfold rateScale; ring
    _ ≤ rateScale * A := mul_le_mul_of_nonneg_left he (by unfold rateScale; positivity)

theorem rate_of_constants {A B : ℝ}
    (herr : ∀ t : ℕ, 1 ≤ t → (t : ℝ)^4 * err t ≤ A * (2 : ℝ)^t)
    (hgeom : ∀ n : ℕ, ((n:ℝ)+1)^4 * (99/100:ℝ)^n ≤ B) :
    ∀ t : ℕ, 50000 ≤ t → ∀ y : ℕ,
    value t y ≤ value (t+1) y + (rateScale*A + rateScale*B) / ((t:ℝ)+1)^2 := by
  intro t ht y
  let d := t/100
  let m := t-d
  let p := m-d
  have hd : 1 ≤ d := by dsimp only [d]; omega
  have htd : t+1 ≤ 200*d := by dsimp only [d]; omega
  have hE : 0 ≤ err d := by
    unfold err
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have he : (d:ℝ)^4 * (err d / 2^d) ≤ A := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (2:ℝ)^d)]
    exact herr d hd
  have hg : (d:ℝ)^4 * (99/100:ℝ)^(d+1) ≤ B := by
    refine le_trans ?_ (hgeom (d+1))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    rw [Nat.cast_succ]
    linarith
  have hm : m ≤ t := Nat.sub_le _ _
  have hp : p ≤ t := (Nat.sub_le m d).trans hm
  have h₁ := scaled (E := err d / 2^d) hm htd (div_nonneg hE (by positivity)) he
  have h₂ := scaled (E := (99/100:ℝ)^(d+1)) hp htd (by positivity) hg
  rw [← mul_div_assoc] at h₁
  rw [add_div]
  exact (two_changes t y d m p ht rfl rfl rfl).trans
    (add_le_add le_rfl (add_le_add h₁ h₂))

theorem rate : ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ t ≥ N, ∀ y : ℕ,
    value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2 := by
  obtain ⟨A,hA,herr⟩ := joint_of_primitive 4 (primitive_decay (4+3))
  obtain ⟨B,hB,hgeom⟩ := geom_cost 4 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  refine ⟨rateScale*A + rateScale*B, by unfold rateScale; positivity, 50000,
    rate_of_constants herr hgeom⟩

end CollatzDeltaOne.Positive
end
