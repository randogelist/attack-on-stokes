import CollatzUniformPrefixBound.Spine.Phase
import CollatzUniformPrefixBound.Spine.CarryRun

/-! The common factor 3^j divides the signed lift as well as the modulus.
Cancel it before applying the carry estimates at the remaining depth i. -/

noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def red {h : ℕ} (z : Res h) (t j : ℕ) (c : ℕ → ℕ) (k : ℕ) : ℤ :=
  phaseLift z t j c k / 3^j

theorem red_history {h : ℕ} (z : Res h) (t j : ℕ) {c d : ℕ → ℕ} {k : ℕ}
    (hc : ∀ i < k, c i = d i) : red z t j c k = red z t j d k := by
  unfold red
  rw [phaseLift_history z t j hc]

theorem phaseLift_dvd {h j : ℕ} (z : Res h) (hj : j ≤ h)
    (t : ℕ) (c : ℕ → ℕ) (k : ℕ) : (3 : ℤ)^j ∣ phaseLift z t j c k := by
  let y : Res h := z * 3^(∑ i ∈ range k, c i) * 2^(t-(2*k+2))
  have he : pairPhase z t j c k = 3^j * y := by
    unfold pairPhase y
    rw [pow_add (3 : Res h) j (∑ i ∈ range k, c i)]
    ring
  have hd : ((3^(h+1) : ℕ) : ℤ) ∣ phaseLift z t j c k - 3^j * y.valMinAbs := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, phaseLift_cast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      ZMod.coe_valMinAbs, he, sub_self]
  push_cast at hd
  have hdiv : (3 : ℤ)^j ∣ (3 : ℤ)^(h+1) := pow_dvd_pow _ (by omega)
  have hadd := dvd_add (hdiv.trans hd) (dvd_mul_right ((3 : ℤ)^j) y.valMinAbs)
  rwa [sub_add_cancel] at hadd

theorem red_mul {h j : ℕ} (z : Res h) (hj : j ≤ h)
    (t : ℕ) (c : ℕ → ℕ) (k : ℕ) :
    (3 : ℤ)^j * red z t j c k = phaseLift z t j c k := by
  rw [red, mul_comm, Int.ediv_mul_cancel (phaseLift_dvd z hj t c k)]

private theorem red_scale {h i j : ℕ} (hij : i+j=h) :
    (3 : ℤ)^(h+1) = 3^j * 3^(i+1) := by
  rw [← pow_add, show j+(i+1) = h+1 by omega]

theorem red_chain {h i j n t : ℕ} (z : Res h) (hij : i+j=h) (c : ℕ → ℕ)
    (ht : 2*n+2 ≤ t) :
    Carry.Chain (3^(i+1)) c (red z t j c) (phaseCarry z t j c) n := by
  intro k hk
  have hj : j ≤ h := by omega
  apply mul_left_cancel₀ (by positivity : (3 : ℤ)^j ≠ 0)
  calc
    _ = 4 * phaseLift z t j c (k+1) := by rw [← red_mul z hj]; ring
    _ = 3^(c k) * phaseLift z t j c k + phaseCarry z t j c k * 3^(h+1) :=
      phaseCarry_step z t j c k (by omega)
    _ = _ := by rw [← red_mul z hj, red_scale hij]; ring

theorem red_centered {h i j : ℕ} (z : Res h) (hij : i+j=h)
    (t : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    Carry.Centered (3^(i+1)) (red z t j c) n := by
  intro k _
  have hj : j ≤ h := by omega
  have hp : (0 : ℤ) < 3^j := by positivity
  have hb := phaseLift_centered z t j c k
  rw [← red_mul z hj, abs_mul, abs_of_pos hp, red_scale hij] at hb
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm]
  exact hb

theorem red_nonzero {h i j n : ℕ} {z : Res h} {c : ℕ → ℕ}
    (hz : z*3^h ≠ 0) (hij : i+j=h) (t : ℕ)
    (hc : ∑ r ∈ range n, c r ≤ i) {k : ℕ} (hk : k ≤ n) :
    red z t j c k ≠ 0 := by
  have hh : ∑ r ∈ range k, c r ≤ i :=
    (sum_le_sum_of_subset_of_nonneg (f := c) (range_mono hk)
      (fun _ _ _ => Nat.zero_le _)).trans hc
  intro he
  apply phaseLift_ne_zero hz t j c k (by omega)
  rw [← red_mul z (show j ≤ h by omega), he, mul_zero]

theorem red_large {h i j : ℕ} (z : Res h) (hij : i+j=h)
    (t : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    (Carry.large (3^(i+1)) (red z t j c) n).card ≤
      ((range n).filter (fun k =>
        ‖(1 : ℂ) + ZMod.stdAddChar (pairPhase z t j c k)‖ ≤ 2*pairRho)).card := by
  apply card_le_card
  intro k hk
  unfold Carry.large at hk
  obtain ⟨hk,hl⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk, pairPhase_contraction z t j c k ?_⟩
  have hp : (0 : ℤ) < 3^j := by positivity
  rw [← red_mul z (show j ≤ h by omega), abs_mul, abs_of_pos hp, red_scale hij,
    mul_left_comm (14 : ℤ)]
  exact mul_le_mul_of_nonneg_left hl hp.le

end CollatzUniformPrefixBound
end
