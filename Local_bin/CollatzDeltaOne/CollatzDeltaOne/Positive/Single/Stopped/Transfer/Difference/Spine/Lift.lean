import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Moments
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Taylor

namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem coeff_eq {p : ℕ} (a b : Fin p → ℕ) (h : ℕ) :
    coeffDiff a b h = (binMoment a h : ℤ) - binMoment b h := by
  simp only [coeffDiff,binMoment,mul_sub,sum_sub_distrib,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]

/-- A single pair of lists works for every admissible scale r. -/
theorem lift_pair :
    ∃ (a b : Fin 4096 → ℕ) (c d : ℕ), StrictAnti a ∧ StrictAnti b ∧
      (∀ i, a i ≤ 3^210) ∧ (∀ i, b i ≤ 3^210) ∧
      c < 1725000 ∧ 70 ≤ d ∧ d < 8192 ∧
      ∀ r > c, ∃ w : ℤ, w % 3 ≠ 0 ∧
          evalDiff a b ((4:ℤ)^((3:ℕ)^(r-1))) = (3:ℤ)^(c+d*r)*w := by
  obtain ⟨a,b,d,ha,hb,hA,hB,hd,hd',hz,hn⟩ :=
    collision_lists (p := 4096) (U := 202) (N := 210) (k := 70)
      (by norm_num) (by norm_num)
  let n := binMoment a d - binMoment b d
  have hn' : 0 < n := Nat.sub_pos_of_lt hn
  obtain ⟨c,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn'.ne' 3 (by decide)
  have hc : c < 1725000 := by
    have hh := Nat.le_of_dvd hn' (show (3:ℕ)^c ∣ n from ⟨u,he⟩)
    have h := (hh.trans (show n ≤ binMoment a d from Nat.sub_le _ _)).trans_lt (binMoment_lt hA d)
    have h' : c < 4096+210*d := lt_of_not_ge
      (fun hge => h.not_ge (Nat.pow_le_pow_right (by decide) hge))
    omega
  have h₀ (h : ℕ) (hh : h < d) : coeffDiff a b h = 0 := by
    rw [coeff_eq,hz h hh,sub_self]
  have h₁ : coeffDiff a b d = (3:ℤ)^c * u := by
    rw [coeff_eq,← Nat.cast_sub hn.le]
    exact_mod_cast he
  have h₂ : (u:ℤ) % 3 ≠ 0 := by
    intro ht
    have hh : (3:ℤ) ∣ u := Int.dvd_of_emod_eq_zero ht
    exact hu (by exact_mod_cast hh)
  exact ⟨a,b,c,d,ha,hb,hA,hB,hc,hd,hd',
    fun r hr => taylor_lift a b h₀ h₁ h₂ hr (by omega)⟩

def chunk : ℕ := 16000000000
def blockLen : ℕ := 2+68*12288
def rankLen : ℕ := 100*blockLen

theorem locate {t v c d : ℕ} (hl : t+chunk ≤ v) (hu : v < rankLen+69*chunk)
    (hc : c < 1725000) (hd : 70 ≤ d) (hd' : d < 8192) :
    ∃ j r : ℕ, j+4096 ≤ 12288 ∧ c < r ∧ r < chunk ∧ t+j+(c+d*r) = v := by
  let n := v-t-c
  let r := n/d
  let j := n%d
  have hj : j < d := Nat.mod_lt n (by omega)
  have he : j+d*r = n := Nat.mod_add_div n d
  have hr : c < r := by
    by_contra! h
    have h' := Nat.mul_le_mul (show d ≤ 8192 by omega) (show r ≤ 1725000 by omega)
    unfold n at he
    unfold chunk at hl
    omega
  have hr' : r < chunk := by
    by_contra! h
    have h' := Nat.mul_le_mul hd h
    unfold n at he
    unfold rankLen blockLen chunk at hu
    unfold chunk at h'
    omega
  refine ⟨j,r,by omega,hr,hr',?_⟩
  unfold n at he
  unfold chunk at hl
  omega

end CollatzDeltaOne.Positive.Single.Steering
