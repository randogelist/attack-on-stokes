import RHRedPrimeRoot.Spine.Root
import RHRedWeakPNT.Spine.Defs

/-! A prime in the progression which has a predecessor comes from a
prime at most y/q. The image of the successor map can only lose points. -/

namespace RHRedPrimeRoot
open Finset RHRedWeakPNT PrimeSeedAdmissibility

private noncomputable def apPrimes (q : ℕ) (x : ℝ) : Finset ℕ :=
  ((Iic ⌊x⌋₊).filter Nat.Prime).filter (fun p => p % q = 1)

private theorem mem_apPrimes {p q : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ apPrimes q x ↔ ((p : ℝ) ≤ x ∧ p.Prime) ∧ p % q = 1 := by
  simp only [apPrimes, mem_filter, mem_Iic, Nat.le_floor_iff hx]

private theorem theta_eq_sum (q : ℕ) (x : ℝ) :
    thetaAP q 1 x = ∑ p ∈ apPrimes q x, Real.log p := by
  simp only [thetaAP, apPrimes, sum_filter]

private theorem predecessor_le {p q r : ℕ} {y : ℝ} (hq : 1 < q)
    (hq2 : (q : ℝ) ^ 2 ≤ y) (hp3 : 3 ≤ p) (hpq : p ≡ 1 [MOD q])
    (hpy : (p : ℝ) ≤ y) (hr : r.Prime) (hr3 : 3 ≤ r) (hst : primeStep r = p) :
    (r : ℝ) ≤ y / q := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  apply (le_div_iff₀ hqR).mpr
  by_cases hd : r ∣ q
  · have hrq : (r : ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_of_dvd hq0 hd)
    exact (mul_le_mul_of_nonneg_right hrq hqR.le).trans (by simpa only [pow_two] using hq2)
  · have hrp : r ∣ p - 1 := by
      rw [← hst]
      exact primeStep_pred_dvd hr hr3
    have hprod : r * q ∣ p - 1 :=
      (hr.coprime_iff_not_dvd.mpr hd).mul_dvd_of_dvd_of_dvd hrp hpq.symm.dvd'
    have hnat : r * q ≤ p :=
      (Nat.le_of_dvd (by omega : 0 < p - 1) hprod).trans (Nat.sub_le _ _)
    exact (show (r : ℝ) * q ≤ (p : ℝ) by exact_mod_cast hnat).trans hpy

/-- In the absence of a root, the Chebyshev increment is bounded by the
number of possible prime predecessors times the largest logarithmic weight. -/
theorem theta_no_root {q : ℕ} (hq : 1 < q) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hq2 : (q : ℝ) ^ 2 ≤ y)
    (hn : ¬ ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD q] ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y) :
    thetaAP q 1 y ≤ thetaAP q 1 x + (Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 := hx0.trans hxy
  let E := apPrimes q y \ apPrimes q x
  have hsub : apPrimes q x ⊆ apPrimes q y := by
    intro p hp
    obtain ⟨⟨hpx, hpr⟩, hmod⟩ := (mem_apPrimes hx0).mp hp
    exact (mem_apPrimes hy0).mpr ⟨⟨hpx.trans hxy, hpr⟩, hmod⟩
  have hcover : E ⊆ (Nat.primesLE ⌊y / q⌋₊).image primeStep := by
    intro p hp
    obtain ⟨hnew, hold⟩ := mem_sdiff.mp hp
    obtain ⟨⟨hpy, hpr⟩, hmod⟩ := (mem_apPrimes hy0).mp hnew
    have hxp : x < (p : ℝ) := lt_of_not_ge fun hpx =>
      hold ((mem_apPrimes hx0).mpr ⟨⟨hpx, hpr⟩, hmod⟩)
    have hp2 : 2 < p := by exact_mod_cast (hx.trans_lt hxp)
    have hp3 : 3 ≤ p := by omega
    have hpq : p ≡ 1 [MOD q] := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq] using hmod
    have hpred : ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ primeStep r = p := by
      by_contra hb
      exact hn ⟨p, ⟨hpr, hp3, hb⟩, hpq, hxp, hpy⟩
    obtain ⟨r, hr, hr3, hst⟩ := hpred
    refine mem_image.mpr ⟨r, Nat.mem_primesLE.mpr ⟨?_, hr⟩, hst⟩
    exact (Nat.le_floor_iff (div_nonneg hy0 (Nat.cast_nonneg q))).mpr
      (predecessor_le hq hq2 hp3 hpq hpy hr hr3 hst)
  have hcard : E.card ≤ Nat.primeCounting ⌊y / q⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact (card_le_card hcover).trans card_image_le
  have hmass : (∑ p ∈ E, Real.log p) ≤ (Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y := by
    calc
      _ ≤ ∑ _p ∈ E, Real.log y := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨⟨hpy, hpr⟩, _⟩ := (mem_apPrimes hy0).mp (mem_sdiff.mp hp).1
        exact Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hpy
      _ = (E.card : ℝ) * Real.log y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.log_nonneg (by linarith))
  rw [theta_eq_sum, theta_eq_sum, ← sum_sdiff hsub, add_comm]
  exact add_le_add le_rfl hmass

end RHRedPrimeRoot
