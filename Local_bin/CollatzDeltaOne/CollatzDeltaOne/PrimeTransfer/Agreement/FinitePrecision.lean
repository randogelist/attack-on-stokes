import CollatzDeltaOne.PrimeTransfer.Agreement.FiniteTest

/-! A quantitative consequence for one cutoff. This does not estimate
the distance between the finite share and its eventual limit. -/
namespace CollatzDeltaOne.PrimeTransfer.Agreement
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000

private lemma exclude_middle {k t : ℝ} (hk : 0 < k)
    (ht : 3/k ≤ t) (h : k * (t - 1/k)^2 ≤ t) : False := by
  have hp := (div_le_iff₀ hk).mp ht
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have he : 2*t ≤ 3*(t-1/k) := by
    have hh : 3/k = 3*(1/k) := by ring
    linarith
  have hf := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) he 2
  nlinarith only [mul_le_mul_of_nonneg_left hf hk.le,
    mul_le_mul_of_nonneg_right hp ht'.le, h, ht']

theorem finite_gap {k X : ℕ} (hk : 1 ≤ k) {Q : Finset ℕ} {y T : ℕ → ℕ}
    (hc : certify k X Q y T = true) :
    share X < 3/k ∨ 1-3/(k:ℝ) < share X := by
  obtain ⟨hx,hw,hg,hh⟩ := read_certificate hk hc
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  by_contra! h
  let t := min (share X) (1-share X)
  have ht : 3/(k:ℝ) ≤ t := le_min h.1 (by linarith [h.2])
  have ht1 : t ≤ share X := min_le_left _ _
  have ht2 : t ≤ 1 - share X := min_le_right _ _
  have hs : share X * (1-share X) ≤ t := by
    unfold t
    apply le_min
    · nlinarith [sq_nonneg (share X)]
    · nlinarith [sq_nonneg (1-share X)]
  have he := obstruction (X := X) (ε := 1/k) (a := t-1/k)
    (by omega) hg (fun q hq => (hh q hq).2)
    (by have : 1/(k:ℝ) ≤ 3/k := by gcongr; norm_num
        linarith) (by linarith) (by linarith)
  exact exclude_middle hk' ht
    ((mul_le_mul_of_nonneg_right hw.le (sq_nonneg _)).trans (he.trans hs))

theorem finite_lower {k X : ℕ} (hk : 1 ≤ k) {Q : Finset ℕ} {y T : ℕ → ℕ}
    (hc : certify k X Q y T = true) {t : ℕ}
    (h : 3*X ≤ k * (witnessed X t).card) : 1 - 3/(k:ℝ) < share X := by
  obtain ⟨hx,_,_,_⟩ := read_certificate hk hc
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  refine (finite_gap hk hc).resolve_left (not_lt.mpr ?_)
  rw [share, div_le_div_iff₀ hk' hx', mul_comm _ (k:ℝ)]
  exact_mod_cast h.trans (Nat.mul_le_mul_left k (FixedNaturalDensity.witnessed_le_count X t))

#print axioms finite_gap
#print axioms finite_lower
end CollatzDeltaOne.PrimeTransfer.Agreement
