import CollatzDeltaOne.PrimeTransfer.Frontier14.Pieces
import CollatzDeltaOne.PrimeTransfer.Prices.IntervalTransfer

/-!
Count odd starts that satisfy both deadlines on their first visit to 1.
The local payments follow the format of Rahil Banthia's direct_count
(D37DeltaWeightDirect, collatz-density-local, Apache 2.0,
4054f88bfe7775b873b2da95805eb8a397bfb1f9). They remain explicit inputs.
The density argument needs payments only at large cutoffs. The separate
bridge is needed for the assertion at every cutoff starting at four.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Timed
open Filter Finset Topology
open CollatzAP (orbit)
open Prices.Intervals (fast D normalized interval_limit)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def mass : ℝ := 10.4036486827 / 2^37600

/-- At each large cutoff, each receiver supplies a finite set of starts
with both deadlines. Distinctness across receivers will follow from the
orbit condition. -/
def Paid (R : Finset ℕ) : Prop :=
  ∀ t ∈ R, ∀ N : ℕ, 2^364514 ≤ N → 2^300000*t ≤ N →
    ∃ U : Finset ℕ, 6*N ≤ 5*(2^120*t)*U.card ∧ U ⊆ fast N ∧
      ∀ x ∈ U, ∃ k, orbit k x = t

/-- At a single cutoff, sum the local payments. The reciprocal mass
is kept symbolic so this lemma also applies to other receiver sets. -/
theorem collect {N : ℕ} {R : Finset ℕ}
    (hsep : ∀ t ∈ R, ∀ u ∈ R, ∀ k, orbit k t = u → t = u)
    (hpos : ∀ t ∈ R, 0 < t)
    (hpaid : ∀ t ∈ R, ∃ U : Finset ℕ,
      6*N ≤ 5*(2^120*t)*U.card ∧ U ⊆ fast N ∧ ∀ x ∈ U, ∃ k, orbit k x = t) :
    6*(N:ℝ)/(5*2^120) * Prices.reciprocal R ≤ (D N : ℝ) := by
  choose! U hU using hpaid
  have hd := disjoint_pieces hsep U (fun t ht => (hU t ht).2.2)
  have sub : R.biUnion U ⊆ fast N := by
    intro x hx
    obtain ⟨t,ht,hu⟩ := mem_biUnion.mp hx
    exact (hU t ht).2.1 hu
  have piece (t : ℕ) (ht : t ∈ R) :
      6*(N:ℝ)/(5*2^120) * (t:ℝ)⁻¹ ≤ ((U t).card:ℝ) := by
    have hp : (0:ℝ) < t := Nat.cast_pos.mpr (hpos t ht)
    have hc : 6*(N:ℝ) ≤ 5*(2^120*(t:ℝ))*((U t).card:ℝ) := by
      exact_mod_cast (hU t ht).1
    rw [← div_eq_mul_inv, div_le_iff₀ hp, div_le_iff₀ (by positivity)]
    exact hc.trans_eq (by ac_rfl)
  unfold Prices.reciprocal
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ R, ((U t).card:ℝ) := sum_le_sum piece
    _ = ∑ _x ∈ R.biUnion U, (1:ℝ) := by
      rw [sum_biUnion hd]
      simp only [sum_const, nsmul_eq_mul, mul_one]
    _ = ((R.biUnion U).card:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (D N : ℝ) := Nat.cast_le.mpr (card_le_card sub)

/-- Cancel the large common factor z before comparing coefficients. -/
private theorem long_ratio {z n : ℝ} (hz : 0 < z) (hn : 0 < n) :
    1.5605473023*n/(z*2^117) < 6*n/(5*2^120) * (10.4036486827/z) := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (1.5605473023*5*2^120)*(n*z) := by ac_rfl
    _ < (6*10.4036486827*2^117)*(n*z) :=
      mul_lt_mul_of_pos_right (by norm_num) (mul_pos hn hz)
    _ = _ := by ac_rfl

theorem large {R : Finset ℕ}
    (hsep : ∀ t ∈ R, ∀ u ∈ R, ∀ k, orbit k t = u → t = u)
    (hht : ∀ t ∈ R, 2^64124 ≤ t ∧ t < 2^64513)
    (hm : mass ≤ Prices.reciprocal R) (hp : Paid R)
    {N : ℕ} (hn : 2^364514 ≤ N) :
    1.5605473023 * (N:ℝ) / 2^37717 < D N := by
  have ht (t : ℕ) (h : t ∈ R) : 0 < t :=
    lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^64124) (hht t h).1
  have gap (t : ℕ) (h : t ∈ R) : 2^300000*t ≤ N := by
    apply le_trans (Nat.mul_le_mul_left (2^300000) (hht t h).2.le)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by decide : 300000+64513 ≤ 364514)).trans hn
  have pay := collect (N := N) hsep ht (fun t h => hp t h N hn (gap t h))
  have pos : (0:ℝ) < N := Nat.cast_pos.mpr
    (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^364514) hn)
  rw [show (2:ℝ)^37717 = 2^37600 * 2^117 from pow_add 2 37600 117]
  exact (long_ratio (z := 2^37600) (by positivity) pos).trans_le
    ((mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 6*(N:ℝ)/(5*2^120))).trans pay)

theorem eventual {R : Finset ℕ}
    (hsep : ∀ t ∈ R, ∀ u ∈ R, ∀ k, orbit k t = u → t = u)
    (hht : ∀ t ∈ R, 2^64124 ≤ t ∧ t < 2^64513)
    (hm : mass ≤ Prices.reciprocal R) (hp : Paid R) :
    ∀ᶠ N : ℕ in atTop, 1.5605473023 * (N:ℝ) / 2^37717 < D N := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^364514)] with N hn
  exact large hsep hht hm hp hn

/-- An eventual interval estimate suffices. Specialize at multiples
of six and use the inclusive ordinary share limit. -/
theorem of_eventual {δ a : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    (h : ∀ᶠ N : ℕ in atTop, a * N ≤ (D N : ℝ)) : 3 * a ≤ δ := by
  have ht : Tendsto (fun n : ℕ => 6*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 6*n by omega) tendsto_id
  apply ge_of_tendsto (interval_limit hd)
  filter_upwards [ht.eventually h, eventually_gt_atTop (0:ℕ)] with n hc hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine le_trans ?_ (normalized hn)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  rw [le_div_iff₀ (by positivity)]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc

/-- The factor three comes from the odd count between 2n and 6n. -/
theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) {R : Finset ℕ}
    (hsep : ∀ t ∈ R, ∀ u ∈ R, ∀ k, orbit k t = u → t = u)
    (hht : ∀ t ∈ R, 2^64124 ≤ t ∧ t < 2^64513)
    (hm : mass ≤ Prices.reciprocal R) (hp : Paid R) :
    3 * 1.5605473023 / 2^37717 ≤ δ := by
  rw [mul_div_assoc]
  apply of_eventual hd
  filter_upwards [eventual hsep hht hm hp] with N hn
  rw [div_mul_eq_mul_div]
  exact hn.le

/-- The extra finite input is confined to the short range. -/
def Bridge : Prop :=
  ∀ N : ℕ, 4 ≤ N → N ≤ 2^364514 → N ≤ 2^37716 * D N

/-- Specialize an interpolation estimate of the form D37DeltaIceOne.bridge. -/
theorem bridge_of_interpolation
    (h : ∀ A Z N : ℕ, 3 ≤ A → 4 ≤ N → 12*Z+1143 ≤ 127*A →
      N ≤ 2^Z → N ≤ 2^A * D N) : Bridge :=
  fun N hn hs => h 37716 364514 N (by decide) hn (by decide) hs

private theorem short_ratio {z n : ℝ} (hz : 0 < z) (hn : 0 < n) :
    1.5605473023*n/(z*2) < n/z := by
  rw [div_lt_div_iff₀ (by positivity) hz]
  calc
    _ = 1.5605473023*(n*z) := mul_assoc _ _ _
    _ < 2*(n*z) := mul_lt_mul_of_pos_right (by norm_num) (mul_pos hn hz)
    _ = _ := by ac_rfl

/-- At small cutoffs the bridge gives the larger coefficient two in
units of 2⁻³⁷⁷¹⁷. The general timed estimate controls the remaining range. -/
theorem bound {R : Finset ℕ}
    (hsep : ∀ t ∈ R, ∀ u ∈ R, ∀ k, orbit k t = u → t = u)
    (hht : ∀ t ∈ R, 2^64124 ≤ t ∧ t < 2^64513)
    (hm : mass ≤ Prices.reciprocal R) (hp : Paid R) (hb : Bridge)
    (N : ℕ) (hn : 4 ≤ N) : 1.5605473023 * (N:ℝ) / 2^37717 < D N := by
  rcases le_total N (2^364514) with hs | hl
  · have hc : (N:ℝ) ≤ 2^37716 * (D N:ℝ) := by exact_mod_cast hb N hn hs
    have hpos : (0:ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 4) hn)
    rw [show (2:ℝ)^37717 = 2^37716 * 2 from pow_succ 2 37716]
    apply (short_ratio (z := 2^37716) (by positivity) hpos).trans_le
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact hc
  · exact large hsep hht hm hp hl

end CollatzDeltaOne.PrimeTransfer.Frontier14.Timed
end
