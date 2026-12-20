import FRONTIER_WITNESS.Spine.SupplySetup

/-!
Derive the two counting allowances from a translated upper-bound sieve.
The sieve input has no reference to the cell width, the counting allowances,
the successor function, or the choice of prime roots.
-/

noncomputable section
open Filter Finset
namespace FrontierWitness

/-- A weak uniform two-prime sieve in ordinary dyadic intervals.
For the first count the forms in n are q*n+1 and m*(q*n+1)+1.
For the second they are n and q*m*n+1. The factor (1+log L)^2
allows for the exceptional primes dividing q*m, where L = log(2X). -/
def TwoFormSieve : Prop :=
  ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, ∀ h y : ℝ, X ≤ y → y + h ≤ 2 * X →
      X / (Real.log (2 * X))^T ≤ h →
      ∀ q m : ℕ, 0 < q → 0 < m →
        (q : ℝ) * m ≤ (Real.log (2 * X))^T →
        let L := Real.log (2 * X)
        let S := Cell.band q y (y + h)
        let main := C * (1 + Real.log L)^2 * h / ((q : ℝ) * L^2)
        ((Cell.nextPair S m).card : ℝ) ≤ main ∧
          ((Cell.prevPair S q m).card : ℝ) ≤ main * (m : ℝ)⁻¹

namespace Cell

private theorem log_root_bound {z : ℝ} (hz : 0 < z) :
    Real.log z ≤ 2 * Real.sqrt z - 2 := by
  have h := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos hz ((1 : ℝ) / 2))
  rw [Real.log_rpow hz, ← Real.sqrt_eq_rpow] at h
  linarith

/-- Explicitly absorb the squared logarithmic loss and both summation prices. -/
private theorem price_le {C B L t : ℝ} (hC : 0 < C) (hL : 1 ≤ L)
    (hbig : ((8 * C * 64 * (2 * B + 5))^2)^2 ≤ L)
    (ht : 0 ≤ t) (ht' : t ≤ (2 * B + 5) * Real.sqrt L) :
    8 * C * (1 + Real.log L)^2 * t ≤ L := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hs := Real.sqrt_pos.mpr hL0
  have hss := Real.sqrt_pos.mpr hs
  have hlog : 1 + Real.log L ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt L)) := by
    have h1 := Real.log_rpow hL0 ((1 : ℝ) / 2)
    have h2 := Real.log_rpow hs ((1 : ℝ) / 2)
    rw [← Real.sqrt_eq_rpow] at h1 h2
    linarith only [h1, h2, log_root_bound hss]
  have hsq : (1 + Real.log L)^2 ≤ 64 * Real.sqrt (Real.sqrt L) := by
    calc
      _ ≤ (8 * Real.sqrt (Real.sqrt (Real.sqrt L)))^2 :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hL)) hlog 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hss.le] <;> norm_num
  have hc : 8 * C * 64 * (2 * B + 5) ≤ Real.sqrt (Real.sqrt L) :=
    Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le hbig)
  calc
    _ ≤ 8 * C * (64 * Real.sqrt (Real.sqrt L)) * ((2 * B + 5) * Real.sqrt L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) ht' ht (by positivity)
    _ = (8 * C * 64 * (2 * B + 5)) * (Real.sqrt (Real.sqrt L) * Real.sqrt L) := by ring
    _ ≤ Real.sqrt (Real.sqrt L) * (Real.sqrt (Real.sqrt L) * Real.sqrt L) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = L := by rw [← mul_assoc, Real.mul_self_sqrt hs.le, Real.mul_self_sqrt hL0.le]

private theorem pair_cost_le {C B X t : ℝ} {q : ℕ}
    (hx : 1 < X) (hq : 0 < q) (ht : 0 < t)
    (hp : 8 * C * (1 + Real.log (Real.log (2 * X)))^2 * t ≤ Real.log (2 * X)) :
    C * (1 + Real.log (Real.log (2 * X)))^2 * width X B /
      ((q : ℝ) * Real.log (2 * X)^2) ≤ budget X B q / t := by
  have hw := width_pos hx B
  have hl := Real.log_pos (show 1 < 2 * X by linarith)
  unfold budget
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (8 * C * (1 + Real.log (Real.log (2 * X)))^2 * t) *
        (width X B * (q : ℝ) * Real.log (2 * X)) := by ring
    _ ≤ Real.log (2 * X) * (width X B * (q : ℝ) * Real.log (2 * X)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

/-- A factor of 16 at the physical-width comparison also pays for
the reciprocal of the predecessor threshold. -/
private theorem width_lower {X B : ℝ} (hx : 1 < X) (hb : 0 < B)
    (hL : 16 / Real.log 2 ≤ Real.log (2 * X)) :
    16 * (X / (Real.log (2 * X))^(B + 1)) ≤ width X B := by
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hll : Real.log X ≤ Real.log (2 * X) := Real.log_le_log hx0 (by linarith)
  have hp := hl.trans_le hll
  have h16 : 16 / Real.log (2 * X) ≤ Real.log 2 := by
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ h2).mp hL
  have hpow := Real.rpow_le_rpow hl.le hll hb.le
  rw [Real.rpow_add hp, Real.rpow_one]
  calc
    _ = (X / (Real.log (2 * X))^B) * (16 / Real.log (2 * X)) := by
      field_simp <;> ring
    _ ≤ (X / (Real.log X)^B) * Real.log 2 :=
      mul_le_mul (div_le_div_of_nonneg_left hx0.le (by positivity) hpow)
        h16 (by positivity) (by positivity)
    _ = width X B := by unfold width; ring

private theorem backward_le {X B : ℝ} {q : ℕ} (hx : 1 < X) (hq : 0 < q)
    (hw : 16 * (X / (Real.log (2 * X))^(B + 1)) ≤ width X B) :
    (backwardLimit X q (budget X B q) : ℝ) ≤ (Real.log (2 * X))^(B + 2) := by
  have hx0 : 0 < X := by linarith
  have hw0 := width_pos hx B
  have hn := budget_pos hx hq B
  have hl := Real.log_pos (show 1 < 2 * X by linarith)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hw
  calc
    _ ≤ 2 * X / ((q : ℝ) * budget X B q) := Nat.floor_le (by positivity)
    _ = 16 * X * Real.log (2 * X) / width X B := by
      unfold budget
      field_simp <;> ring
    _ ≤ (Real.log (2 * X))^(B + 2) := by
      rw [div_le_iff₀ hw0, show B + 2 = B + 1 + 1 by ring,
        Real.rpow_add hl (B + 1) 1, Real.rpow_one]
      calc
        _ ≤ width X B * (Real.log (2 * X))^(B + 1) * Real.log (2 * X) :=
          mul_le_mul_of_nonneg_right hw hl.le
        _ = _ := by ring

end Cell

open Cell in
/-- Uniform two-form counts imply both local sieve allowances, with all
polylogarithmic parameters fixed before the choice of scale. -/
theorem cellPairSieve_of_twoFormSieve (hs : TwoFormSieve) : CellPairSieve := by
  intro M hm _ A B ha hb
  let T := A + (B + 2)
  obtain ⟨C, hC, hpair⟩ := hs T (by unfold T; linarith)
  let Z := 8 * C * 64 * (2 * B + 5)
  filter_upwards [hpair, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 / Real.log 2)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((Z^2)^2))]
    with X hsx hx h1 h16 hbig
  intro k _ hqA y hy hz
  let L := Real.log (2 * X)
  let q := M^k
  let G := forwardLimit X
  let K := backwardLimit X q (budget X B q)
  have hq : 0 < q := pow_pos hm k
  have hx0 : 0 < X := by linarith
  have hll : Real.log X ≤ L := Real.log_le_log hx0 (by linarith)
  have hL : 1 ≤ L := h1.trans hll
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hw := width_lower hx hb (h16.trans hll)
  have hK : (K : ℝ) ≤ L^(B + 2) := backward_le hx hq hw
  have hG : (G : ℝ) ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg _)
  have hq' : (q : ℝ) ≤ L^A := hqA.trans (Real.rpow_le_rpow (Real.log_pos hx).le hll ha)
  have hsize : X / L^T ≤ width X B := by
    have hu : B + 1 ≤ T := by unfold T; linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hL hu
    exact (div_le_div_of_nonneg_left hx0.le (by positivity) hpow).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 16)).trans hw)
  have hcap (m : ℕ) (hm' : (m : ℝ) ≤ L^(B + 2)) : (q : ℝ) * m ≤ L^T := by
    unfold T
    rw [Real.rpow_add hL0]
    exact mul_le_mul hq' hm' (Nat.cast_nonneg _) (by positivity)
  have hroot : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL
  have hcost (t : ℝ) (ht : 0 < t) (ht' : t ≤ (2 * B + 5) * Real.sqrt L) :
      C * (1 + Real.log L)^2 * width X B / ((q : ℝ) * L^2) ≤ budget X B q / t :=
    pair_cost_le hx hq ht (price_le (B := B) hC hL (hbig.trans hll) ht.le ht')
  constructor
  · intro a ha'
    obtain ⟨ha1, haG⟩ := Finset.mem_Icc.mp ha'
    have hma : (a : ℝ) ≤ (G : ℝ) := by exact_mod_cast haG
    have hpa : (a : ℝ) ≤ L^(B + 2) := by
      refine (hma.trans hG).trans ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    refine (hsx _ _ hy hz hsize q a hq ha1 (hcap a hpa)).1.trans ?_
    apply hcost ((G : ℝ) + 1) (by positivity)
    nlinarith only [hG, hroot, mul_nonneg hb.le (Real.sqrt_nonneg L)]
  · intro m hm'
    obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm'
    have hma : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK
    have hk : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from hm1.trans hmK)
    have hlog : Real.log (K : ℝ) ≤ (B + 2) * Real.log L := by
      rw [← Real.log_rpow hL0]
      exact Real.log_le_log (zero_lt_one.trans_le hk) hK
    have hprice : 1 + Real.log (K : ℝ) ≤ (2 * B + 5) * Real.sqrt L := by
      have hh := mul_le_mul_of_nonneg_left (log_root_bound hL0)
        (show 0 ≤ B + 2 by linarith)
      linarith only [hh, hlog, hroot, hb]
    have hcost' := hcost (1 + Real.log (K : ℝ))
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hk)) hprice
    exact (hsx _ _ hy hz hsize q m hq hm1 (hcap m (hma.trans hK))).2.trans
      (mul_le_mul_of_nonneg_right hcost' (by positivity))

end FrontierWitness
end
