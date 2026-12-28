import Ramanujanse.T3Liouville.Converse.Spine.Chain
import Ramanujanse.T3Liouville.Converse.Spine.Resolvent

/-! Any one of the static certificates forces failure of regularity.
The added kinetic energy covers all high-production times. At negative
production the gate is already one. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open MethbokeAddon.WeakFouriermanB AttackOnStokes.XRegular

namespace T3Liouville.Converse

def price (ν δ : ℝ) : ℝ := galerkinEnstrophyConstant / (ν ^ 4 * δ)

theorem price_pos {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) : 0 < price ν δ :=
  div_pos galerkinEnstrophyConstant_pos (mul_pos (pow_pos hν 4) hδ)

variable (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)

def corrected (c δ : ℝ) (P : Poly Axis) (s : ℝ) : ℝ :=
  gauged ν hν a n c P s +
    price ν δ * coefficientEnergy (n+1) (state ν hν a n s)

theorem corrected_right {R δ c p : ℝ} {P : Poly Axis}
    (hδ : 0 < δ) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hx : (native ν).ball0 n R (state ν hν a n 0))
    (hP : Certificate ν c p δ R n P) (t : ℝ) (ht : 0 ≤ t) :
    ∃ d : ℝ, HasDerivWithinAt (corrected ν hν a n c δ P) d (Ici 0) t ∧
      d ≤ discount n * weight52 (level n (state ν hν a n t)) *
        corrected ν hν a n c δ P t - 1 := by
  let x := state ν hν a n t
  let g := level n x
  let D := coefficientDissipation (n+1) x
  have hg : 1 ≤ g := one_le_level _ _
  have hD : 0 ≤ D := coefficientDissipation_nonneg _ _
  have hz : coefficientEnstrophyRate ν (n+1) x ≤
      galerkinEnstrophyConstant / ν ^ 3 * D ^ 3 :=
    (le_add_of_nonneg_right
      (mul_nonneg hν.le (coefficientLaplacianSquare_nonneg (n+1) x))).trans
        (galerkin_local_cubic_inequality ν hν a.val (n+1) (canonicalFamily ν hν a n) t ht)
  have he : 1 ≤ slowGate δ (production ν n x) + price ν δ * (2 * ν * D) :=
    gate_energy hν hδ galerkinEnstrophyConstant_pos hD
      (production_cap hD (div_nonneg galerkinEnstrophyConstant_pos.le (pow_nonneg hν.le _)) hz)
  obtain ⟨d, hd, heq⟩ := gauge_right ν hν a n c P t ht
  have htest := hP x (stay_in_ball ν hν a n hx t ht)
  have hl : slowGate δ (production ν n x) ≤
      discount n * weight52 g * gauged ν hν a n c P t - d := by
    refine le_trans ?_ heq.symm.le
    have hn := slowGate_nonneg δ (production ν n x)
    exact (le_mul_of_one_le_left hn (Real.one_le_rpow hg hp)).trans
      (htest.le.trans (le_mul_of_one_le_left
        ((mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hg) p) hn).trans htest.le)
        (Real.one_le_rpow hg hc)))
  have heD := ((canonicalFamily ν hν a n).coefficientEnergy_identity ht).const_mul (price ν δ)
  refine ⟨_, hd.add heD, ?_⟩
  have hge : gauged ν hν a n c P t ≤ corrected ν hν a n c δ P t :=
    le_add_of_nonneg_right (mul_nonneg (price_pos hν hδ).le (coefficientEnergy_nonneg _ _))
  have hmul := mul_le_mul_of_nonneg_left hge
    (mul_pos (discount_pos n) (weight52_pos (zero_lt_one.trans_le hg))).le
  change d + price ν δ * (-2 * ν * D) ≤
    discount n * weight52 g * corrected ν hν a n c δ P t - 1
  linarith only [he, hl, hmul]

theorem corrected_large {R δ c p H : ℝ} {P : Poly Axis}
    (hδ : 0 < δ) (hc : 0 ≤ c) (hp : 0 ≤ p) (hH : 1 ≤ H)
    (hx : (native ν).ball0 n R (state ν hν a n 0))
    (hb : ∀ t : ℝ, 0 ≤ t → level n (state ν hν a n t) ≤ H)
    (hP : Certificate ν c p δ R n P)
    (hsmall : discount n * weight52 H * (H ^ c + price ν δ * R ^ 2) < 1) :
    1 ≤ P.eval (readAxis (state ν hν a n 0)) := by
  let K := H ^ c + price ν δ * R ^ 2
  let y := corrected ν hν a n c δ P
  have hH0 := zero_lt_one.trans_le hH
  have hk : 0 ≤ K := add_nonneg (Real.rpow_nonneg hH0.le _)
    (mul_nonneg (price_pos hν hδ).le (sq_nonneg _))
  obtain ⟨J, hJ, hj⟩ := test_bounded ν hν a n P
  have hy : ∀ t : ℝ, 0 ≤ t → -(H ^ c * J) ≤ y t := by
    intro t ht
    have hg := one_le_level n (state ν hν a n t)
    have hbound : |gauged ν hν a n c P t| ≤ H ^ c * J := by
      unfold gauged
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hg) c)]
      exact mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans hg) (hb t ht) hc)
        (hj t ht) (abs_nonneg _) (Real.rpow_nonneg hH0.le _)
    exact (abs_le.mp hbound).1.trans
      (le_add_of_nonneg_right (mul_nonneg (price_pos hν hδ).le (coefficientEnergy_nonneg _ _)))
  have hstart : K < y 0 := by
    have hlo := (neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg hH0.le c) hJ)).trans hk
    refine forced_above hlo (sub_pos.mpr hsmall) hy ?_ 0 le_rfl
    intro t ht
    obtain ⟨d, hd, hle⟩ := corrected_right ν hν a n hδ hc hp hx hP t ht
    refine ⟨d, hd, fun hyt => ?_⟩
    rw [neg_sub]
    let g := level n (state ν hν a n t)
    have hg := zero_lt_one.trans_le (one_le_level n (state ν hν a n t))
    have hw : weight52 g ≤ weight52 H :=
      mul_le_mul (pow_le_pow_left₀ hg.le (hb t ht) 2)
        (Real.sqrt_le_sqrt (hb t ht)) (Real.sqrt_nonneg _) (sq_nonneg _)
    exact hle.trans (sub_le_sub_right (show discount n * weight52 g * y t ≤
      discount n * weight52 H * K from
      (mul_le_mul_of_nonneg_left hyt (mul_pos (discount_pos n) (weight52_pos hg)).le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (discount_pos n).le) hk)) 1)
  apply le_of_not_gt
  intro hlow
  apply not_le_of_gt hstart
  have hbase := zero_le_one.trans (one_le_level n (state ν hν a n 0))
  have he : coefficientEnergy (n+1) (state ν hν a n 0) ≤ R ^ 2 := hx.2
  exact add_le_add
    ((mul_le_of_le_one_right (Real.rpow_nonneg hbase c) hlow.le).trans
      (Real.rpow_le_rpow hbase (hb 0 le_rfl) hc))
    (mul_le_mul_of_nonneg_left he (price_pos hν hδ).le)

include hν in
theorem static_excludes_nse {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (ht : StaticTest ν c p) : ¬ NSE_B ν := by
  intro hnse
  obtain ⟨R, m, hR, hm, hall⟩ := ht
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  let δ := 1 / (m : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨M, hM, hbound⟩ := uniform_diss ν hν hnse R hr
  let H := 1 + M / 2
  have hH : 1 ≤ H := le_add_of_nonneg_right (half_pos hM).le
  let K := H ^ c + price ν δ * (R : ℝ)^2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (discount_small (weight52 H * K))
  obtain ⟨k, hk, x, P, hx, hi, hinit, hP⟩ := hall N
  obtain ⟨b, hb⟩ := realize_phase ν hν (n := k) (x := x) hx
  have hi' : canonicalD ν hν b k 0 ≤ (R : ℝ)^2 := by
    change coefficientDissipation (k+1) (state ν hν b k 0) ≤ _
    rw [hb]
    exact hi.le
  have hu : ∀ t : ℝ, 0 ≤ t → level k (state ν hν b k t) ≤ H := by
    intro t ht
    exact add_le_add (le_refl (1 : ℝ))
      (div_le_div_of_nonneg_right (hbound b k hi' t ht) (by norm_num : (0 : ℝ) ≤ 2))
  have hball : (native ν).ball0 k (R : ℝ) (state ν hν b k 0) :=
    ball1_to_ball0 ν ⟨state_phase ν hν b k 0 le_rfl, hi'⟩
  have hs : discount k * weight52 H * K < 1 := by
    rw [mul_assoc]
    exact hN k hk
  have hlo := corrected_large ν hν b k hδ hc hp hH hball hu hP hs
  rw [hb] at hlo
  exact not_lt_of_ge hlo hinit

end T3Liouville.Converse
end
