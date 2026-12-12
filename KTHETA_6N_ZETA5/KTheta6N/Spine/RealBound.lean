import KTheta6N.Spine.CLOSE07
import KTheta6N.Spine.CLOSE10
import KTheta6N.Spine.KThetaObligation09
import KTheta6N.Spine.Obligation08_v2
import KTheta6N.Spine.KThetaConfigurationScaledField
import KTheta6N.Spine.KTArchMajorants

/-!
# The strengthened real estimate for the fixed 6n determinant

The final result has one explicit analytic input. The original eleven
affine upper bounds suffice because the scalar estimate has spare margin.
A separate version uses only the potential on the open interval (0,6).
The determinant, the comparison arcs and the scale are those of KTheta.
-/

open Filter KTheta
open scoped BigOperators

namespace KTheta6N
noncomputable section

/-- All indices, including zero, use the same polynomial as the arithmetic part. -/
theorem rawPositive (n : ℕ) : 0 < KTheta.rawValue n :=
  KTheta.Positive.rawValue_pos n

namespace RealEstimate

def level : ℝ := Close10.witnessM - 5483 / 1000000
def energy : ℝ := (3/4 : ℝ) * level - Close10.witnessI
def linearError : ℝ := 172 + 60 * Real.log 2 - 6 * Real.log Real.pi
def potential : ℝ → ℝ :=
  H1CircleAssembly.TotalPotential H1ActualPotential.comparisonPotential

/-- The extra scalar margin covers the difference between 0.005483
and the 0.0055 used by the ten updated tangents. -/
theorem scalar :
    64 * (Stage3.Arch.scaleConstant + energy) ≤ -(24689/625 : ℝ) := by
  have h := Close10.scalar_cap_with_margin
  unfold Phase3.Arch.capEnergy at h
  unfold energy level
  linarith only [h]

theorem tail (t : ℝ) (ht : 6 ≤ t) : potential t + t ≤ level := by
  have h := Obligation09.tail_gap t ht
  change (109/50 - 5/55296 : ℝ) ≤ Close10.witnessM - (potential t + t) at h
  unfold level
  linarith only [h]

open KTheta.TenObligations.O8 in
theorem finiteEndpoints (i : ℕ) (hi : i < 10) :
    tangentA i + tangentB i * knot i ≤ -(1575483/1000000 : ℝ) ∧
    tangentA i + tangentB i * knot (i+1) ≤ -(1575483/1000000 : ℝ) := by
  interval_cases i <;> norm_num [tangentA, tangentB, knot]

open KTheta.TenObligations.O8 in
theorem finalEndpoint :
    tangentA 10 + tangentB 10 * knot 10 ≤ -(1575483/1000000 : ℝ) := by
  norm_num [tangentA, tangentB, knot]

/-- No value at zero is needed since all integration nodes are positive. -/
def CompactCap : Prop := ∀ t : ℝ, 0 < t → t < 6 → potential t ≤ level

/-- The focal coordinate is real on the nonnegative axis. -/
def focal (r t : ℝ) : ℝ := (t^2 + |t^2-r^2|) / r^2

/-- After subtracting the constant offset this expression contains only
real elementary functions and ten fixed masses and radii. -/
def elementary (t : ℝ) : ℝ :=
  2 * (∑ j : Fin 10, MoEnergyAmend.comparisonMass j *
    Real.log (H1EllipseModulus.ellipseF (focal (MoEnergyAmend.comparisonRadius j) t))) +
    (5 * Stage3.Arch.compactJ (1/8) t - Stage3.Arch.compactJ 1 t - 2*Real.pi*t)

theorem arc_real (j : Fin 10) (t : ℝ) :
    H1ActualPotential.arcPotential j (t^2) = H1EnergyScalarBridge.lrad j +
      Real.log (H1EllipseModulus.ellipseF (focal (MoEnergyAmend.comparisonRadius j) t)) := by
  rw [← CLOSE07Transfer.complexArcPotential_of_real,
    CLOSE07Formula.complex_arc_potential_ellipse]
  simp only [H1EllipseDisplacement.focalCoordinate, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
    H1EnergyScalarBridge.lrad, focal]

theorem potential_eq (t : ℝ) (ht : 0 < t) :
    potential t = H1EnergyScalarBridge.offset + elementary t := by
  unfold potential H1CircleAssembly.TotalPotential H1ActualPotential.comparisonPotential
  rw [Stage3.Arch.compactField_eq ht]
  simp only [arc_real, mul_add, Finset.sum_add_distrib]
  unfold H1EnergyScalarBridge.offset elementary
  ring

def ElementaryCap : Prop :=
  ∀ t : ℝ, 0 < t → t < 6 → elementary t ≤ -(1575483/1000000 : ℝ)

theorem compact_iff_elementary : CompactCap ↔ ElementaryCap := by
  constructor
  · intro h t ht ht6
    have hu := h t ht ht6
    rw [potential_eq t ht] at hu
    unfold level Close10.witnessM at hu
    linarith only [hu]
  · intro h t ht ht6
    rw [potential_eq t ht]
    unfold level Close10.witnessM
    linarith only [h t ht ht6]

open KTheta.TenObligations.O8 in
theorem compact_of_envelopes (h : TangentEnvelopeResearch) : CompactCap := by
  intro t ht _ht6
  have heq : level = H1EnergyScalarBridge.offset - (1575483/1000000 : ℝ) := by
    unfold level Close10.witnessM
    ring
  rw [heq]
  rcases knot_cover t ht.le with ⟨i, hi, hl, hr⟩ | hlast
  · have hb := affine_interval_bound
      (fun z => potential z - H1EnergyScalarBridge.offset)
      (tangentA i) (tangentB i) (knot i) (knot (i+1))
      (-(1575483/1000000 : ℝ)) t hl hr
      (h.1 i hi t hl hr) (finiteEndpoints i hi).1 (finiteEndpoints i hi).2
    change potential t - H1EnergyScalarBridge.offset ≤ -(1575483/1000000 : ℝ) at hb
    linarith only [hb]
  · have hb := h.2 t hlast
    change potential t - H1EnergyScalarBridge.offset ≤ tangentA 10 + tangentB 10*t at hb
    have hs := mul_le_mul_of_nonpos_left hlast tail_slope_certificate
    linarith only [hb, hs, finalEndpoint]

theorem pointwise (h : CompactCap) (n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t) :
    8*(n:ℝ)*potential t + t ≤ 8*(n:ℝ)*level + 6 := by
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hK : 0 ≤ 8*(n:ℝ) := by positivity
  rcases lt_or_ge t 6 with hsmall | hlarge
  · have hb := mul_le_mul_of_nonneg_left (h t ht hsmall) hK
    linarith only [hb, hsmall]
  · have hb := mul_le_mul_of_nonneg_left (tail t hlarge) hK
    have he := mul_nonneg (by linarith : 0 ≤ 8*(n:ℝ)-1) ht.le
    ring_nf at hb he ⊢
    linarith only [hb, he]

/-- The coefficient of n log(8n) is kept at 60. All other lower order
terms are assigned to a single real constant independent of n. -/
theorem configurations (h : CompactCap) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Fin (6*n) → ℝ,
      (∀ i, 0 < y i) → Function.Injective y →
      Stage3.Arch.configuration n y ≤
        Real.exp (36*(n:ℝ)^2*Real.log (8*(n:ℝ)) + 64*energy*(n:ℝ)^2 +
          60*(n:ℝ)*Real.log (8*(n:ℝ)) + linearError*(n:ℝ)) *
          ∏ i, Stage3.Arch.envelope n (y i) := by
  have hinter : H1CircleAssembly.CircleInteractionBound
      H1ActualPotential.comparisonPotential Close10.witnessI :=
    CLOSE07.interaction_common_witness
  filter_upwards [hinter, eventually_gt_atTop (0 : ℕ)] with n hV hn
  intro y hy _hinj
  have he : 0 < ∏ i, Stage3.Arch.envelope n (y i) :=
    Finset.prod_pos fun i _ => ConfigurationWeight.envelope_pos n (hy i)
  by_cases hc : 0 < Stage3.Arch.configuration n y
  case neg => exact (le_of_not_gt hc).trans (mul_pos (Real.exp_pos _) he).le
  have hdet : (Matrix.vandermonde fun j => y j ^ 2).det ≠ 0 := by
    intro hz
    simp [Stage3.Arch.configuration, hz] at hc
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x : Fin (6*n) → ℝ := fun i => y i / (8*(n:ℝ))
  have hx : ∀ i, 0 < x i :=
    fun i => div_pos (hy i) (mul_pos (by norm_num) hnR)
  have hyx (i : Fin (6*n)) : 8*(n:ℝ)*x i = y i := by
    dsimp [x]
    field_simp [hnR.ne']
  have hdet' : (Matrix.vandermonde fun j => (8*(n:ℝ)*x j)^2).det ≠ 0 := by
    simpa only [hyx] using hdet
  have hv := hV x hx hdet'
  simp only [hyx] at hv
  have hpt (i : Fin (6*n)) :
      16*(n:ℝ)*H1ActualPotential.comparisonPotential ((x i)^2) +
        (8*(n:ℝ)*Stage3.Arch.compactField (x i) +
          10*Real.log (16*(n:ℝ)) + 10 - 6*(n:ℝ)*Real.log (8*(n:ℝ)) -
          Real.log Real.pi + x i) ≤
      8*(n:ℝ)*level + 6 + 10*Real.log (16*(n:ℝ)) + 10 -
          6*(n:ℝ)*Real.log (8*(n:ℝ)) - Real.log Real.pi := by
    have hp := pointwise h n hn (x i) (hx i)
    unfold potential H1CircleAssembly.TotalPotential at hp
    linear_combination hp
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hs
  have hlog16 : Real.log (16*(n:ℝ)) = Real.log 2 + Real.log (8*(n:ℝ)) := by
    rw [show (16:ℝ)*(n:ℝ) = 2*(8*(n:ℝ)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  apply (div_le_iff₀ he).mp
  apply (Real.log_le_iff_le_exp (div_pos hc he)).mp
  apply (ConfigurationScaledField.configuration_le_scaled_field n hn y hy hc).trans
  unfold energy linearError
  dsimp only [x] at hs hv
  rw [hlog16] at hs ⊢
  linear_combination hs + hv

end RealEstimate

theorem rawRate_of_compact_cap (h : RealEstimate.CompactCap) :
    KTheta.RateUpper (fun n => Real.log (KTheta.rawValue n)) (-(24689/625 : ℝ)) := by
  intro ε hε
  filter_upwards [RealEstimate.configurations h,
    Stage3.Arch.eventually_log_error (60+66) (RealEstimate.linearError+144) ε hε,
    eventually_gt_atTop (0:ℕ)] with n hc he hn
  have hb := Stage3.Arch.log_rawValue_energy_bound n hn
    RealEstimate.energy 60 RealEstimate.linearError hc
  have hs := mul_le_mul_of_nonneg_right RealEstimate.scalar (sq_nonneg (n:ℝ))
  linear_combination hb + he + hs

/-- A direct route using only the elementary real expression for 0 < t < 6. -/
theorem rawRate_of_elementary_cap (h : RealEstimate.ElementaryCap) :
    KTheta.RateUpper (fun n => Real.log (KTheta.rawValue n)) (-(24689/625 : ℝ)) :=
  rawRate_of_compact_cap (RealEstimate.compact_iff_elementary.mpr h)

/-- The original eleven affine bounds remain the only analytic input. -/
theorem rawRate_of_tangent_envelopes
    (h : KTheta.TenObligations.O8.TangentEnvelopeResearch) :
    KTheta.RateUpper (fun n => Real.log (KTheta.rawValue n)) (-(24689/625 : ℝ)) :=
  rawRate_of_compact_cap (RealEstimate.compact_of_envelopes h)

end
end KTheta6N
