import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.Readings
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp

/-! BX37, equation (84). From a dyadic frequency law and the bounded
sampling error (22), obtain the linear energy limit for the binary input. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross
open Filter Topology

def sampled (rank : ℕ → ℕ) (D : LocationData) (l : ℕ) : ℝ :=
  if frame D.rows l (rank l) then 1 else 0

def tape (rank : ℕ → ℕ) (D : LocationData) : ℕ → ℂ
  | 0 => 0
  | l+1 => (sampled rank D l : ℂ)

theorem tape_mean (rank : ℕ → ℕ) (D : LocationData)
    (hf : HeatFrequencies rank (fun _ => 0) rankWeight) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ l ∈ Finset.range N, sampled rank D l)
      atTop (𝓝 (baseMass D.flags)) := by
  let f : ℕ → Bool := fun _ => false
  have hn : ∀ l, 0 ≤ sampled rank D l ∧ sampled rank D l ≤ 3 := by
    intro l
    unfold sampled
    split <;> norm_num
  have he : ∀ l, heatMoving rank D.rows f f l = sampled rank D l := by
    intro l
    change heatCost f f (rank l) (frame D.rows l (rank l)) = sampled rank D l
    cases h : frame D.rows l (rank l) <;> simp [sampled, h, heatCost]
  have hb : ∀ᶠ l in atTop, heatMoving rank D.rows f f l ≤ sampled rank D l ∧
      sampled rank D l ≤ max (heatMoving rank D.rows f f l) 0 :=
    Eventually.of_forall fun l => by rw [he]; exact ⟨le_rfl, le_max_left _ _⟩
  have ht := observed_moment D rank (fun _ => 0) (sampled rank D) (fun _ => 0)
    f f 1 one_pos hf hn (by simp) hb
  unfold heatMean at ht
  simpa [rankTerm, rankLevel, baseMass] using ht

def dyadicNorm (a : ℕ → ℂ) (N : ℕ) : ℝ :=
  ‖transform a (Complex.I * (dyad N : ℂ)) 0 1‖

theorem energy_of_mean (a : ℕ → ℂ) {c : ℝ}
    (h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * dyadicNorm a N) atTop (𝓝 c)) :
    Tendsto (fun X : ℕ => sampleEnergy a X / (X : ℝ)) atTop (𝓝 (c ^ 2)) := by
  let term (N : ℕ) := if N = 0 then 0 else dyadicNorm a N ^ 2 / ((N : ℝ) * (N + 1))
  have hr : Tendsto (fun N : ℕ => 1 + (N : ℝ)⁻¹) atTop (𝓝 (1 + (0 : ℝ))) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have ht := (h.pow 2).div hr (by norm_num)
  rw [add_zero, div_one] at ht
  have hs : Tendsto term atTop (𝓝 (c ^ 2)) := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hp : (0 : ℝ) < N := by exact_mod_cast hN
    change (((N : ℝ)⁻¹ * dyadicNorm a N)^2) / (1 + (N : ℝ)⁻¹) = term N
    simp only [term, if_neg hN.ne']
    field_simp <;> ring
  simpa only [term, sampleEnergy, dyadicNorm, div_eq_inv_mul] using hs.cesaro

theorem tape_energy (rank : ℕ → ℕ) (D : LocationData)
    (hf : HeatFrequencies rank (fun _ => 0) rankWeight)
    (hs : ∀ N : ℕ, |dyadicNorm (tape rank D) N -
      ∑ l ∈ Finset.range N, sampled rank D l| ≤ 3) :
    Tendsto (fun X : ℕ => sampleEnergy (tape rank D) X / (X : ℝ))
      atTop (𝓝 (baseMass D.flags ^ 2)) := by
  apply energy_of_mean
  have hm := tape_mean rank D hf
  let d (N : ℕ) := dyadicNorm (tape rank D) N - ∑ l ∈ Finset.range N, sampled rank D l
  have ht : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * 3) atTop (𝓝 0) := by
    simpa only [div_eq_inv_mul] using tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)
  have hz : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * d N) atTop (𝓝 0) := by
    have hn := ht.neg
    rw [neg_zero] at hn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hn ht ?_ ?_
    · intro N
      change -((N : ℝ)⁻¹ * 3) ≤ (N : ℝ)⁻¹ * d N
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hs N)).1 (by positivity)
    · intro N
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hs N)).2 (by positivity)
  have hh := hz.add hm
  rw [zero_add] at hh
  simpa only [d, mul_sub, sub_add_cancel] using hh

end EmporerAllDimensions.HerglotzDynamics.Cross
end
