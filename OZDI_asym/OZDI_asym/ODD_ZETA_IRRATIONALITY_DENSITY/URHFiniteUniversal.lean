import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFiniteRank
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHFiniteEnergy
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRowTest

/-!
# A finite normalization test for a fixed family of marked zeros

The panel starts at order M. All normalizers needed below order M are
inferred from higher orders. The known positive lower bound keeps the
division continuous even at trial points far from the true samples.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter OZDIAsym.OddDensity
open scoped Topology

def panelWeight (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (1/(6*((k:ℝ)+1))) ‖delta (directRow y) k‖

theorem panelWeight_eq (k : ℕ) : panelWeight centered k = major k := by
  have he : directRow centered = (fun j : ℕ => riemannZeta (3 + 2 * (j:ℂ))) :=
    centered_direct_eq
  rw [panelWeight, he]
  exact max_eq_right (major_lower k)

def panelEnergy (c : ℕ → ℂ) (M : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, (‖c k‖ / panelWeight y k)^2 / Real.sqrt ((k:ℝ)+1)

theorem panelEnergy_eq (c : ℕ → ℂ) (M : ℕ) :
    panelEnergy c M centered = ∑ k ∈ Finset.range M, relativeTerm c k := by
  simp only [panelEnergy, panelWeight_eq, relativeTerm, ratio]

private theorem panelEnergy_continuous (c : ℕ → ℂ) (M : ℕ) :
    Continuous (panelEnergy c M) := by
  unfold panelEnergy
  refine continuous_finsetSum _ fun k _ => ?_
  have hd : Continuous (fun y : ℕ → ℝ => delta (directRow y) k) := by
    unfold delta directRow
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_apply j)))
  have hp : Continuous (fun y => panelWeight y k) := continuous_const.max hd.norm
  have hn (y : ℕ → ℝ) : panelWeight y k ≠ 0 :=
    (lt_of_lt_of_le (by positivity : 0 < 1/(6*((k:ℝ)+1))) (le_max_left _ _)).ne'
  exact ((continuous_const.div hp hn).pow 2).div_const _

def UniformTest (c : ℕ → ℂ) (M : ℕ) (w : ℝ) : Prop :=
  ∃ N : ℕ, M ≤ N ∧ ∀ y, Panel M N y → panelEnergy c M y < w

theorem uniformTest_iff (c : ℕ → ℂ) (M : ℕ) (w : ℝ) :
    UniformTest c M w ↔ (∑ k ∈ Finset.range M, relativeTerm c k) < w := by
  rw [← panelEnergy_eq]
  constructor
  · rintro ⟨N,_,hN⟩
    exact hN _ (centered_panel M N)
  · intro h
    obtain ⟨N,hN⟩ := panel_open M (isOpen_lt (panelEnergy_continuous c M) continuous_const)
      (show panelEnergy c M centered < w from h)
    exact ⟨N+M, by omega, fun y hy => hN y (hy.weaken (by omega))⟩

theorem frequent_uniform_iff (c : ℕ → ℂ) : FrequentTest (UniformTest c) ↔ Cancellation c := by
  have hu : ∀ i, 0 ≤ relativeTerm c i := fun i => by unfold relativeTerm; positivity
  constructor
  · intro h
    have hz : PrefixSmall (fun _ => 0) := fun _ _ => ⟨0, le_rfl, fun _ => by simp⟩
    refine prefix_of_frequent (R := UniformTest c) hu (fun _ => le_rfl) hz ?_ h
    intro M w hw
    have hs := (uniformTest_iff c M w).mp hw
    have h₀ : 0 ≤ ∑ i ∈ Finset.range M, relativeTerm c i := Finset.sum_nonneg fun i _ => hu i
    simp only [Finset.sum_const_zero, add_zero]
    linarith only [hs,h₀]
  · intro h
    apply frequent_of_logLower univ_log_pos
    intro t ht
    obtain ⟨C,hC,hc⟩ := PrefixSmall.all (u := relativeTerm c) h hu t ht
    refine ⟨C+1, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
    intro _
    apply (uniformTest_iff c M _).mpr
    exact (hc M).trans_lt (mul_lt_mul_of_pos_right (lt_add_one C)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) t))

theorem uniform_iff_rows (c : ℕ → ℂ) :
    FrequentTest (UniformTest c) ↔ FrequentTest (RowTest c) :=
  (frequent_uniform_iff c).trans (frequent_row_iff c).symm

theorem rh_of_high_panels (h : FrequentTest (fun M => guaranteed M M)) :
    RiemannHypothesis := by
  have he : (fun M => guaranteed M M) = guaranteed 0 := by
    funext M w
    exact propext ((guaranteed_iff M M w).trans (guaranteed_iff 0 M w).symm)
  rw [he] at h
  exact rh_of_guaranteed 0 h

theorem primitive_grh_of_panels
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → FrequentTest (UniformTest (delta (samples χ.LFunction)))) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        χ.LFunction s = 0 → s.re = (1:ℝ)/2 :=
  primitive_grh_of_cancellation fun N _ χ hp => (frequent_uniform_iff _).mp (h N χ hp)

theorem universal_of_panels {ι : Type} (marked : ι → ℂ → Prop)
    {A : Type} (F : A → ℂ → ℂ)
    (hi : ∀ a, HasInverseSeries (F a))
    (hn : ∀ a (s : ℂ), 1 < s.re → F a s ≠ 0)
    (hd : ∀ a (s : ℂ), 1/2 < s.re → s ≠ 1 → DifferentiableAt ℂ (F a) s)
    (cover : ∀ i s, marked i s → ∃ a b t,
      s ≠ 1 ∧ t ≠ 1 ∧ F a s = 0 ∧ F b t = 0 ∧ t.re = 1 - s.re)
    (h : ∀ a, FrequentTest (UniformTest (delta (samples (F a))))) :
    ∀ i s, marked i s → s.re = (1:ℝ)/2 :=
  universal_of_cancellation marked F hi hn hd cover fun a =>
    (frequent_uniform_iff _).mp (h a)


open Anchored

theorem finite_exclusion_iff (k : ℕ) :
    OutsideQ (Z k) ↔ ∀ q : ℚ, ∃ N : ℕ, k < N ∧ ∀ x : Fin N → ℝ,
      Panel (k+1) N (zeroExtend x) → 1 + zeroExtend x k ≠ (q:ℝ) := by
  rw [panel_irrational_iff (k+1) k]
  constructor
  · intro h q
    obtain ⟨N,hN⟩ := h q
    exact ⟨N+k+1, by omega, fun _ hx => hN _ (hx.weaken (by omega))⟩
  · intro h q
    obtain ⟨N,hk,hN⟩ := h q
    refine ⟨N,fun y hy => ?_⟩
    simpa only [zeroExtend, dif_pos hk] using hN (fun i => y i.val) hy.truncate

#print axioms nonneg_half_unique
#print axioms bounded_tail_iff
#print axioms tail_data_iff
#print axioms common_half_rows
#print axioms panel_open
#print axioms panel_finite_ne_iff
#print axioms finite_exclusion_iff
#print axioms panel_free_iff
#print axioms guaranteed_fin_iff
#print axioms frequent_guaranteed_iff
#print axioms rh_of_high_panels
#print axioms uniformTest_iff
#print axioms uniform_iff_rows
#print axioms primitive_grh_of_panels
#print axioms universal_of_panels

end Secondgen.Admission.OddURH

end
