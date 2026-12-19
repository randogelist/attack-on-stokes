import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindBoxes
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekind
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHField

/-!
# WX-02. Comparing the grid and Euler hypotheses

The main grid theorem is independent of the Euler construction. This
file imports both, to compare their strength on the strip-family signature.
The examples leave the selected family unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02

open Filter TheEndOfRH
open scoped Classical Topology

theorem EulerRealization.grids {H : StripLFamily} (h : EulerRealization H) :
    EventualGridMatches H :=
  eventual_grids_of_cover ((literalCover_iff_trivialSector H).mpr h.sector)

namespace GridScope

/-- Retain all literal values on the strip and put zero everywhere else. -/
def restricted : StripLFamily where
  Object := LiteralDedekindValue
  value := fun d s => if InCriticalStrip s then d.val s else 0
  holomorphic := by
    intro d
    exact (trivialHeckeSector.holomorphic d).congr fun _ hs => if_pos hs
  nonzero := by
    intro d
    obtain ⟨s, hs, hn⟩ := trivialHeckeSector.nonzero d
    exact ⟨s, hs, by rw [if_pos hs]; exact hn⟩

theorem restricted_grids : EventualGridMatches restricted := by
  apply eventual_grids_of_cover
  intro d s hz
  change LiteralDedekindValue at d
  change InCriticalStrip s ∧ d.val s = 0 at hz
  refine ⟨d, hz.1, ?_⟩
  change (if InCriticalStrip s then d.val s else 0) = 0
  exact (if_pos hz.1).trans hz.2

/-- The given total values cannot be holomorphic on a connected open
set containing the strip and 2. They vanish in a neighborhood of 2. -/
theorem no_link (L : restricted.Object) {U : Set ℂ} (ho : IsOpen U)
    (hc : IsPreconnected U) (ht : (2 : ℂ) ∈ U) (hs : Grid.strip ⊆ U) :
    ¬ DifferentiableOn ℂ (restricted.value L) U := by
  intro hd
  have he : restricted.value L =ᶠ[𝓝 (2 : ℂ)] 0 := by
    have hr : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hr.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with z hz
    have hn : ¬ InCriticalStrip z := fun h => (show 1 < z.re from hz).not_ge h.2.le
    exact if_neg hn
  have hall := (hd.analyticOnNhd ho).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ht he
  obtain ⟨s, hstrip, hn⟩ := restricted.nonzero L
  exact hn (hall (hs hstrip))

theorem restricted_no_euler : ¬ EulerRealization restricted := by
  intro h
  let D : DedekindContinuation ℚ := {
    value := riemannZeta
    holomorphic := fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    euler_agreement := fun _ hs => (dedekind_degree_one (K := ℚ) (by simp) hs).symm }
  obtain ⟨Q, U, ho, hc, ht, _, hs, A, hd, he⟩ := h ℚ ⟨D⟩
  obtain ⟨_, L, hL, _⟩ := he.exists
  exact no_link L ho hc ht hs (hd L hL)

/-- A changing singleton passes on every point for every source
function. None of the underlying constant objects has a zero. -/
def small (n : ℕ) : ℂ := ↑(((n : ℝ) + 1)⁻¹)

theorem small_ne (n : ℕ) : small n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))

def constants : StripLFamily where
  Object := ℕ
  value := fun n _ => small n
  holomorphic := fun _ => differentiableOn_const _
  nonzero := fun n => ⟨1/2, by norm_num [InCriticalStrip], small_ne n⟩

theorem moving_passes (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    Grid.Test f constants {n} n z := by
  intro _
  refine ⟨n, Finset.mem_singleton_self _, ?_⟩
  have hp : 0 < (n : ℝ) + 1 := by positivity
  change Real.log ((n : ℝ) + 2) * ‖small n‖ ≤ 1
  rw [small, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    ← div_eq_mul_inv, div_le_iff₀ hp, one_mul]
  linarith [Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) + 2 by positivity)]

/-- A single linear test function exhibits the false positive without
assuming any theorem about the existence of zeta zeros. -/
theorem fixed_fails :
    ¬ Grid.Frequent (fun z => z - 1/2) constants (Grid.boxMesh 3 le_rfl) := by
  intro h
  have hx : (1 : ℂ) / 2 ∈ Grid.box 3 := by
    change ((1 : ℂ) / 2).re ∈ Set.Icc (1 / (3 : ℝ)) (1 - 1 / 3) ∧
      ((1 : ℂ) / 2).im ∈ Set.Icc (-(3 : ℝ)) 3
    norm_num [Set.mem_Icc]
  have hd : DifferentiableAt ℂ (fun z : ℂ => z - 1/2) (1/2) :=
    differentiableAt_id.sub (differentiableAt_const _)
  obtain ⟨n, hn⟩ := h.witness (Grid.box_subset le_rfl) hx hd (sub_self _)
  exact small_ne n hn

end GridScope

#print axioms EulerRealization.grids
#print axioms GridScope.restricted_grids
#print axioms GridScope.restricted_no_euler
#print axioms GridScope.moving_passes
#print axioms GridScope.fixed_fails

end Secondgen.Admission.OddURH.WX02

end
