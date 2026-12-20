import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindDisks
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Rational
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Orders

/-!
# WX-02. Circle checks and applications on the original selected carrier

The examples use a disk about zero solely to test the analytic lemma.
The selected applications use the disks inside the open critical strip
from the prefix construction. The selected estimates are explicit inputs.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Circle

open Metric

private theorem single_read {x : ℂ} (hx : x ∈ ball (0 : ℂ) 2) (d : ℕ)
    {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (closedBall 0 2)) :
    read (fun z => (z - x) ^ d * 1) 0 2 q = (d : ℂ) * q x := by
  have ha : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) (closedBall 0 2) := analyticOnNhd_const
  rw [read_remove (by norm_num) hx ha (fun _ _ => one_ne_zero) d hq]
  simp [read, circleIntegral]

/-- Every positive multiplicity is allowed with just one simple target zero. -/
theorem power_pass (d : ℕ) : Pass (fun z => z ^ d) (fun z => z) 0 2 := by
  have hx : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  refine ⟨d, ?_, ?_⟩
  · simpa using single_read hx d (q := fun _ => 1) (differentiableOn_const _)
  · intro k _
    have hq : DifferentiableOn ℂ (fun z : ℂ => z * z ^ k) (closedBall 0 2) :=
      differentiableOn_id.mul (differentiableOn_pow k)
    simpa using single_read hx d hq

private theorem pair_read {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (closedBall 0 2)) :
    read (fun z => (z - 1) * (z + 1)) 0 2 q = q 1 + q (-1) := by
  have hp : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by norm_num [mem_ball]
  have hn : (-1 : ℂ) ∈ ball (0 : ℂ) 2 := by norm_num [mem_ball]
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => z - (-1)) (closedBall 0 2) :=
    fun _ _ => analyticAt_id.sub analyticAt_const
  have hb : ∀ z ∈ sphere (0 : ℂ) 2, z - (-1) ≠ 0 := by
    intro z hz
    refine sub_ne_zero.mpr fun h => ?_
    subst z
    exact (mem_ball.mp hn).ne (mem_sphere.mp hz)
  have he := read_remove (by norm_num) hp ha hb 1 hq
  have hs : read (fun z => z - (-1)) 0 2 q = q (-1) := by
    simpa using single_read hn 1 hq
  rw [hs] at he
  simpa using he

/-- Two simple zeros at ±1. The target z fails at both. Its constant
moment still vanishes, and the next moment detects the failure. -/
theorem cancellation :
    read (fun z => (z - 1) * (z + 1)) 0 2 (fun z => z) = 0 ∧
    read (fun z => (z - 1) * (z + 1)) 0 2 (fun z => z * z) = 2 := by
  constructor
  · rw [pair_read (q := fun z => z) differentiableOn_id]
    norm_num
  · rw [pair_read (q := fun z => z * z) (differentiableOn_id.mul differentiableOn_id)]
    norm_num

#print axioms power_pass
#print axioms cancellation

end Secondgen.Admission.OddURH.WX02.Circle

namespace Secondgen.Admission.OddURH.WX02.Prefix

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

theorem trivial_moments : Moments trivialHeckeSector :=
  (moments_iff _).mpr trivialSector_cover

theorem selected_moment_h2 (h : Moments selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  (moments_iff _).mp h

theorem selected_prefix_h2 (h : Grids selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  (grids_iff _).mp h

def selected_moment_providers
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : Moments selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies where
  hecke := h1
  dedekind := selected_moment_h2 h
  classField := h3

theorem selected_moment_root
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : Moments selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 (selected_moment_h2 h) h3 h4 h5 h6 h7

theorem selected_shared_of_moments
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : Moments selectedFamilies.hecke)
    (lists : WX03.OutsideLevels selectedFamilies.finiteHecke)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders
    (selected_moment_providers h1 h (WX03.remainingProduct lists)) rhoG GI orders

#check @selected_moment_h2
#check @selected_prefix_h2
#check @selected_moment_providers
#check @selected_moment_root
#check @selected_shared_of_moments
#print axioms trivial_moments
#print axioms selected_moment_h2
#print axioms selected_prefix_h2
#print axioms selected_moment_providers
#print axioms selected_moment_root
#print axioms selected_shared_of_moments

end Secondgen.Admission.OddURH.WX02.Prefix

end
