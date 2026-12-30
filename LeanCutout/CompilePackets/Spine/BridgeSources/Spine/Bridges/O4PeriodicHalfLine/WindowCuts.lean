import StrongMeasuremanGlobalForcing
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Contractive restrictions of the data and forcing on nested time intervals. -/
namespace AttackOnStokes.Bridges.O4PeriodicHalfLine
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def horizon (n : ℕ) : ℝ := (n : ℝ) + 1
theorem horizon_pos (n : ℕ) : 0 < horizon n :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos

theorem horizon_mono : Monotone horizon := by
  intro i j h
  unfold horizon
  exact add_le_add (Nat.cast_le.mpr h) le_rfl

namespace Windows

theorem window_le {S T : ℝ} (ht : S ≤ T) :
    volume.restrict (Icc 0 S) ≤ volume.restrict (Icc 0 T) :=
  Measure.restrict_mono_set _ (Icc_subset_Icc_right ht)

section Cuts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ η : Measure ℝ}

/-- Use the canonical change of measure at multiplicative constant one. -/
private theorem measure_le_one_smul (h : η ≤ μ) : η ≤ (1 : ℝ≥0∞) • μ := by
  rw [one_smul]
  exact h

private def lpCut (h : η ≤ μ) : Lp E 2 μ →L[ℝ] Lp E 2 η :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (measure_le_one_smul h)

private theorem lpCut_ae (h : η ≤ μ) (f : Lp E 2 μ) :
    (lpCut h f : ℝ → E) =ᵐ[η] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (measure_le_one_smul h) f

private theorem lpCut_bound (h : η ≤ μ) (f : Lp E 2 μ) :
    ‖lpCut h f‖ ≤ ‖f‖ := by
  have hop : ‖lpCut (E := E) h‖ ≤ 1 := by
    have hnorm := Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2)
      ENNReal.one_ne_top (measure_le_one_smul h)
    exact hnorm.trans_eq (by rw [ENNReal.toReal_one, Real.one_rpow])
  exact ((lpCut (E := E) h).le_of_opNorm_le hop f).trans_eq (one_mul ‖f‖)

private def coordinateCut (h : η ≤ μ) :
    WithLp 2 (E × Lp E 2 μ) →L[ℝ] WithLp 2 (E × Lp E 2 η) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E (Lp E 2 η)).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ E (Lp E 2 μ)).prod
      ((lpCut (E := E) h).comp (WithLp.sndL 2 ℝ E (Lp E 2 μ))))

private theorem coordinateCut_ae (h : η ≤ μ) (x : WithLp 2 (E × Lp E 2 μ)) :
    ((coordinateCut h x).snd : ℝ → E) =ᵐ[η] x.snd := lpCut_ae h x.snd

private theorem coordinateCut_bound (h : η ≤ μ) (x : WithLp 2 (E × Lp E 2 μ)) :
    ‖coordinateCut h x‖ ≤ ‖x‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg x)
  have hs := pow_le_pow_left₀ (norm_nonneg _) (lpCut_bound h x.snd) 2
  calc
    ‖coordinateCut h x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖lpCut h x.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (coordinateCut h x)
    _ ≤ ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := add_le_add le_rfl hs
    _ = ‖x‖ ^ 2 := (WithLp.prod_norm_sq_eq_of_L2 x).symm

omit [NormedSpace ℝ E] in
/-- Compare the initial data by equality and the forcing almost everywhere. -/
theorem data_ext {x y : WithLp 2 (E × Lp E 2 μ)}
    (hi : x.fst = y.fst) (hf : (x.snd : ℝ → E) =ᵐ[μ] y.snd) : x = y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact hi
  · exact Lp.ext (f := x.snd) (g := y.snd) hf
end Cuts

private theorem half_le (T : ℝ) :
    volume.restrict (Icc 0 T) ≤ volume.restrict (Ici (0 : ℝ)) :=
  Measure.restrict_mono_set _ (fun _ h => h.1)

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Window (T : ℝ) := WithLp 2 (E × Lp E 2 (volume.restrict (Icc 0 T)))
abbrev Coordinate := WithLp 2 (E × StrongMeasureman.GlobalForcing.HalfLine E)

def cut {S T : ℝ} (ht : S ≤ T) : Window E T →L[ℝ] Window E S :=
  coordinateCut (window_le ht)

theorem cut_fst {S T : ℝ} (ht : S ≤ T) (x : Window E T) :
    (cut E ht x).fst = x.fst := rfl

theorem cut_ae {S T : ℝ} (ht : S ≤ T) (x : Window E T) :
    ((cut E ht x).snd : ℝ → E) =ᵐ[volume.restrict (Icc 0 S)] x.snd :=
  coordinateCut_ae (window_le ht) x

def restriction (T : ℝ) : Coordinate E →L[ℝ] Window E T :=
  coordinateCut (half_le T)

theorem restriction_fst (T : ℝ) (x : Coordinate E) :
    (restriction E T x).fst = x.fst := rfl

theorem restriction_ae (T : ℝ) (x : Coordinate E) :
    ((restriction E T x).snd : ℝ → E) =ᵐ[volume.restrict (Icc 0 T)] x.snd :=
  coordinateCut_ae (half_le T) x

theorem restriction_bound (T : ℝ) (x : Coordinate E) :
    ‖restriction E T x‖ ≤ ‖x‖ := coordinateCut_bound (half_le T) x

theorem cut_restriction {S T : ℝ} (ht : S ≤ T) (x : Coordinate E) :
    cut E ht (restriction E T x) = restriction E S x := by
  refine data_ext (x := cut E ht (restriction E T x)) (y := restriction E S x) ?_ ?_
  · exact (cut_fst E ht (restriction E T x)).trans
      ((restriction_fst E T x).trans (restriction_fst E S x).symm)
  · exact (cut_ae E ht (restriction E T x)).trans
      (((restriction_ae E T x).filter_mono (ae_mono (window_le ht))).trans
        (restriction_ae E S x).symm)

end Windows
end
end AttackOnStokes.Bridges.O4PeriodicHalfLine
