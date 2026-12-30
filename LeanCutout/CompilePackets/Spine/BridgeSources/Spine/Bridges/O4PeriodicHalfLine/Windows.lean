import StrongMeasuremanGlobalForcing
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.NormNum

/-!
Cutting and gluing use only the normed data space and its Bochner
forcing coordinate. This module is independent of the Fourier model.
-/
namespace AttackOnStokes.Bridges.O4PeriodicHalfLine
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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

/-- Restrict an actual Bochner class, never choose unrelated window data. -/
private def lpValue (h : η ≤ μ) (f : Lp E 2 μ) : Lp E 2 η :=
  ((Lp.memLp f).mono_measure h).toLp f

omit [NormedSpace ℝ E] in
private theorem lpValue_ae (h : η ≤ μ) (f : Lp E 2 μ) :
    (lpValue h f : ℝ → E) =ᵐ[η] f := MemLp.coeFn_toLp _

omit [NormedSpace ℝ E] in
private theorem lpValue_bound (h : η ≤ μ) (f : Lp E 2 μ) :
    ‖lpValue h f‖ ≤ ‖f‖ := by
  rw [lpValue, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ h)

omit [NormedSpace ℝ E] in
private theorem lp_eq_ae {f g : Lp E 2 μ} (h : f = g) : (f : ℝ → E) =ᵐ[μ] g := by
  subst g
  exact Filter.EventuallyEq.rfl

private def lpCut (h : η ≤ μ) : Lp E 2 μ →L[ℝ] Lp E 2 η :=
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 η := {
    toFun := lpValue h
    map_add' f g := by
      apply Lp.ext
      filter_upwards [lpValue_ae h (f+g),
        (Lp.coeFn_add f g).filter_mono (ae_mono h),
        lpValue_ae h f, lpValue_ae h g,
        Lp.coeFn_add (lpValue h f) (lpValue h g)] with t a b c d e
      exact a.trans (b.trans ((congrArg₂ (·+·) c.symm d.symm).trans e.symm))
    map_smul' c f := by
      apply Lp.ext
      filter_upwards [lpValue_ae h (c • f),
        (Lp.coeFn_smul c f).filter_mono (ae_mono h),
        lpValue_ae h f, Lp.coeFn_smul c (lpValue h f)] with t a b e r
      exact a.trans (b.trans ((congrArg (fun z : E => c • z) e.symm).trans r.symm)) }
  L.mkContinuous 1 (fun f => by rw [one_mul]; exact lpValue_bound h f)

private def coordinateCut (h : η ≤ μ) :
    WithLp 2 (E × Lp E 2 μ) →L[ℝ] WithLp 2 (E × Lp E 2 η) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E (Lp E 2 η)).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ E (Lp E 2 μ)).prod
      ((lpCut h).comp (ContinuousLinearMap.snd ℝ E (Lp E 2 μ)))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E (Lp E 2 μ)).toContinuousLinearMap)

private theorem coordinateCut_ae (h : η ≤ μ) (x : WithLp 2 (E × Lp E 2 μ)) :
    ((coordinateCut h x).snd : ℝ → E) =ᵐ[η] x.snd := lpValue_ae h x.snd

private theorem coordinateCut_bound (h : η ≤ μ) (x : WithLp 2 (E × Lp E 2 μ)) :
    ‖coordinateCut h x‖ ≤ ‖x‖ := by
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg x)
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖x.fst‖^2 + ‖lpValue h x.snd‖^2 ≤ ‖x.fst‖^2 + ‖x.snd‖^2
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (lpValue_bound h _) 2)
end Cuts

private theorem half_le (T : ℝ) :
    volume.restrict (Icc 0 T) ≤ volume.restrict (Ici (0 : ℝ)) :=
  Measure.restrict_mono_set _ (fun _ h => h.1)

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Window (T : ℝ) := WithLp 2 (E × Lp E 2 (volume.restrict (Icc 0 T)))
abbrev Coordinate := WithLp 2 (E × StrongMeasureman.GlobalForcing.HalfLine E)

def cut {S T : ℝ} (ht : S ≤ T) : Window E T →L[ℝ] Window E S :=
  coordinateCut (window_le ht)

theorem cut_ae {S T : ℝ} (ht : S ≤ T) (x : Window E T) :
    ((cut E ht x).snd : ℝ → E) =ᵐ[volume.restrict (Icc 0 S)] x.snd :=
  coordinateCut_ae (window_le ht) x

def restriction (T : ℝ) : Coordinate E →L[ℝ] Window E T :=
  coordinateCut (half_le T)

theorem restriction_ae (T : ℝ) (x : Coordinate E) :
    ((restriction E T x).snd : ℝ → E) =ᵐ[volume.restrict (Icc 0 T)] x.snd :=
  coordinateCut_ae (half_le T) x

theorem restriction_bound (T : ℝ) (x : Coordinate E) :
    ‖restriction E T x‖ ≤ ‖x‖ := coordinateCut_bound (half_le T) x

theorem cut_restriction {S T : ℝ} (ht : S ≤ T) (x : Coordinate E) :
    cut E ht (restriction E T x) = restriction E S x := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · apply Lp.ext
    exact (cut_ae E ht _).trans (((restriction_ae E T x).filter_mono
      (ae_mono (window_le ht))).trans (restriction_ae E S x).symm)

theorem separated {x y : Coordinate E}
    (h : ∀ n : ℕ, restriction E (horizon n) x = restriction E (horizon n) y) :
    x = y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact congrArg (fun z : Window E (horizon 0) => z.fst) (h 0)
  · apply Lp.ext
    apply StrongMeasureman.GlobalForcing.ae_of_windows
    intro n
    have e := congrArg (fun z : Window E (horizon n) => z.snd) (h n)
    calc
      (x.snd : ℝ → E) =ᵐ[volume.restrict (StrongMeasureman.GlobalForcing.window n)]
          (restriction E (horizon n) x).snd :=
        (restriction_ae E (horizon n) x).symm
      _ =ᵐ[volume.restrict (StrongMeasureman.GlobalForcing.window n)]
          (restriction E (horizon n) y).snd := lp_eq_ae e
      _ =ᵐ[volume.restrict (StrongMeasureman.GlobalForcing.window n)] y.snd :=
        restriction_ae E (horizon n) y

abbrev Family := (n : ℕ) → Window E (horizon n)
def Coherent (w : Family E) : Prop :=
  ∀ (i j : ℕ) (h : i ≤ j), cut E (horizon_mono h) (w j) = w i

/-- Glue one actual half-line coordinate; the coarse factor two is
intentional. The restriction equations give uniqueness without a bound. -/
theorem glueWindows (w : Family E) (hc : Coherent E w) {C : ℝ}
    (hb : ∀ n, ‖w n‖ ≤ C) :
    ∃! z : Coordinate E, (∀ n, restriction E (horizon n) z = w n) ∧ ‖z‖ ≤ 2*C := by
  have hC : 0 ≤ C := (norm_nonneg (w 0)).trans (hb 0)
  have init (n : ℕ) : (w n).fst = (w 0).fst :=
    congrArg (fun z : Window E (horizon 0) => z.fst) (hc 0 n (Nat.zero_le n))
  have compatible (i j : ℕ) (h : i ≤ j) :
      ⇑(w i).snd =ᵐ[volume.restrict (StrongMeasureman.GlobalForcing.window i)] ⇑(w j).snd := by
    have e := congrArg (fun z : Window E (horizon i) => z.snd) (hc i j h)
    exact (lp_eq_ae e.symm).trans (cut_ae E (horizon_mono h) (w j))
  obtain ⟨f,⟨hf,hr⟩,_⟩ := StrongMeasureman.GlobalForcing.glue
    (fun n => (w n).snd) compatible hC
    (fun n => (WithLp.norm_snd_le (p:=2) (x:=w n)).trans (hb n))
  let z : Coordinate E := WithLp.toLp 2 ((w 0).fst,f)
  have hz (n : ℕ) : restriction E (horizon n) z = w n := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (init n).symm
    · apply Lp.ext
      exact (restriction_ae E (horizon n) z).trans (hr n)
  have ha : ‖(w 0).fst‖ ≤ C := (WithLp.norm_fst_le (p:=2) (x:=w 0)).trans (hb 0)
  have bound : ‖z‖ ≤ 2*C := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (mul_nonneg zero_le_two hC)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(w 0).fst‖^2 + ‖f‖^2 ≤ (2*C)^2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
    apply (add_le_add h1 h2).trans
    rw [← two_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C)
  exact ⟨z,⟨hz,bound⟩,fun y hy => separated E (fun n => (hy.1 n).trans (hz n).symm)⟩

/-- Bundle a pointwise lift into a bounded linear map. Linearity is
checked through each restriction, with no global inverse computation. -/
def boundedLift (R : ∀ n, Coordinate E →L[ℝ] Window E (horizon n))
    (value : Coordinate E → Coordinate E)
    (law : ∀ x n, restriction E (horizon n) (value x) = R n x)
    (K : ℝ) (bound : ∀ x, ‖value x‖ ≤ K * ‖x‖) :
    Coordinate E →L[ℝ] Coordinate E :=
  let L : Coordinate E →ₗ[ℝ] Coordinate E := {
    toFun := value
    map_add' x y := by
      apply separated E
      intro n
      exact (law (x + y) n).trans ((map_add (R n) x y).trans
        ((congrArg₂ (· + ·) (law x n).symm (law y n).symm).trans
          (map_add (restriction E (horizon n)) (value x) (value y)).symm))
    map_smul' c x := by
      apply separated E
      intro n
      exact (law (c • x) n).trans ((map_smul (R n) c x).trans
        ((congrArg (fun y : Window E (horizon n) => c • y) (law x n).symm).trans
          (map_smul (restriction E (horizon n)) c (value x)).symm)) }
  L.mkContinuous K bound

end Windows
end
end AttackOnStokes.Bridges.O4PeriodicHalfLine
