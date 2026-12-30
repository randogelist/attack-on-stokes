import Spine.Bridges.O4PeriodicHalfLine.WindowCuts

/-! Glue coherent finite windows and assemble a bounded operator on the half-line. -/
namespace AttackOnStokes.Bridges.O4PeriodicHalfLine
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Windows

private theorem lp_eq_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {f g : Lp E 2 μ} (h : f = g) : (f : ℝ → E) =ᵐ[μ] g := by
  subst g
  exact Filter.EventuallyEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The factor two follows directly by adding the two coordinate inclusions. -/
private theorem pair_bound {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    {a : A} {b : B} {C : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) :
    ‖WithLp.toLp 2 (a, b)‖ ≤ 2 * C := by
  have hsplit : WithLp.toLp 2 (a, b) =
      WithLp.toLp 2 (a, (0 : B)) + WithLp.toLp 2 ((0 : A), b) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, zero_add, add_zero]
  rw [hsplit, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((WithLp.norm_toLp_fst 2 A B a).trans_le ha)
    ((WithLp.norm_toLp_snd 2 A B b).trans_le hb))

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem separated {x y : Coordinate E}
    (h : ∀ n : ℕ, restriction E (horizon n) x = restriction E (horizon n) y) :
    x = y := by
  refine data_ext (x := x) (y := y) ?_ ?_
  · have e := congrArg (fun z : Window E (horizon 0) => z.fst) (h 0)
    exact (restriction_fst E (horizon 0) x).symm.trans
      (e.trans (restriction_fst E (horizon 0) y))
  · apply StrongMeasureman.GlobalForcing.ae_of_windows
    intro n
    have e := congrArg (fun z : Window E (horizon n) => z.snd) (h n)
    exact (restriction_ae E (horizon n) x).symm.trans
      ((lp_eq_ae e).trans (restriction_ae E (horizon n) y))

abbrev Family := (n : ℕ) → Window E (horizon n)
def Coherent (w : Family E) : Prop :=
  ∀ (i j : ℕ) (h : i ≤ j), cut E (horizon_mono h) (w j) = w i

/-- Glue one actual half-line coordinate with the coarse bound 2 * C.
The restriction equations give uniqueness without a bound. -/
theorem glueWindows (w : Family E) (hc : Coherent E w) {C : ℝ}
    (hb : ∀ n, ‖w n‖ ≤ C) :
    ∃! z : Coordinate E, (∀ n, restriction E (horizon n) z = w n) ∧ ‖z‖ ≤ 2*C := by
  have hC : 0 ≤ C := (norm_nonneg (w 0)).trans (hb 0)
  have init (n : ℕ) : (w n).fst = (w 0).fst := by
    have e := congrArg (fun z : Window E (horizon 0) => z.fst) (hc 0 n (Nat.zero_le n))
    exact (cut_fst E (horizon_mono (Nat.zero_le n)) (w n)).symm.trans e
  have compatible (i j : ℕ) (h : i ≤ j) :
      ⇑(w i).snd =ᵐ[volume.restrict (StrongMeasureman.GlobalForcing.window i)] ⇑(w j).snd := by
    have e := congrArg (fun z : Window E (horizon i) => z.snd) (hc i j h)
    exact (lp_eq_ae e.symm).trans (cut_ae E (horizon_mono h) (w j))
  obtain ⟨f,⟨hf,hr⟩,_⟩ := StrongMeasureman.GlobalForcing.glue
    (fun n => (w n).snd) compatible hC
    (fun n => (WithLp.norm_snd_le (α := E) (p := 2) (x := w n)).trans (hb n))
  let z : Coordinate E := WithLp.toLp 2 ((w 0).fst,f)
  have hz (n : ℕ) : restriction E (horizon n) z = w n := by
    refine data_ext (x := restriction E (horizon n) z) (y := w n) ?_ ?_
    · exact (restriction_fst E (horizon n) z).trans (init n).symm
    · exact (restriction_ae E (horizon n) z).trans (hr n)
  have ha : ‖(w 0).fst‖ ≤ C :=
    (WithLp.norm_fst_le (α := E) (p := 2) (x := w 0)).trans (hb 0)
  have bound : ‖z‖ ≤ 2*C := pair_bound ha hf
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
    map_add' x y :=
      separated E (x := value (x + y)) (y := value x + value y) fun n =>
        (law (x + y) n).trans ((map_add (R n) x y).trans
          ((congrArg₂ (· + ·) (law x n).symm (law y n).symm).trans
            (map_add (restriction E (horizon n)) (value x) (value y)).symm))
    map_smul' c x :=
      separated E (x := value (c • x)) (y := c • value x) fun n =>
        (law (c • x) n).trans ((map_smul (R n) c x).trans
          ((congrArg (fun y : Window E (horizon n) => c • y) (law x n).symm).trans
            (map_smul (restriction E (horizon n)) c (value x)).symm)) }
  L.mkContinuous K bound

end Windows
end
end AttackOnStokes.Bridges.O4PeriodicHalfLine
