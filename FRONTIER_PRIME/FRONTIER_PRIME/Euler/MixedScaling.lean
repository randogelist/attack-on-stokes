import FRONTIER_PRIME.Euler.ArchLogs
import FRONTIER_PRIME.Euler.Normalization

/-! Scale real and complex coordinates separately. At a complex place
the two real coordinates both receive the factor √2. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

abbrev RealPlaceIndex := {w : InfinitePlace K // IsReal w}
abbrev ComplexPlaceIndex := {w : InfinitePlace K // IsComplex w}

def realScale (u : PlaceVector K) (c : ℝ) (w : RealPlaceIndex K) : ℝ :=
  Real.exp (u.1 (Fintype.equivFin (RealPlaceIndex K) w) -
    Real.log c / (Module.finrank ℚ K : ℝ))

def complexScale (u : PlaceVector K) (c : ℝ) (w : ComplexPlaceIndex K) : ℝ :=
  Real.sqrt 2 * Real.exp (u.2 (Fintype.equivFin (ComplexPlaceIndex K) w) -
    Real.log c / (Module.finrank ℚ K : ℝ))

def scaleLinear (u : PlaceVector K) (c : ℝ) : mixedSpace K →ₗ[ℝ] mixedSpace K where
  toFun x := (fun w => realScale K u c w • x.1 w, fun w => complexScale K u c w • x.2 w)
  map_add' x y := by
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · exact smul_add (realScale K u c w) (x.1 w) (y.1 w)
    · exact smul_add (complexScale K u c w) (x.2 w) (y.2 w)
  map_smul' a x := by
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · exact smul_comm (realScale K u c w) a (x.1 w)
    · exact smul_comm (complexScale K u c w) a (x.2 w)

theorem scaleLinear_injective (u : PlaceVector K) (c : ℝ) :
    Function.Injective (scaleLinear K u c) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · have hh : realScale K u c w • x.1 w = 0 := congrFun (congrArg Prod.fst hx) w
    exact (smul_eq_zero.mp hh).resolve_left (Real.exp_pos _).ne'
  · have hh : complexScale K u c w • x.2 w = 0 := congrFun (congrArg Prod.snd hx) w
    exact (smul_eq_zero.mp hh).resolve_left (by unfold complexScale; positivity)

def scaleMixed (u : PlaceVector K) (c : ℝ) : mixedSpace K ≃L[ℝ] mixedSpace K :=
  ((scaleLinear K u c).linearEquivOfInjective (scaleLinear_injective K u c) rfl).toContinuousLinearEquiv

private theorem scale_identity {z : ℝ} (hz : 0 < z) (u a : ℝ) :
    (Real.exp (u - a) * z)^2 = Real.exp (2 * (u + (Real.log z - a))) := by
  rw [show 2 * (u + (Real.log z - a)) = 2 * ((u - a) + Real.log z) by ring,
    two_mul, Real.exp_add, Real.exp_add (u - a), Real.exp_log hz, sq]

theorem realScale_square (u : PlaceVector K) (c : ℝ) {a : K} (ha : a ≠ 0)
    (w : RealPlaceIndex K) :
    ‖(scaleMixed K u c (mixedEmbedding K a)).1 w‖^2 =
      Real.exp (2 * (u + normalizedLogs a c).1 (Fintype.equivFin (RealPlaceIndex K) w)) := by
  have hw : ‖(mixedEmbedding K a).1 w‖ = w.val a :=
    (normAtPlace_apply_of_isReal w.property _).symm.trans (normAtPlace_apply _ _)
  change ‖realScale K u c w • (mixedEmbedding K a).1 w‖^2 = _
  rw [norm_smul, hw, Real.norm_of_nonneg (show 0 ≤ realScale K u c w from (Real.exp_pos _).le)]
  simp only [realScale, normalizedLogs, placeVector, Prod.fst_add, Pi.add_apply,
    RealPlaceIndex, Equiv.symm_apply_apply]
  exact scale_identity (InfinitePlace.pos_iff.mpr ha) _ _

theorem complexScale_square (u : PlaceVector K) (c : ℝ) {a : K} (ha : a ≠ 0)
    (w : ComplexPlaceIndex K) :
    ‖(scaleMixed K u c (mixedEmbedding K a)).2 w‖^2 =
      2 * Real.exp (2 * (u + normalizedLogs a c).2 (Fintype.equivFin (ComplexPlaceIndex K) w)) := by
  have hw : ‖(mixedEmbedding K a).2 w‖ = w.val a :=
    (normAtPlace_apply_of_isComplex w.property _).symm.trans (normAtPlace_apply _ _)
  have hc : 0 ≤ complexScale K u c w := by unfold complexScale; positivity
  change ‖complexScale K u c w • (mixedEmbedding K a).2 w‖^2 = _
  rw [norm_smul, hw, Real.norm_of_nonneg hc, complexScale, mul_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
  simp only [normalizedLogs, placeVector, Prod.snd_add, Pi.add_apply,
    ComplexPlaceIndex, Equiv.symm_apply_apply]
  exact congrArg ((2 : ℝ) * ·) (scale_identity (InfinitePlace.pos_iff.mpr ha) _ _)

end
end FrontierPrime.Expanded.IdealOrbit
