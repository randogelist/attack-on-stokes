import Spine.M02.CriticalFixedPoint
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace AttackOnStokes.Bridges.CriticalLocal
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num⟩

abbrev timeMeasure (T : ℝ) := volume.restrict (Icc 0 T)
abbrev Z (V : Type*) [NormedAddCommGroup V] (T : ℝ) := Lp V 4 (timeMeasure T)
abbrev F (V : Type*) [NormedAddCommGroup V] (T : ℝ) := Lp V 2 (timeMeasure T)

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {T : ℝ}

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem small_prefix (hT : 0 < T) (z : Z V T) (ε : ℝ) (hε : 0 < ε) :
    ∃ h ∈ Ioc 0 T, ∃ y : Z V T, ‖y‖ ≤ ε ∧ (y : ℝ → V) =ᵐ[volume.restrict (Ioc 0 h)] z := by
  obtain ⟨δ,hδ,small⟩ := (Lp.memLp z).eLpNorm_indicator_le (by norm_num) (by norm_num) hε
  let h := min T δ
  have hh : h ∈ Ioc 0 T := ⟨lt_min hT hδ,min_le_left _ _⟩
  let A := Ioc (0:ℝ) h
  have hm : timeMeasure T A ≤ ENNReal.ofReal δ := by
    refine (Measure.restrict_le_self (μ:=volume) (s:=Icc 0 T) A).trans ?_
    rw [Real.volume_Ioc,sub_zero]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  let y := ((Lp.memLp z).indicator measurableSet_Ioc).toLp (A.indicator z)
  refine ⟨h,hh,y,?_,?_⟩
  · rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (small A measurableSet_Ioc hm)).trans_eq (ENNReal.toReal_ofReal hε.le)
  · have sub : A ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hh.2)
    have hy : (y : ℝ → V) =ᵐ[timeMeasure T] A.indicator z := MemLp.coeFn_toLp _
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) hy,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=h))] with t ht ht'
    exact ht.trans (indicator_of_mem ht' _)

/-- A signed spatial product, the linear Stokes forcing lift and its L⁴
readout produce an actual nonlinear solution on a positive initial slab. -/
theorem local_forcing (hT : 0 < T) (E : X →L[ℝ] Z V T) (S : F V T →L[ℝ] X)
    (B : V →L[ℝ] V →L[ℝ] V) (x₀ : X) :
    ∃ h ∈ Ioc 0 T, ∃ f : F V T, ∀ᵐ t ∂volume.restrict (Ioc 0 h),
      f t = B (E (x₀+S f) t) (E (x₀+S f) t) := by
  let P := B.holderL (timeMeasure T) 4 4 2
  let Q : Z V T →L[ℝ] Z V T →L[ℝ] Z V T :=
    (ContinuousLinearMap.compL ℝ (Z V T) (F V T) (Z V T) (E.comp S)).comp P
  let β := ‖Q‖
  let ε := 1/(8*(1+β))
  have hβ : 0 ≤ β := norm_nonneg Q
  have hx : 0 < 8*(1+β) := by positivity
  obtain ⟨h,hh,y,hy,cal⟩ := small_prefix hT (E x₀) ε (by dsimp [ε]; positivity)
  have size : StrictCriticalAdmission β ‖y‖ := by
    refine ⟨hβ,norm_nonneg _,lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 4*β)) ?_⟩
    dsimp only [ε]; rw [mul_one_div,div_lt_one hx]; linarith
  obtain ⟨w,_,hw⟩ := criticalResponse_fixedPoint Q y β (fun _ _ => Q.le_opNorm₂ _ _) size
  let f := P w w
  have he : w = y + E (S f) := hw
  have sub : Ioc 0 h ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hh.2)
  have restriction {p : ℝ → Prop} (hp : ∀ᵐ t ∂timeMeasure T, p t) : ∀ᵐ t ∂volume.restrict (Ioc 0 h), p t :=
    ae_mono (Measure.restrict_mono sub le_rfl) hp
  refine ⟨h,hh,f,?_⟩
  filter_upwards [cal,restriction (B.coeFn_holder (r:=2) w w),restriction (Lp.coeFn_add y (E (S f))),
    restriction (Lp.coeFn_add (E x₀) (E (S f)))] with t h₁ h₂ h₃ h₄
  have hwt : w t = E (x₀+S f) t := by
    calc
      w t = (y + E (S f)) t := congrArg (fun z : Z V T => z t) he
      _ = y t + E (S f) t := h₃
      _ = _ := by rw [map_add,h₄,h₁]; rfl
  exact h₂.trans (congrArg₂ (fun x y : V => B x y) hwt hwt)

#print axioms local_forcing
end
end AttackOnStokes.Bridges.CriticalLocal
