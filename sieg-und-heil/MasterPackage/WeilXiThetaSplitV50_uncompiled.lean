import MasterPackage.WeilHolomorphicContourPacketV49_uncompiled
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
noncomputable section

open Complex Real Set MeasureTheory HurwitzZeta
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilXiThetaSplitV50

open LanglandsAssembly.AHVRPNTSharpCutoff
open WeilContourCountV44

/-! UNCOMPILED. The entire completion in V44 is the modified
Mellin transform of the actual native theta FE pair at level one.
Split the modified kernel into hot and reflected cold parts.
The identity is stated and proved against the native carrier,
not an unidentified approximation to Xi. -/

abbrev zetaPair : WeakFEPair ℂ := hurwitzEvenFEPair 0

def thetaRemainder (t : ℝ) : ℂ := jacobiTheta (Complex.I*(t : ℂ))-1

def thetaHot : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (fun t => zetaPair.f t-zetaPair.f₀)

def thetaCold : ℝ → ℂ :=
  (Set.Ioo (0 : ℝ) 1).indicator
    (fun t => zetaPair.f t-(zetaPair.ε*((t^(-zetaPair.k) : ℝ) : ℂ)) • zetaPair.g₀)

theorem NATIVE_COMPLETION_MODIFIED_MELLIN (s : ℂ) :
    completedRiemannZeta₀ s = mellin zetaPair.f_modif (s/2)/2 := rfl

theorem modif_eq_hot_add_cold : zetaPair.f_modif = thetaHot+thetaCold := rfl

theorem hot_eq_indicator_modif :
    thetaHot = (Set.Ioi (1 : ℝ)).indicator zetaPair.f_modif := by
  classical
  funext t
  by_cases ht : 1<t
  · have hn : t ∉ Set.Ioo (0 : ℝ) 1 := by
      intro h
      exact (not_lt_of_ge ht.le) h.2
    simp [thetaHot,WeakFEPair.f_modif,Set.indicator,ht,hn]
  · simp [thetaHot,Set.indicator,ht]

theorem cold_eq_indicator_modif :
    thetaCold = (Set.Ioo (0 : ℝ) 1).indicator zetaPair.f_modif := by
  classical
  funext t
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
  · have hn : ¬ 1<t := not_lt_of_ge ht.2.le
    simp [thetaCold,WeakFEPair.f_modif,Set.indicator,ht,hn]
  · simp [thetaCold,Set.indicator,ht]

theorem modif_mellinConvergent (w : ℂ) :
    MellinConvergent zetaPair.f_modif w :=
  (zetaPair.isStrongFEPair_toStrongFEPair.hasMellin w).1

theorem hot_mellinConvergent (w : ℂ) : MellinConvergent thetaHot w := by
  have h := modif_mellinConvergent w
  unfold MellinConvergent at h ⊢
  rw [hot_eq_indicator_modif]
  have he : (fun t : ℝ => (t : ℂ)^(w-1) •
      (Set.Ioi (1 : ℝ)).indicator zetaPair.f_modif t) =
      (Set.Ioi (1 : ℝ)).indicator
        (fun t : ℝ => (t : ℂ)^(w-1) • zetaPair.f_modif t) := by
    classical
    funext t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ) <;> simp [Set.indicator,ht]
  rw [he]
  exact h.indicator measurableSet_Ioi

theorem cold_mellinConvergent (w : ℂ) : MellinConvergent thetaCold w := by
  have h := modif_mellinConvergent w
  unfold MellinConvergent at h ⊢
  rw [cold_eq_indicator_modif]
  have he : (fun t : ℝ => (t : ℂ)^(w-1) •
      (Set.Ioo (0 : ℝ) 1).indicator zetaPair.f_modif t) =
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun t : ℝ => (t : ℂ)^(w-1) • zetaPair.f_modif t) := by
    classical
    funext t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [Set.indicator,ht]
  rw [he]
  exact h.indicator measurableSet_Ioo

theorem zetaPair_g_modif_eq_f_modif :
    zetaPair.g_modif = zetaPair.f_modif := by
  unfold WeakFEPair.g_modif WeakFEPair.f_modif
  simp [zetaPair,hurwitzEvenFEPair,evenKernel_eq_cosKernel_of_zero]

/-- Reflection of the cold part is the native modified FE,
including its factor t^(-1/2). At t=1 both indicators vanish. -/
theorem cold_reflection (t : ℝ) (ht : 0<t) :
    thetaCold t = (t : ℂ)^(-(1/2 : ℂ)) • thetaHot t⁻¹ := by
  classical
  by_cases hlt : t<1
  · have hti : 1<t⁻¹ := (one_lt_inv₀ ht).mpr hlt
    have hc : thetaCold t = zetaPair.f_modif t := by
      rw [cold_eq_indicator_modif,Set.indicator_of_mem ⟨ht,hlt⟩]
    have hh : thetaHot t⁻¹ = zetaPair.f_modif t⁻¹ := by
      rw [hot_eq_indicator_modif,Set.indicator_of_mem hti]
    rw [hc,hh]
    have he := zetaPair.hf_modif_FE t⁻¹ (inv_pos.mpr ht)
    rw [zetaPair_g_modif_eq_f_modif] at he
    have hk : zetaPair.k = 1/2 := rfl
    have hε : zetaPair.ε = 1 := rfl
    rw [one_div,inv_inv,hk,hε,one_mul,Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le,Complex.ofReal_cpow ht.le] at he
    push_cast at he
    exact he
  · have ht1 : 1≤t := le_of_not_gt hlt
    have hti : t⁻¹≤1 := by
      rw [← one_div]
      exact (div_le_iff₀ ht).2 (by simpa using ht1)
    have hc : t ∉ Set.Ioo (0 : ℝ) 1 := fun h => hlt h.2
    have hh : t⁻¹ ∉ Set.Ioi (1 : ℝ) := not_lt_of_ge hti
    rw [thetaCold,thetaHot,Set.indicator_of_notMem hc,Set.indicator_of_notMem hh,smul_zero]

theorem COLD_MELLIN_EQ_REFLECTED_HOT (w : ℂ) :
    mellin thetaCold w = mellin thetaHot ((1/2 : ℂ)-w) := by
  calc
    mellin thetaCold w =
        mellin (fun t : ℝ => (t : ℂ)^(-(1/2 : ℂ)) • thetaHot t⁻¹) w := by
      unfold mellin
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      rw [cold_reflection t ht]
    _ = mellin (fun t : ℝ => thetaHot t⁻¹) (w-(1/2 : ℂ)) := by
      rw [mellin_cpow_smul]
      congr 1
      ring
    _ = _ := by
      rw [mellin_comp_inv]
      congr 1
      ring

theorem COMPLETED_ZETA_HALF_MELLIN (s : ℂ) :
    completedRiemannZeta₀ s =
      (mellin thetaHot (s/2)+mellin thetaHot ((1-s)/2))/2 := by
  rw [NATIVE_COMPLETION_MODIFIED_MELLIN,modif_eq_hot_add_cold]
  have he := (hasMellin_add (hot_mellinConvergent (s/2))
    (cold_mellinConvergent (s/2))).2
  change mellin (fun t => thetaHot t+thetaCold t) (s/2)/2 = _
  rw [he,COLD_MELLIN_EQ_REFLECTED_HOT]
  congr 2
  ring

theorem thetaHot_on_gt_one (t : ℝ) (ht : 1<t) :
    thetaHot t = thetaRemainder t := by
  classical
  have he : ((evenKernel (0 : UnitAddCircle) t : ℝ) : ℂ) =
      jacobiTheta (Complex.I*(t : ℂ)) := by
    simpa [← jacobiTheta_eq_jacobiTheta₂] using (evenKernel_def (0 : ℝ) t)
  rw [thetaHot,Set.indicator_of_mem ht]
  change ((evenKernel (0 : UnitAddCircle) t : ℝ) : ℂ)-1 = thetaRemainder t
  rw [he]
  rfl

def thetaDensity (w : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ)^(w-1)*thetaRemainder t

theorem HOT_MELLIN_EQ_INTEGRAL (w : ℂ) :
    mellin thetaHot w = ∫ t in Set.Ioi (1 : ℝ), thetaDensity w t := by
  classical
  unfold mellin
  have he : ∀ t ∈ Set.Ioi (0 : ℝ),
      (t : ℂ)^(w-1) • thetaHot t =
        (Set.Ioi (1 : ℝ)).indicator (thetaDensity w) t := by
    intro t ht
    by_cases h : 1<t
    · rw [thetaHot_on_gt_one t h,Set.indicator_of_mem h]
      rfl
    · simp [thetaHot,Set.indicator,h]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    setIntegral_indicator measurableSet_Ioi]
  have hi : Set.Ioi (0 : ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 :=
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)
  rw [hi]

theorem thetaDensity_integrable (w : ℂ) :
    IntegrableOn (thetaDensity w) (Set.Ioi (1 : ℝ)) := by
  have h := hot_mellinConvergent w
  unfold MellinConvergent at h
  have hi := h.mono_set (Set.Ioi_subset_Ioi (show (0 : ℝ)≤1 by norm_num))
  apply hi.congr_fun _ measurableSet_Ioi
  intro t ht
  rw [thetaHot_on_gt_one t ht]
  rfl

def thetaPrefactor (t : ℝ) : ℂ := thetaRemainder t/(2*(t : ℂ))
def thetaExp (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (s*((Real.log t/2 : ℝ) : ℂ))

def thetaIntegrand (s : ℂ) (t : ℝ) : ℂ :=
  thetaPrefactor t*(thetaExp s t+thetaExp (1-s) t)

theorem thetaExp_eq_cpow (s : ℂ) (t : ℝ) (ht : 0<t) :
    thetaExp s t = (t : ℂ)^(s/2) := by
  have h0 : (t : ℂ)≠0 := by exact_mod_cast ht.ne'
  unfold thetaExp
  rw [Complex.cpow_def_of_ne_zero h0,← Complex.ofReal_log ht.le]
  congr 1
  push_cast
  ring

theorem thetaIntegrand_eq_density (s : ℂ) (t : ℝ) (ht : 0<t) :
    thetaIntegrand s t =
      (thetaDensity (s/2) t+thetaDensity ((1-s)/2) t)/2 := by
  have h0 : (t : ℂ)≠0 := by exact_mod_cast ht.ne'
  unfold thetaIntegrand thetaPrefactor thetaDensity
  rw [thetaExp_eq_cpow s t ht,thetaExp_eq_cpow (1-s) t ht]
  have hp (w : ℂ) : (t : ℂ)^(w-1) = (t : ℂ)^w/(t : ℂ) := by
    rw [sub_eq_add_neg,Complex.cpow_add _ _ h0,Complex.cpow_neg,Complex.cpow_one,div_eq_mul_inv]
  rw [hp (s/2),hp ((1-s)/2)]
  field_simp [h0] <;> ring

theorem thetaIntegrand_integrable (s : ℂ) :
    IntegrableOn (thetaIntegrand s) (Set.Ioi (1 : ℝ)) := by
  have h := ((thetaDensity_integrable (s/2)).add
    (thetaDensity_integrable ((1-s)/2))).div_const (2 : ℂ)
  apply h.congr_fun _ measurableSet_Ioi
  intro t ht
  exact (thetaIntegrand_eq_density s t (zero_lt_one.trans ht)).symm

/-- Literal entire-Zeta half-integral, with the normalization fixed by
the existing modified Mellin definition. -/
theorem COMPLETED_ZETA_THETA_INTEGRAL (s : ℂ) :
    completedRiemannZeta₀ s = ∫ t in Set.Ioi (1 : ℝ), thetaIntegrand s t := by
  rw [COMPLETED_ZETA_HALF_MELLIN,HOT_MELLIN_EQ_INTEGRAL,HOT_MELLIN_EQ_INTEGRAL]
  rw [← integral_add (thetaDensity_integrable (s/2))
    (thetaDensity_integrable ((1-s)/2)),← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (thetaIntegrand_eq_density s t (zero_lt_one.trans ht)).symm

theorem PRINCIPAL_XI_THETA_INTEGRAL (s : ℂ) :
    principalXi s = 1/2+(s*(s-1)/2)*
      (∫ t in Set.Ioi (1 : ℝ), thetaIntegrand s t) := by
  classical
  unfold principalXi
  simp only [completion,if_pos rfl,entireRiemannXi]
  rw [COMPLETED_ZETA_THETA_INTEGRAL]
  ring

end MasterPackage.WeilXiThetaSplitV50
