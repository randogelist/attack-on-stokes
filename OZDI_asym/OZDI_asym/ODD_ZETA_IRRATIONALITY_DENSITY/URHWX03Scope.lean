import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# WX-03. A necessary condition even for the unstrengthened record

One fixed literal continuation must contain every strip zero of a
given factor. The example below concerns the abstract family signature
only. It makes no identification of the selected finite Hecke family.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open Filter Set TheEndOfRH
open scoped Topology

/-- Keep the extension fixed as the zero varies. This uses only the
seven fields, with no assumption that the auxiliary reading is literal. -/
theorem extension_zero {H : StripLFamily}
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (L : H.Object) {s : ℂ} (hs : InCriticalStrip s) (hz : H.value L s = 0) :
    (show LiteralDedekindValue from P.extension L).val s = 0 := by
  obtain ⟨i, hi⟩ := P.contains L
  have prod : (∏ j, H.value (P.factor L j) s) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi]
    exact hz
  have h := P.zero_readout (P.extension L) s hs ((P.product_identity L s hs).trans prod)
  change InCriticalStrip s ∧ (show LiteralDedekindValue from P.extension L).val s = 0 at h
  exact h.2

/-- A factor's strip zeros cannot accumulate even at a boundary point
where the fixed literal continuation is holomorphic. -/
theorem no_accumulation {H : StripLFamily}
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (L : H.Object) {z : ℂ} (hz : z ≠ 1) :
    z ∉ closure ({s : ℂ | InCriticalStrip s ∧ H.value L s = 0} \ {z}) := by
  intro hlim
  let d : LiteralDedekindValue := P.extension L
  have hsub : ({s : ℂ | InCriticalStrip s ∧ H.value L s = 0} \ {z}) ⊆
      ({s : ℂ | d.val s = 0} \ {z}) := by
    rintro s ⟨⟨hs, hzero⟩, hne⟩
    exact ⟨extension_zero P L hs hzero, hne⟩
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have ha := (literal_holomorphic d).analyticOnNhd isOpen_compl_singleton
  have vanish : Set.EqOn d.val 0 ({1}ᶜ : Set ℂ) :=
    ha.eqOn_zero_of_preconnected_of_mem_closure hc (show z ∈ ({1}ᶜ : Set ℂ) from hz)
      (closure_mono hsub hlim)
  obtain ⟨K, k, nf, D, he⟩ := d.property
  let _ : Field K := k
  let _ : NumberField K := nf
  obtain ⟨w, hw, hn⟩ := continuation_nonzero_on_strip D
  exact hn ((congrFun he w).trans (vanish (strip_avoids_pole hw)))

namespace Scope

private theorem strip_ne_zero {s : ℂ} (hs : InCriticalStrip s) : s ≠ 0 := by
  intro h
  have hp := hs.1
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- A single holomorphic strip function with zeros approaching 0. -/
def sineFamily : StripLFamily where
  Object := Unit
  value := fun _ s => Complex.sin ((Real.pi : ℂ) / s)
  holomorphic := by
    intro _
    have hd : DifferentiableOn ℂ (fun s : ℂ => (Real.pi : ℂ) / s)
        {s | InCriticalStrip s} :=
      (differentiableOn_const (Real.pi : ℂ)).div differentiableOn_id
        (fun _ hs => strip_ne_zero hs)
    exact hd.csin
  nonzero := by
    intro _
    refine ⟨(2 : ℂ) / 3, by norm_num [InCriticalStrip], ?_⟩
    have h : (Real.pi : ℂ) / ((2 : ℂ) / 3) = (Real.pi : ℂ) / 2 + Real.pi := by
      rw [div_div_eq_mul_div]
      ring
    rw [h, Complex.sin_add_pi, Complex.sin_pi_div_two]
    norm_num

theorem reciprocal_zero (n : ℕ) :
    sineFamily.value () (1 / (n : ℂ)) = 0 := by
  change Complex.sin ((Real.pi : ℂ) / (1 / (n : ℂ))) = 0
  rw [div_div_eq_mul_div, div_one, mul_comm, Complex.sin_nat_mul_pi]

theorem reciprocal_strip {n : ℕ} (hn : 1 < n) :
    InCriticalStrip (1 / (n : ℂ)) := by
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  have hp := lt_trans zero_lt_one h
  have hc : ((1 / (n : ℝ) : ℝ) : ℂ) = 1 / (n : ℂ) := by simp
  unfold InCriticalStrip
  rw [← hc, Complex.ofReal_re]
  exact ⟨div_pos zero_lt_one hp, (div_lt_one hp).mpr h⟩

theorem sine_no_product :
    ¬ Nonempty (FiniteHeckeDedekindProduct literalDedekindFamily sineFamily) := by
  rintro ⟨P⟩
  apply no_accumulation P () zero_ne_one
  refine mem_closure_of_tendsto (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)) ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hs := reciprocal_strip hn
  exact ⟨⟨hs, reciprocal_zero n⟩, strip_ne_zero hs⟩

/-- Even the first two covers can be kept unchanged in this example. -/
theorem no_product_with_same_covers (F : RHFamilyData)
    (h1 : ZeroCover F.hecke.marked (grandMarked F.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) F.hecke.marked) :
    ∃ G : RHFamilyData, G.grand = F.grand ∧ G.hecke = F.hecke ∧ G.motivic = F.motivic ∧
      ZeroCover G.hecke.marked (grandMarked G.grand) ∧
      ZeroCover (dedekindMarked literalDedekindFamily) G.hecke.marked ∧
      ¬ Nonempty (FiniteHeckeDedekindProduct literalDedekindFamily G.finiteHecke) :=
  ⟨{ F with finiteHecke := sineFamily }, rfl, rfl, rfl, h1, h2, sine_no_product⟩

end Scope

end Secondgen.Admission.OddURH.WX03

end
