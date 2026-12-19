import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekind
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHField

/-!
# WX-02. Tests of the arithmetic and analytic hypotheses

Both examples use the actual literal carrier. Neither changes the
selected family. The second keeps every Euler factor to the right of one
but replaces all strip values by one. This separates strip holomorphy
from analytic continuation across the intervening boundary.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02

open Filter NumberField TheEndOfRH MeasureTheory
open scoped Topology Classical

/-- A positive test of the full product with all represented fields. -/
theorem trivial_samples : FullSamples trivialHeckeSector :=
  (full_samples_iff trivialHeckeSector).mpr trivialSector_values

/-- A finite deletion preserves the nonzero right residue at one. -/
theorem corrected_residue {K : Type} [Field K] [NumberField K]
    (D : DedekindContinuation K) (Q : Finset (Place K)) :
    Tendsto (fun r : ℝ => ((r : ℂ) - 1) * (D.value r * correction Q r))
      (𝓝[>] (1 : ℝ)) (𝓝 ((dedekindZeta_residue K : ℂ) * correction Q 1)) ∧
      (dedekindZeta_residue K : ℂ) * correction Q 1 ≠ 0 := by
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hζ : Tendsto (fun r : ℝ => ((r : ℂ) - 1) * dedekindZeta K r)
      (𝓝[>] (1 : ℝ)) (𝓝 (dedekindZeta_residue K : ℂ)) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    (correction_ne_zero Q (by simp))⟩
  refine (hζ.mul (((correction_entire Q).continuous.tendsto 1).comp hr)).congr' ?_
  refine eventually_nhdsWithin_of_forall fun r hr' => ?_
  change ((r : ℂ) - 1) * dedekindZeta K r * correction Q r =
    ((r : ℂ) - 1) * (D.value r * correction Q r)
  rw [D.euler_agreement r (show 1 < r from hr'), mul_assoc]

namespace Scope

def disconnected : StripLFamily where
  Object := LiteralDedekindValue
  value := fun d s => if InCriticalStrip s then 1 else d.val s
  holomorphic := fun _ => (differentiableOn_const (1 : ℂ)).congr fun _ hs => if_pos hs
  nonzero := by
    have hs : InCriticalStrip ((1 : ℂ) / 2) := by norm_num [InCriticalStrip]
    exact fun _ => ⟨_, hs, by rw [if_pos hs]; exact one_ne_zero⟩

theorem no_mark (L : disconnected.Object) (ρ : ℂ) :
    ¬ disconnected.marked.nontrivialZero L ρ := by
  intro h
  change LiteralDedekindValue at L
  change InCriticalStrip ρ ∧ (if InCriticalStrip ρ then (1 : ℂ) else L.val ρ) = 0 at h
  have hz := h.2
  rw [if_pos h.1] at hz
  exact one_ne_zero hz

def RightProducts (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ L : H.Object, ∀ s : ℂ, 1 < s.re →
      HasProd (localFactor (∅ : Finset (Place K)) s) (H.value L s)

theorem disconnected_right : RightProducts disconnected := by
  intro K f nf hK
  obtain ⟨D⟩ := hK
  refine ⟨D.toLiteralValue, fun s hs => ?_⟩
  have hn : ¬ InCriticalStrip s := fun h => hs.not_ge h.2.le
  change HasProd _ (if InCriticalStrip s then 1 else D.value s)
  rw [if_neg hn, D.euler_agreement s hs]
  simpa only [correction, Finset.prod_empty, mul_one] using
    trivial_euler (∅ : Finset (Place K)) hs

/-- Even the full complex Euler products cannot supply the connected
realization from the strip-family signature. This needs no zero-existence theorem. -/
theorem disconnected_no_realization : ¬ EulerRealization disconnected := by
  intro h
  let D : DedekindContinuation ℚ := {
    value := riemannZeta
    holomorphic := fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    euler_agreement := fun _ hs => (dedekind_degree_one (K := ℚ) (by simp) hs).symm }
  obtain ⟨Q, U, ho, hc, ht, hp, hu, hm⟩ := h ℚ ⟨D⟩
  obtain ⟨L, _, he⟩ := hm.identify D ho hc ht hp
  have hs : IsOpen {s : ℂ | InCriticalStrip s} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hmid : InCriticalStrip ((1 : ℂ) / 2) := by norm_num [InCriticalStrip]
  have heq : (fun s => D.value s * correction Q s) =ᶠ[𝓝 ((1 : ℂ) / 2)] (fun _ => 1) := by
    filter_upwards [hs.mem_nhds hmid] with s hstrip
    exact (he (hu hstrip)).symm.trans (if_pos hstrip)
  have hd : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) ({1}ᶜ : Set ℂ) := differentiableOn_const _
  have hall := ((D.holomorphic.mul (correction_entire Q).differentiableOn).analyticOnNhd
    isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
      (hd.analyticOnNhd isOpen_compl_singleton)
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (strip_avoids_pole hmid) heq
  obtain ⟨hlim, hn⟩ := corrected_residue D Q
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun r : ℝ => (r : ℂ) - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa only [sub_self] using hr.sub_const 1
  apply hn
  refine tendsto_nhds_unique hlim (hz.congr' ?_)
  refine eventually_nhdsWithin_of_forall fun r hr' => ?_
  have hne : (r : ℂ) ≠ 1 := fun e => (show 1 < r from hr').ne' (Complex.ofReal_injective e)
  change (r : ℂ) - 1 = ((r : ℂ) - 1) * (D.value r * correction Q r)
  rw [show D.value r * correction Q r = 1 from hall hne, mul_one]

/-- The exact zero-cover boundary is separate. A single literal strip
zero would refute a uniform cover theorem based only on RightProducts. -/
theorem right_products_cover_iff :
    (∀ H : StripLFamily, RightProducts H →
      ZeroCover (dedekindMarked literalDedekindFamily) H.marked) ↔
    ∀ d : LiteralDedekindValue, ∀ ρ : ℂ, InCriticalStrip ρ → d.val ρ ≠ 0 := by
  constructor
  · intro h d ρ hs hz
    obtain ⟨L, hL⟩ := h disconnected disconnected_right d ρ ⟨hs, hz⟩
    exact no_mark L ρ hL
  · exact fun h _ _ d ρ hz => (h d ρ hz.1 hz.2).elim

/-- Keep literal Dedekind values and use the genuine one-factor finite
sector. Both readout sectors have objects and empty mark predicates. -/
def testFamily : RHFamilyData where
  grand := {
    Datum := Unit
    nontrivialZero := fun _ _ => False
    primeStatistic := fun _ _ _ => 0
    zeroStatistic := fun _ _ => 0 }
  hecke := disconnected
  dedekind := literalDedekindFamily
  finiteHecke := trivialHeckeSector
  artin := ⟨Unit, fun _ _ => 0⟩
  motivic := disconnected

private def emptyReadout {Z : ℂ → Prop} (hn : ∀ s, ¬ Z s) :
    AxisReadout Z oddAnchor 0 0 where
  divisor := 0
  grows := oddAnchor_grows
  atom := fun s hs => (hn s hs).elim
  support := by simp [ae_zero]
  integrable := fun _ => integrable_zero_measure
  gap := fun _ => by simp

/-- H-01 and H-03 through H-07 can coexist with full right products.
The same uniform estimate works for both sectors and every anchor. -/
theorem other_six :
    ZeroCover testFamily.hecke.marked (grandMarked testFamily.grand) ∧
    Nonempty (FiniteHeckeDedekindProduct literalDedekindFamily testFamily.finiteHecke) ∧
    (∀ g, Nonempty (AxisReadout (testFamily.grand.nontrivialZero g) oddAnchor 0 0)) ∧
    (∀ m, Nonempty (AxisReadout (testFamily.motivic.marked.nontrivialZero m) oddAnchor 0 0)) ∧
    (∀ J : ℕ, ∃ j ≥ J, oddAnchor j * ((0 : ℝ) - 0) ≤ 1) ∧
    RightProducts testFamily.hecke :=
  ⟨fun L ρ hz => (no_mark L ρ hz).elim, ⟨trivialSector_product⟩,
    fun _ => ⟨emptyReadout (Z := fun _ => False) fun _ h => h⟩,
    fun m => ⟨emptyReadout (no_mark m)⟩,
    fun J => ⟨J, le_rfl, by simp⟩, disconnected_right⟩

theorem no_cover_of_literal_zero (d : LiteralDedekindValue) {ρ : ℂ}
    (hs : InCriticalStrip ρ) (hz : d.val ρ = 0) :
    ¬ ZeroCover (dedekindMarked literalDedekindFamily) testFamily.hecke.marked := by
  intro h
  obtain ⟨L, hL⟩ := h d ρ ⟨hs, hz⟩
  exact no_mark L ρ hL

end Scope

#print axioms trivial_samples
#print axioms corrected_residue
#print axioms Scope.disconnected_right
#print axioms Scope.disconnected_no_realization
#print axioms Scope.right_products_cover_iff
#print axioms Scope.other_six
#print axioms Scope.no_cover_of_literal_zero

end Secondgen.Admission.OddURH.WX02

end
