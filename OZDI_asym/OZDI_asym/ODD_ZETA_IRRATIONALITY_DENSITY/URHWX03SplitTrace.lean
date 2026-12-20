import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03PrimeBasis
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03LocalTests

/-!
# WX-03. A converse for a trace comparison on the same list

A literal list suffices for the provider. To obtain the stronger
trace comparison on that list one must also recover every column
from prime columns. No field data for unrelated lists are required.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.EulerModel

open TheEndOfRH NumberField Probes

variable {H : StripLFamily} (M : EulerModel H) {k : ℕ} (f : Fin k → H.Object)

def listColumn (m : ℕ) (i : Fin k) := (M.row (f i)).coeff m

def PrimeSpan := Spanning (M.listColumn f) Nat.Prime

def Compared (H : StripLFamily) {k : ℕ} (f : Fin k → H.Object)
    (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ T : TraceList k (dedekindZeta K),
    T.Passes ∧ ∀ i, StripMatch (H.value (f i)) (T.value i)

variable (K : Type) [Field K] [NumberField K]

theorem span_of_comparison (h : Compared H f K) : M.PrimeSpan f := by
  obtain ⟨T, ht, hm⟩ := h
  let _ : Finite T.Classes := T.finite_classes
  apply of_classes (M.listColumn f) T.coeff T.trace
  · intro x
    obtain ⟨p, hp, he, _⟩ := T.good_prime x
    exact ⟨⟨p, hp⟩, he⟩
  · exact funext fun i => (M.row (f i)).support 0 not_isPrimePow_zero
  · intro m hn i
    have hs : StripMatch (M.row (f i)).value (T.primitive i) := by
      apply match_of_strip
      intro s hstrip
      have he := (hm i).eq (H.holomorphic (f i)) (T.regular_value i) hstrip
      rw [TraceList.value, ht.2 i s, mul_one] at he
      exact (M.value (f i) hstrip).symm.trans he
    obtain ⟨z, hz, he⟩ := hs
    have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hv := (M.row (f i)).regular.analyticOnNhd isOpen_compl_singleton
    have ha := hv.eqOn_of_preconnected_of_frequently_eq
      ((T.regular i).analyticOnNhd isOpen_compl_singleton) hc (strip_avoids_pole hz) he
    refine (M.row (f i)).expansion.coeff_eq (T.factor_log i) (fun s hrs => ha ?_) hn
    change s ≠ 1
    intro h1
    rw [h1, Complex.one_re] at hrs
    exact lt_irrefl _ hrs

theorem compared_iff :
    Compared H f K ↔ (M.total f).coeff = Descent.fieldRow K ∧ M.PrimeSpan f := by
  constructor
  · intro h
    refine ⟨(M.fixed_iff f K).mp ?_, M.span_of_comparison f K h⟩
    obtain ⟨T, ht, hm⟩ := h
    obtain ⟨D, hd⟩ := (TraceList.continuation_iff (K := K) T).mpr ht
    refine ⟨D, fun s hs => (hd s hs).trans ?_⟩
    exact Finset.prod_congr rfl fun i _ =>
      ((hm i).eq (H.holomorphic (f i)) (T.regular_value i) hs).symm
  · rintro ⟨he, h⟩
    obtain ⟨S, hp, _, hs⟩ := (Probes.prime_iff (M.listColumn f)).mp h
    let r := fun i => sample S (M.row (f i)).coeff
    have hr (i : Fin k) : hs.interpolate (r i) = (M.row (f i)).coeff := hs.recover i
    have hf : hs.interpolate (∑ i, r i) = Descent.fieldRow K := by
      rw [map_sum]
      exact (Finset.sum_congr rfl fun i _ => hr i).trans he
    let T : TraceList k (dedekindZeta K) := {
      Classes := ↥S
      finite_classes := inferInstance
      coeff := hs.interpolate
      trace := r
      fixed := ∑ i, r i
      primitive := fun i => (M.row (f i)).value
      regular := fun i => (M.row (f i)).regular
      correction := fun _ _ => 1
      entire := fun _ => differentiable_const _
      deletion := fun _ => Or.inl (fun _ => rfl)
      error := fun _ => 0
      factor_log := fun i => by rw [hr]; exact (M.row (f i)).expansion
      correction_log := fun _ =>
        ⟨rfl, fun _ _ => ⟨LSeriesSummable_zero, by simp [LSeries_zero]⟩⟩
      field_log := by rw [hf]; exact Descent.row_log K
      good_prime := fun i => ⟨i.val, hp _ i.property, fun F => hs.eval F i, fun _ => rfl⟩ }
    refine ⟨T, ⟨rfl, fun _ _ => rfl⟩, fun i => match_of_strip fun s hs' => ?_⟩
    change H.value (f i) s = (M.row (f i)).value s * 1
    rw [mul_one]
    exact M.value (f i) hs'

theorem trace_iff (L : H.Object) :
    TraceAt H L ↔ ∃ (j : ℕ) (g : Fin j → H.Object), (∃ i, g i = L) ∧ M.PrimeSpan g ∧
      ∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (g i) s := by
  constructor
  · rintro ⟨j, g, hg, F, a, b, T, ht, hm⟩
    let _ : Field F := a
    let _ : NumberField F := b
    obtain ⟨he, hs⟩ := (M.compared_iff g F).mp ⟨T, ht, hm⟩
    obtain ⟨D, hd⟩ := (M.fixed_iff g F).mpr he
    exact ⟨j, g, hg, hs, D.toLiteralValue, hd⟩
  · rintro ⟨j, g, hg, hs, d, hd⟩
    obtain ⟨F, a, b, D, he⟩ := d.property
    let _ : Field F := a
    let _ : NumberField F := b
    exact ⟨j, g, hg, F, a, b, (M.compared_iff g F).mpr
      ⟨(M.fixed_iff g F).mp ⟨D, fun s hz => (congrFun he s).trans (hd s hz)⟩, hs⟩⟩

theorem mixed_iff :
    MixedSupply H ↔ ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
      ∀ s, InCriticalStrip s → d.val s = H.value L s) → CyclicAt H L ∨
        ∃ (j : ℕ) (g : Fin j → H.Object), (∃ i, g i = L) ∧ M.PrimeSpan g ∧
          ∃ d : LiteralDedekindValue, ∀ s, InCriticalStrip s → d.val s = ∏ i, H.value (g i) s := by
  unfold MixedSupply
  simp only [M.trace_iff]

end Secondgen.Admission.OddURH.WX03.EulerModel

end
