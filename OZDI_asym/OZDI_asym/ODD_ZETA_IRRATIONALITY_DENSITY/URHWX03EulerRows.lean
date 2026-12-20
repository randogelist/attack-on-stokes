import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03FieldLog

/-!
# WX-03. Normalized Euler rows and their strip restrictions

A row records one continuation, its logarithmic coefficients and
support on prime powers. The value at the pole is never compared.
At index zero support removes the ambiguity of an L-series.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH NumberField Set

structure EulerRow where
  value : ℂ → ℂ
  regular : DifferentiableOn ℂ value ({1}ᶜ : Set ℂ)
  coeff : ℕ → ℂ
  support : ∀ m, ¬ IsPrimePow m → coeff m = 0
  expansion : EulerLog coeff value

namespace EulerRow

variable (R S : EulerRow)

def product {k : ℕ} (a : Fin k → EulerRow) : EulerRow where
  value s := ∏ i, (a i).value s
  regular := DifferentiableOn.fun_finsetProd fun i _ => (a i).regular
  coeff := ∑ i, (a i).coeff
  support m hm := by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (a i).support m hm
  expansion := EulerLog.prod (u := fun i => (a i).coeff) (v := fun i => (a i).value)
    fun i => (a i).expansion

private theorem domain_connected : IsPreconnected ({1}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected

theorem off_one (h : StripMatch R.value S.value) :
    Set.EqOn R.value S.value ({1}ᶜ : Set ℂ) := by
  obtain ⟨z, hz, he⟩ := h
  exact (R.regular.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_frequently_eq
    (S.regular.analyticOnNhd isOpen_compl_singleton) domain_connected (strip_avoids_pole hz) he

theorem equal_coeff (h : StripMatch R.value S.value) : R.coeff = S.coeff := by
  funext m
  by_cases hm : m = 0
  · subst m
    rw [R.support 0 not_isPrimePow_zero, S.support 0 not_isPrimePow_zero]
  · refine R.expansion.coeff_eq S.expansion ?_ hm
    intro s hs
    apply R.off_one S h
    change s ≠ 1
    intro he
    rw [he, Complex.one_re] at hs
    exact lt_irrefl _ hs

variable (K : Type) [Field K] [NumberField K]

def ofField (D : DedekindContinuation K) : EulerRow where
  value := D.value
  regular := D.holomorphic
  coeff := Descent.fieldRow K
  support _ := Descent.row_support K
  expansion := by
    have h := Descent.row_log K
    exact ⟨h.unit_coeff, fun s hs =>
      ⟨(h.right s hs).1, (D.euler_agreement s hs).trans (h.right s hs).2⟩⟩

def continuation (h : R.coeff = Descent.fieldRow K) : DedekindContinuation K where
  value := R.value
  holomorphic := R.regular
  euler_agreement s hs := by
    rw [(R.expansion.right s hs).2, ((Descent.row_log K).right s hs).2, h]

theorem field_iff :
    (∃ D : DedekindContinuation K, ∀ s, InCriticalStrip s → D.value s = R.value s) ↔
      R.coeff = Descent.fieldRow K := by
  constructor
  · rintro ⟨D, hd⟩
    exact R.equal_coeff (ofField K D) (match_of_strip fun s hs => (hd s hs).symm)
  · exact fun h => ⟨R.continuation K h, fun _ _ => rfl⟩

end EulerRow

structure EulerModel (H : StripLFamily) where
  row : H.Object → EulerRow
  identify : ∀ L, StripMatch (H.value L) (row L).value
  width : H.Object → ℕ
  positive : ∀ L, 0 < width L

namespace EulerModel

variable {H : StripLFamily} (M : EulerModel H) {k : ℕ} (f : Fin k → H.Object)

def total := EulerRow.product (fun i => M.row (f i))

theorem value (L : H.Object) {s : ℂ} (hs : InCriticalStrip s) :
    H.value L s = (M.row L).value s :=
  (M.identify L).eq (H.holomorphic L) (M.row L).regular hs

theorem total_value {s : ℂ} (hs : InCriticalStrip s) :
    (M.total f).value s = ∏ i, H.value (f i) s :=
  Finset.prod_congr rfl fun i _ => (M.value (f i) hs).symm

theorem total_coeff (m : ℕ) : (M.total f).coeff m = ∑ i, (M.row (f i)).coeff m :=
  Finset.sum_apply _ _ _

theorem fixed_iff (K : Type) [Field K] [NumberField K] :
    (∃ D : DedekindContinuation K, ∀ s, InCriticalStrip s → D.value s = ∏ i, H.value (f i) s) ↔
      (M.total f).coeff = Descent.fieldRow K := by
  rw [← (M.total f).field_iff K]
  exact exists_congr fun _ => forall_congr' fun _ => forall_congr' fun hs => by
    rw [M.total_value f hs]

end EulerModel

end Secondgen.Admission.OddURH.WX03

end
