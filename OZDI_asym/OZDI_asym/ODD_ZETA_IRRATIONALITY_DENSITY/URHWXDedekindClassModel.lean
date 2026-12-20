import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassCoefficients

/-!
# WX-02. Transport the class test to a fixed Hecke family

The comparison uses a standard continuation attached to the actual
label. Its pole may lie anywhere on Re s = 1. Only the finite Euler
omission formula identifies that standard with the raw strip function.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open TheEndOfRH
open scoped Classical

structure Row (H : StripLFamily) where
  label : H.Object
  standard : ℂ → ℂ
  regular : ∃ p : ℂ, p.re = 1 ∧ DifferentiableOn ℂ standard ({p}ᶜ : Set ℂ)
  coeff : ℕ → ℂ
  expansion : ∀ s : ℂ, 1 < s.re → LSeriesHasSum coeff s (standard s)
  omissions : WX01.OmitsFactors (H.value label) standard

variable {K : Type} [Field K] [NumberField K] {H : StripLFamily}

/-- The right-hand character model is equivalent to membership of
the positive coefficient sequence. The character is chosen once. -/
theorem Row.member_iff (r : Row H) (K : Type) [Field K] [NumberField K] :
    Member K r.coeff ↔ ∃ χ : ClassCharacter K,
      ∀ s : ℂ, 1 < s.re → r.standard s = series χ s := by
  constructor
  · rintro ⟨χ, ha⟩
    exact ⟨χ, fun s hs => (r.expansion s hs).LSeries_eq.symm.trans (ha.expansion hs).LSeries_eq⟩
  · rintro ⟨χ, he⟩
    have hc (s : ℂ) (hs : 1 < s.re) : LSeriesHasSum r.coeff s (series χ s) := by
      rw [← he s hs]
      exact r.expansion s hs
    exact ⟨χ, fun _ hn => coefficient_unique χ hc hn⟩

theorem Row.identify (r : Row H) (D : DedekindContinuation K)
    (ha : Member K r.coeff) (ht : Pass K r.coeff) :
    ∀ z, InCriticalStrip z → D.value z = r.standard z := by
  have he := (WX01.product_test_iff D (n := 1) (fun _ => r.coeff)
    (fun _ => r.standard) (fun _ => r.regular) (fun _ => r.expansion)).mp
      (singleton_test ha ht)
  intro z hz
  simpa only [Fin.prod_univ_one] using he z hz

theorem Row.transfer (r : Row H) (D : DedekindContinuation K)
    (ha : Member K r.coeff) (ht : Pass K r.coeff) :
    WX01.OmitsFactors (H.value r.label) D.value := by
  obtain ⟨S, q, α, hb, he⟩ := r.omissions
  refine ⟨S, q, α, hb, fun z hz => ?_⟩
  rw [r.identify D ha ht z hz]
  exact he z hz

/-- Only fields already represented by a literal continuation occur. -/
def Supply (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ r : Row H, Member K r.coeff ∧ Pass K r.coeff

/-- Exact strength of this arithmetic route. A single label must work
on the entire strip up to finitely many Euler omissions. -/
def StripMatches (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (D : DedekindContinuation K),
    ∃ L : H.Object, WX01.OmitsFactors (H.value L) D.value

theorem supply_iff (H : StripLFamily) : Supply H ↔ StripMatches H := by
  constructor
  · intro h K f nf D
    obtain ⟨r, ha, ht⟩ := h K ⟨D⟩
    exact ⟨r.label, r.transfer D ha ht⟩
  · intro h K f nf hK
    obtain ⟨D⟩ := hK
    obtain ⟨L, hL⟩ := h K D
    have hs (s : ℂ) (hr : 1 < s.re) :
        LSeriesHasSum (WX01.idealCounts K) s (D.value s) := by
      rw [D.euler_agreement s hr, ← series_one K hr]
      exact (ideal_counts K).expansion hr
    let r : Row H := ⟨L, D.value, ⟨1, Complex.one_re, D.holomorphic⟩,
      WX01.idealCounts K, hs, hL⟩
    exact ⟨r, (checked_iff K (WX01.idealCounts K)).mpr (fun _ _ => rfl)⟩

theorem Supply.witness (h : Supply H) (d : LiteralDedekindValue) :
    ∃ L : H.Object, ∀ z : ℂ, InCriticalStrip z → (H.value L z = 0 ↔ d.val z = 0) := by
  obtain ⟨K, f, nf, D, he⟩ := d.property
  let _ : Field K := f
  let _ : NumberField K := nf
  obtain ⟨L, hL⟩ := (supply_iff H).mp h K D
  refine ⟨L, fun z hz => ?_⟩
  rw [← he]
  constructor
  · intro hv
    obtain ⟨v, hrec⟩ := hL.recover hz
    rw [hrec, hv, mul_zero]
  · intro hv
    obtain ⟨_, _, _, _, hm⟩ := hL
    rw [hm z hz, hv, zero_mul]

theorem Supply.cover (h : Supply H) :
    ZeroCover (dedekindMarked literalDedekindFamily) H.marked := by
  intro d z hz
  change LiteralDedekindValue at d
  change InCriticalStrip z ∧ d.val z = 0 at hz
  obtain ⟨L, hL⟩ := h.witness d
  exact ⟨L, hz.1, (hL z hz.1).mpr hz.2⟩

/-- A packet need only have nonzero total trace. The argument extracts
the actual row that passes, even if the labels have repetitions. -/
def Packets (H : StripLFamily) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ (m : ℕ) (rows : Fin m → Row H) (χ : Fin m → ClassCharacter K),
      (∀ i, Same (rows i).coeff (coefficient (χ i))) ∧ traceTotal χ ≠ 0

theorem packets_iff (H : StripLFamily) : Packets H ↔ Supply H := by
  constructor
  · intro h K f nf hK
    obtain ⟨m, rows, χ, ha, ht⟩ := h K hK
    obtain ⟨i, hi⟩ := (traceTotal_ne_zero_iff χ).mp ht
    exact ⟨rows i, ⟨χ i, ha i⟩, (pass_iff (ha i)).mpr hi⟩
  · intro h K f nf hK
    obtain ⟨r, ⟨χ, ha⟩, ht⟩ := h K hK
    refine ⟨1, fun _ => r, fun _ => χ, fun _ => ha, ?_⟩
    exact (traceTotal_ne_zero_iff _).mpr ⟨(0 : Fin 1), (pass_iff ha).mp ht⟩

theorem trivial_supply : Supply trivialHeckeSector := by
  apply (supply_iff _).mpr
  intro K f nf D
  exact ⟨D.toLiteralValue, WX01.OmitsFactors.of_eq (fun _ _ => rfl)⟩

#print axioms Row.member_iff
#print axioms Row.transfer
#print axioms supply_iff
#print axioms Supply.witness
#print axioms Supply.cover
#print axioms packets_iff
#print axioms trivial_supply

end Secondgen.Admission.OddURH.WX02.ClassTest

end
