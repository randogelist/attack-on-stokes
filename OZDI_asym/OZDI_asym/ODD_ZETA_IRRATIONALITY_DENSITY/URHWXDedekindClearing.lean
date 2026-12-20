import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindRemainder
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeShared
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHField
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSparseIdentity

/-!
# WX-02. Eliminate a literal source by clearing a character product

Compare D * B and A, where A is a finite product of Dirichlet L-functions.
Only analyticity and a right Dirichlet expansion are needed for B. Keeping
the products multiplied through avoids any assertion about a quotient
at common zeros. Both sparse odd readings and the BX-16 finite test are
available. No line law is needed in the comparison.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.Tower

open Filter NumberField TheEndOfRH
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K]
variable {A B : ℂ → ℂ} {a b : ℕ → ℂ}

def Expansion (A : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (A s)

def OddAgreement (f A B : ℂ → ℂ) : Prop :=
  ∃ᶠ j : ℕ in atTop, f (3 + 2 * (j : ℂ)) * B (3 + 2 * (j : ℂ)) = A (3 + 2 * (j : ℂ))

def difference (K : Type) [Field K] [NumberField K] (a b : ℕ → ℂ) : ℕ → ℂ :=
  LSeries.convolution (WX01.idealCounts K) b - a

theorem product_expansion (hA : CharacterProduct A) : ∃ a, Expansion A a := by
  obtain ⟨a, ha⟩ := hA.data.1.series.2
  exact ⟨a, fun s hs => by simpa only [inv_inv] using ha s hs⟩

private theorem difference_series (D : DedekindContinuation K)
    (ha : Expansion A a) (hb : Expansion B b) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (difference K a b) s (D.value s * B s - A s) := by
  have hc : LSeriesSummable (WX01.idealCounts K) s := by
    by_contra hdiv
    exact zeta_ne_zero K hs (LSeries.eq_zero_of_not_LSeriesSummable _ _ hdiv)
  rw [D.euler_agreement s hs]
  exact (hc.LSeriesHasSum.convolution (hb s hs)).sub (ha s hs)

/-- Arbitrarily late exact odd agreements are equivalent to the finite
coefficient test, with both coefficient sequences fixed in advance. -/
theorem finite_iff_odd (D : DedekindContinuation K) (ha : Expansion A a) (hb : Expansion B b) :
    WX01.FiniteSample.Passes (difference K a b) ↔ OddAgreement D.value A B := by
  have hs := (difference_series D ha hb (show 1 < (2 : ℂ).re by norm_num)).LSeriesSummable
  rw [WX01.FiniteSample.passes_iff hs]
  constructor
  · intro hn
    have hc : ∀ {i : ℕ}, i ≠ 0 → difference K a b i = (0 : ℕ → ℂ) i :=
      fun {i} hi => hn i hi
    unfold OddAgreement
    apply Eventually.frequently
    refine Eventually.of_forall fun j => ?_
    have hr : 1 < (3 + 2 * (j : ℂ)).re := by
      simp
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have he := (difference_series D ha hb hr).LSeries_eq
    rw [LSeries_congr hc _, LSeries_zero, Pi.zero_apply] at he
    exact sub_eq_zero.mp he.symm
  · intro h
    unfold OddAgreement at h
    let x := fun j : ℕ => 3 + 2 * (j : ℝ)
    have hx : Tendsto x atTop atTop := by
      refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) ?_ tendsto_natCast_atTop_atTop
      intro j
      unfold x
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hz : LSeries (difference K a b) = 0 := by
      refine lseries_zero_of_frequent hs hx (h.mono ?_)
      intro j hj
      have hr : 1 < (3 + 2 * (j : ℂ)).re := by
        simp
        linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [show (x j : ℂ) = 3 + 2 * (j : ℂ) by simp [x],
        (difference_series D ha hb hr).LSeries_eq, hj, sub_self]
    have he : (fun r : ℝ => LSeries (difference K a b) (r : ℂ)) =ᶠ[atTop] 0 :=
      Eventually.of_forall fun r => congrFun hz (r : ℂ)
    exact (LSeries_eventually_eq_zero_iff'.mp he).resolve_right
      (hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)).ne

/-- Continue the cross product on the punctured plane. All equalities are
pointwise even when B vanishes. -/
theorem cross_identity (D : DedekindContinuation K)
    (hA : DifferentiableOn ℂ A ({1}ᶜ : Set ℂ)) (hB : DifferentiableOn ℂ B ({1}ᶜ : Set ℂ))
    (ha : Expansion A a) (hb : Expansion B b)
    (h : WX01.FiniteSample.Passes (difference K a b)) :
    ∀ z : ℂ, z ≠ 1 → D.value z * B z = A z := by
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have hs := (difference_series D ha hb (show 1 < (2 : ℂ).re by norm_num)).LSeriesSummable
  have hn := (WX01.FiniteSample.passes_iff hs).mp h
  have hzero : ∀ {i : ℕ}, i ≠ 0 → difference K a b i = (0 : ℕ → ℂ) i :=
    fun {i} hi => hn i hi
  have he : (fun z => D.value z * B z) =ᶠ[𝓝 (2 : ℂ)] A := by
    have h2 : 1 < (2 : ℂ).re := by norm_num
    filter_upwards [(Complex.continuous_re.tendsto 2).eventually (Ioi_mem_nhds h2)] with z hz
    have hv := (difference_series D ha hb (show 1 < z.re from hz)).LSeries_eq
    rw [LSeries_congr hzero _, LSeries_zero, Pi.zero_apply] at hv
    exact sub_eq_zero.mp hv.symm
  have hprod : DifferentiableOn ℂ (fun z => D.value z * B z) ({1}ᶜ : Set ℂ) :=
    D.holomorphic.mul hB
  have hall := (hprod.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hA.analyticOnNhd isOpen_compl_singleton) hc (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) he
  exact fun z hz => hall (show z ∈ ({1}ᶜ : Set ℂ) from hz)

/-- One bound on the cyclotomic level suffices for the entire product,
including repeated factors and imprimitive levels. -/
theorem product_stages (h : CharacterProduct A) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, InCriticalStrip z → A z = 0 → (stage n).val z = 0 := by
  induction h with
  | unit => exact Eventually.of_forall fun _ _ _ hz => (one_ne_zero hz).elim
  | @atom q hq χ =>
    let _ : NeZero q := hq
    filter_upwards [eventually_ge_atTop q] with n hn
    intro z hs hz
    let _ : NeZero n.factorial := ⟨Nat.factorial_ne_zero n⟩
    exact level_of_character χ (Nat.dvd_factorial (Nat.pos_of_ne_zero (NeZero.ne q)) hn) hs hz
  | mul _ _ ihA ihB =>
    filter_upwards [ihA, ihB] with n ha hb
    intro z hs hz
    exact (mul_eq_zero.mp hz).elim (ha z hs) (hb z hs)

theorem captured_of_finite (D : DedekindContinuation K)
    (hA : CharacterProduct A) (hB : DifferentiableOn ℂ B ({1}ᶜ : Set ℂ))
    (ha : Expansion A a) (hb : Expansion B b)
    (h : WX01.FiniteSample.Passes (difference K a b)) :
    Captured D.toLiteralValue := by
  obtain ⟨n, hn⟩ := (product_stages hA).exists
  refine ⟨n, fun z hs hz => hn z hs ?_⟩
  change D.value z = 0 at hz
  rw [← cross_identity D hA.data.2 hB ha hb h z (strip_avoids_pole hs), hz, zero_mul]

theorem captured_of_odd (D : DedekindContinuation K)
    (hA : CharacterProduct A) (hB : CharacterProduct B) (h : OddAgreement D.value A B) :
    Captured D.toLiteralValue := by
  obtain ⟨a, ha⟩ := product_expansion hA
  obtain ⟨b, hb⟩ := product_expansion hB
  exact captured_of_finite D hA hB.data.2 ha hb ((finite_iff_odd D ha hb).mpr h)

/-- The original number field can be any presentation of a full
cyclotomic field. No equality of the underlying field types is used. -/
theorem captured_cyclotomic (D : DedekindContinuation K) (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} ℚ K] : Captured D.toLiteralValue := by
  let E : DedekindContinuation K := {
    value := WX03.Cyclotomic.total m
    holomorphic := (WX03.Cyclotomic.continuation m).holomorphic
    euler_agreement := fun _ hs => WX03.Cyclotomic.factorization m K hs }
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨m, fun z hs hz => ?_⟩
  have he : (WX03.Cyclotomic.continuation m).value z = 0 :=
    (E.eq_of_strip D hs).trans hz
  obtain ⟨χ, hχ, hzχ⟩ := (level_iff m hs).mp he
  exact (stage_iff m hs).mpr ⟨χ, hχ.trans (Nat.dvd_factorial hm le_rfl), hzχ⟩

theorem captured_degree_one (D : DedekindContinuation K) (hK : Module.finrank ℚ K = 1) :
    Captured D.toLiteralValue := by
  refine captured_of_odd D (CharacterProduct.atom (1 : DirichletCharacter ℂ 1))
    CharacterProduct.unit ?_
  unfold OddAgreement
  apply Eventually.frequently
  refine Eventually.of_forall fun j => ?_
  have hr : 1 < (3 + 2 * (j : ℂ)).re := by
    simp
    linarith [Nat.cast_nonneg (α := ℝ) j]
  change D.value (3 + 2 * (j : ℂ)) * 1 =
    (1 : DirichletCharacter ℂ 1).LFunction (3 + 2 * (j : ℂ))
  rw [mul_one, D.euler_agreement _ hr, DirichletCharacter.LFunction_modOne_eq]
  exact dedekind_degree_one hK hr

#print axioms finite_iff_odd
#print axioms cross_identity
#print axioms product_stages
#print axioms captured_of_finite
#print axioms captured_of_odd
#print axioms captured_cyclotomic
#print axioms captured_degree_one

end Secondgen.Admission.OddURH.WX02.Tower

end
