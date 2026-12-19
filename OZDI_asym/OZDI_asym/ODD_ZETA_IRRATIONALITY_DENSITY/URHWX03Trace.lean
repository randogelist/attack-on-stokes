import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03
import Mathlib.NumberTheory.LSeries.Injectivity

/-!
# WX-03. Mixed lists and the character test for a proposed field

The common coefficient map encodes the logarithmic Artin local factors.
The user of the criterion supplies its arithmetic interpretation, including
the target permutation character and good primes representing the classes.
The proof recovers the character identity from analytic equality and checks
the finite Euler corrections separately.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open Filter Set TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology

/-- A logarithm given by a normalized, absolutely convergent Dirichlet series.
There is no choice of a principal logarithm on the entire half-plane. -/
structure EulerLog (a : ℕ → ℂ) (F : ℂ → ℂ) : Prop where
  unit_coeff : a 1 = 0
  right : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ F s = Complex.exp (LSeries a s)

namespace EulerLog

variable {a b : ℕ → ℂ} {F G : ℂ → ℂ}

theorem finite_abscissa (h : EulerLog a F) : LSeries.abscissaOfAbsConv a < ⊤ :=
  (h.right 2 (by norm_num)).1.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)

theorem eventual_log (h : EulerLog a F) :
    ∀ᶠ x : ℝ in atTop, Complex.log (F x) = LSeries a x := by
  have ht := LSeries.tendsto_atTop h.finite_abscissa
  rw [h.unit_coeff] at ht
  have hi : Tendsto (fun x : ℝ => (LSeries a x).im) atTop (𝓝 0) :=
    (Complex.continuous_im.tendsto (0 : ℂ)).comp ht
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hi.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)] with x hx hπ
  rw [(h.right x hx).2]
  exact Complex.log_exp hπ.1 hπ.2.le

theorem coeff_eq (ha : EulerLog a F) (hb : EulerLog b G)
    (h : ∀ s : ℂ, 1 < s.re → F s = G s) {n : ℕ} (hn : n ≠ 0) :
    a n = b n := by
  have he : (fun x : ℝ => LSeries a x) =ᶠ[atTop] fun x => LSeries b x := by
    filter_upwards [ha.eventual_log, hb.eventual_log, eventually_gt_atTop (1 : ℝ)]
      with x hf hg hx
    exact hf.symm.trans ((congrArg Complex.log (h x hx)).trans hg)
  exact LSeries.eq_of_LSeries_eventually_eq ha.finite_abscissa hb.finite_abscissa he hn

theorem mul (ha : EulerLog a F) (hb : EulerLog b G) :
    EulerLog (a + b) (fun s => F s * G s) where
  unit_coeff := by rw [Pi.add_apply, ha.unit_coeff, hb.unit_coeff, zero_add]
  right := by
    intro s hs
    obtain ⟨sa, ea⟩ := ha.right s hs
    obtain ⟨sb, eb⟩ := hb.right s hs
    exact ⟨sa.add sb, by rw [ea, eb, LSeries_add sa sb, Complex.exp_add]⟩

theorem prod {n : ℕ} {u : Fin n → ℕ → ℂ} {v : Fin n → ℂ → ℂ}
    (h : ∀ i, EulerLog (u i) (v i)) :
    EulerLog (∑ i, u i) (fun s => ∏ i, v i s) where
  unit_coeff := by
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (h i).unit_coeff
  right := by
    intro s hs
    have hu : ∀ i ∈ (Finset.univ : Finset (Fin n)), LSeriesSummable (u i) s :=
      fun i _ => ((h i).right s hs).1
    refine ⟨LSeriesSummable.sum hu, ?_⟩
    rw [LSeries_sum hu, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => ((h i).right s hs).2

end EulerLog

/-- A nonempty finite deletion has a zero. The complex logarithms here
are used at individual nonzero constants, never as global branches. -/
theorem correction_cases (S : Finset ℕ) (q : ℕ → ℕ) (a : ℕ → ℂ)
    (hq : ∀ i ∈ S, 1 < q i) (ha : ∀ i ∈ S, a i ≠ 0) :
    (∀ s : ℂ, (∏ i ∈ S, (1 - a i * (q i : ℂ) ^ (-s))) = 1) ∨
      ∃ z : ℂ, (∏ i ∈ S, (1 - a i * (q i : ℂ) ^ (-z))) = 0 := by
  rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · left
    simp [h]
  · have hn := hq i hi
    have hc : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans Nat.zero_lt_one hn).ne'
    have h1 : (q i : ℂ) ≠ 1 := by exact_mod_cast hn.ne'
    have hl : Complex.log (q i : ℂ) ≠ 0 := by
      intro he
      have h := Complex.exp_log hc
      rw [he, Complex.exp_zero] at h
      exact h1 h.symm
    right
    refine ⟨Complex.log (a i) / Complex.log (q i : ℂ), ?_⟩
    apply Finset.prod_eq_zero hi
    rw [Complex.cpow_def_of_ne_zero hc, mul_neg, mul_div_cancel₀ _ hl,
      Complex.exp_neg, Complex.exp_log (ha i hi), mul_inv_cancel₀ (ha i hi), sub_self]

/-- For an arithmetic application the classes belong to a common Galois
group over Q. At a good prime in class c the first log coefficient is
the trace at c, and none of the finite corrections contributes there.
The coefficient map also accounts for inertia at the other primes. -/
structure TraceList (n : ℕ) (Z : ℂ → ℂ) where
  Classes : Type
  finite_classes : Finite Classes
  coeff : (Classes → ℂ) →ₗ[ℂ] (ℕ → ℂ)
  trace : Fin n → Classes → ℂ
  fixed : Classes → ℂ
  primitive : Fin n → ℂ → ℂ
  regular : ∀ i, DifferentiableOn ℂ (primitive i) ({1}ᶜ : Set ℂ)
  correction : Fin n → ℂ → ℂ
  entire : ∀ i, Differentiable ℂ (correction i)
  deletion : ∀ i, (∀ s, correction i s = 1) ∨ ∃ z, correction i z = 0
  error : Fin n → ℕ → ℂ
  factor_log : ∀ i, EulerLog (coeff (trace i)) (primitive i)
  correction_log : ∀ i, EulerLog (error i) (correction i)
  field_log : EulerLog (coeff fixed) Z
  good_prime : ∀ c, ∃ p : ℕ, p.Prime ∧ (∀ χ, coeff χ p = χ c) ∧ ∀ i, error i p = 0

namespace TraceList

variable {n : ℕ} {Z : ℂ → ℂ} (T : TraceList n Z)

def value (i : Fin n) (s : ℂ) : ℂ := T.primitive i s * T.correction i s

theorem regular_value (i : Fin n) :
    DifferentiableOn ℂ (T.value i) ({1}ᶜ : Set ℂ) :=
  (T.regular i).mul (T.entire i).differentiableOn

def Passes : Prop :=
  (∑ i, T.trace i) = T.fixed ∧ ∀ i s, T.correction i s = 1

theorem trace_eq (h : ∀ s : ℂ, 1 < s.re → (∏ i, T.value i s) = Z s) :
    (∑ i, T.trace i) = T.fixed := by
  have hlog : EulerLog (∑ i, (T.coeff (T.trace i) + T.error i))
      (fun s => ∏ i, T.value i s) :=
    EulerLog.prod (u := fun i => T.coeff (T.trace i) + T.error i) (v := T.value)
      (fun i => (T.factor_log i).mul (T.correction_log i))
  funext c
  obtain ⟨p, hp, heval, misses⟩ := T.good_prime c
  have he := hlog.coeff_eq T.field_log h hp.ne_zero
  simpa only [Finset.sum_apply, Pi.add_apply, heval, misses, add_zero] using he

theorem primitive_eq (h : (∑ i, T.trace i) = T.fixed) (s : ℂ) (hs : 1 < s.re) :
    (∏ i, T.primitive i s) = Z s := by
  have hlog := EulerLog.prod (u := fun i => T.coeff (T.trace i)) (v := T.primitive)
    T.factor_log
  have hc : (∑ i, T.coeff (T.trace i)) = T.coeff T.fixed := by rw [← map_sum, h]
  rw [hc] at hlog
  exact (hlog.right s hs).2.trans (T.field_log.right s hs).2.symm

/-- Good primes recover the character. Analytic uniqueness then rules
out every deleted factor, including those above the exceptional primes. -/
theorem right_iff :
    (∀ s : ℂ, 1 < s.re → (∏ i, T.value i s) = Z s) ↔ T.Passes := by
  constructor
  · intro h
    have ht := T.trace_eq h
    refine ⟨ht, ?_⟩
    let R : ℂ → ℂ := fun s => ∏ i, T.correction i s
    have hr : DifferentiableOn ℂ R univ :=
      DifferentiableOn.fun_finsetProd fun i _ => (T.entire i).differentiableOn
    have hone : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) univ := differentiableOn_const _
    have near : R =ᶠ[𝓝 (2 : ℂ)] (fun _ => (1 : ℂ)) := by
      have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
      filter_upwards [ho.mem_nhds h2] with s hs
      have hz : Z s ≠ 0 := by
        rw [(T.field_log.right s hs).2]
        exact Complex.exp_ne_zero _
      have he := h s hs
      unfold value at he
      rw [Finset.prod_mul_distrib, T.primitive_eq ht s hs] at he
      exact mul_left_cancel₀ hz (he.trans (mul_one (Z s)).symm)
    have allR : Set.EqOn R (fun _ => (1 : ℂ)) univ :=
      (hr.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
        (hone.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ _) near
    intro i
    rcases T.deletion i with ok | ⟨z, hz⟩
    · exact ok
    · have hzero : R z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      exact (one_ne_zero ((allR (mem_univ z)).symm.trans hzero)).elim
  · rintro ⟨ht, hc⟩ s hs
    simp only [value, hc, mul_one]
    exact T.primitive_eq ht s hs

/-- The target field is fixed. Neither direction assumes it satisfies RH. -/
theorem continuation_iff {K : Type} [Field K] [NumberField K]
    (B : TraceList n (NumberField.dedekindZeta K)) :
    (∃ D : DedekindContinuation K, ∀ s, InCriticalStrip s →
      D.value s = ∏ i, B.value i s) ↔ B.Passes := by
  have hol : DifferentiableOn ℂ (fun s => ∏ i, B.value i s) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.fun_finsetProd fun i _ => B.regular_value i
  rw [← B.right_iff]
  constructor
  · rintro ⟨D, he⟩
    have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    obtain ⟨z, hz, hh⟩ := match_of_strip (a := D.value) (b := fun s => ∏ i, B.value i s) he
    have hd := D.holomorphic.analyticOnNhd isOpen_compl_singleton
    have heq := hd.eqOn_of_preconnected_of_frequently_eq (hol.analyticOnNhd isOpen_compl_singleton)
      hc (show z ∈ ({1}ᶜ : Set ℂ) from strip_avoids_pole hz) hh
    intro s hs
    have hne : s ≠ 1 := by
      intro h1
      rw [h1, Complex.one_re] at hs
      exact lt_irrefl _ hs
    exact (heq hne).symm.trans (D.euler_agreement s hs)
  · intro he
    exact ⟨⟨fun s => ∏ i, B.value i s, hol, he⟩, fun _ _ => rfl⟩

end TraceList

/-- A proposed mixed list must use selected objects and include L itself. -/
def TraceAt (H : StripLFamily) (L : H.Object) : Prop :=
  ∃ (n : ℕ) (f : Fin n → H.Object), (∃ i, f i = L) ∧
    ∃ (K : Type) (k : Field K) (nf : @NumberField K k)
      (T : TraceList n (@NumberField.dedekindZeta K k nf)),
      T.Passes ∧ ∀ i, StripMatch (H.value (f i)) (T.value i)

theorem TraceAt.literalList {H : StripLFamily} {L : H.Object}
    (h : TraceAt H L) : LiteralList H L := by
  obtain ⟨n, f, hf, K, k, nf, T, pass, matchesAt⟩ := h
  let _ : Field K := k
  let _ : NumberField K := nf
  obtain ⟨D, hD⟩ := (TraceList.continuation_iff (K := K) T).mpr pass
  refine ⟨D.toLiteralValue, n, f, hf, fun s hs => (hD s hs).trans ?_⟩
  apply Finset.prod_congr rfl
  intro i _
  exact ((matchesAt i).eq (H.holomorphic (f i)) (T.regular_value i) hs).symm

def MixedSupply (H : StripLFamily) : Prop :=
  ∀ L : H.Object, (¬ ∃ d : LiteralDedekindValue,
      ∀ s, InCriticalStrip s → d.val s = H.value L s) → CyclicAt H L ∨ TraceAt H L

theorem ResidualCyclicPowers.mixed {H : StripLFamily} (h : ResidualCyclicPowers H) :
    MixedSupply H :=
  fun L hL => Or.inl (h L hL)

theorem residual_of_mixed {H : StripLFamily} (h : MixedSupply H) : ResidualProducts H :=
  fun L hL => (h L hL).elim CyclicAt.literalList TraceAt.literalList

def mixedProduct (h : MixedSupply selectedFamilies.finiteHecke) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  Classical.choose ((literalProduct_iff_residual _).mpr (residual_of_mixed h))

theorem mixedProduct_value (h : MixedSupply selectedFamilies.finiteHecke)
    (d : LiteralDedekindValue) : (mixedProduct h).dedekindValue d = d.val :=
  Classical.choose_spec ((literalProduct_iff_residual _).mpr (residual_of_mixed h)) d

theorem mixed_zero_cover (h : MixedSupply selectedFamilies.finiteHecke) :
    ZeroCover selectedFamilies.finiteHecke.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover (mixedProduct h)

end Secondgen.Admission.OddURH.WX03

end
