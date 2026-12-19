import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXTrivial
import LanglandsAssembly.GrandRHArithmeticSkeleton
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# WX-01. Same-point transfer from general Hecke to Grand

Two sufficient constructions for the fixed selected family. The first uses
the degree-one part of an arithmetic encoding. The second derives a strip
identity from odd samples and the right-half-plane gamma expansion.
Neither construction supplies the selected identification of objects.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.PoissonLelongTopLevel
open scoped Topology

/-- The finite indices label places. Distinct indices may have the same norm.
The empty set allows the original standard value without any omissions. -/
def OmitsFactors (f V : ℂ → ℂ) : Prop :=
  ∃ (S : Finset ℕ) (q : ℕ → ℕ) (α : ℕ → ℂ),
    (∀ i ∈ S, 1 < q i ∧ ‖α i‖ ≤ 1) ∧
    ∀ s, InCriticalStrip s →
      f s = V s * ∏ i ∈ S, (1 - α i * (q i : ℂ) ^ (-s))

theorem OmitsFactors.of_eq {f V : ℂ → ℂ}
    (h : ∀ s, InCriticalStrip s → f s = V s) : OmitsFactors f V := by
  refine ⟨∅, id, fun _ => 0, by simp, fun s hs => ?_⟩
  simpa using h s hs

theorem local_ne_zero {q : ℕ} (hq : 1 < q) {α s : ℂ} (ha : ‖α‖ ≤ 1)
    (hs : 0 < s.re) : 1 - α * (q : ℂ) ^ (-s) ≠ 0 := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hpow : ‖(q : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
      (zero_lt_one.trans hq'), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq' (neg_neg_of_pos hs)
  have ht : ‖α * (q : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hpow
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at ht
  exact lt_irrefl _ ht

theorem OmitsFactors.recover {f V : ℂ → ℂ} (h : OmitsFactors f V)
    {s : ℂ} (hs : InCriticalStrip s) : ∃ v : ℂ, V s = v * f s := by
  obtain ⟨S, q, α, hb, he⟩ := h
  let P := ∏ i ∈ S, (1 - α i * (q i : ℂ) ^ (-s))
  have hp : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi =>
      local_ne_zero (hb i hi).1 (hb i hi).2 hs.1
  refine ⟨P⁻¹, ?_⟩
  rw [he s hs]
  change V s = P⁻¹ * (V s * P)
  rw [mul_comm (P⁻¹), mul_inv_cancel_right₀ hp]

/-- A concrete normalization for all characters of positive modulus,
including imprimitive and principal characters. -/
theorem conductor_model {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ d : PrimitiveDirichletFactor, d.modulus = χ.conductor ∧
      OmitsFactors χ.LFunction d.value := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  refine ⟨⟨χ.conductor, inferInstance, ψ, χ.primitiveCharacter_isPrimitive⟩, rfl,
    N.primeFactors, id, fun p => ψ p, fun p hp => ?_, fun s hs => ?_⟩
  · exact ⟨(Nat.prime_of_mem_primeFactors hp).one_lt, ψ.norm_le_one p⟩
  · have he := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
      χ.primitiveCharacter (s := s) (Or.inr (strip_avoids_pole hs))
    rw [χ.changeLevel_primitiveCharacter] at he
    exact he

/-- This witness is fixed before the zero is given. The maps used are
U.Cuspidal K 1 → A.Datum → F.Datum, in that order. -/
theorem degree_one_cover {H : StripLFamily} {F : LanglandsFamily}
    {U : AutomorphicUniverse} {A : AutomorphicData}
    (E : ExactAutomorphicCoverage A U) (C : HistoricalFamilyCoverage A F)
    (realize : ∀ L : H.Object, ∃ K : U.NumberField, ∃ π : U.Cuspidal K 1,
      OmitsFactors (H.value L) (U.standardL K 1 π)) :
    ZeroCover H.marked (grandMarked F) := by
  intro L
  obtain ⟨K, π, h⟩ := realize L
  let d := E.encode K 1 Nat.zero_lt_one π
  intro ρ hz
  change InCriticalStrip ρ ∧ H.value L ρ = 0 at hz
  obtain ⟨v, hv⟩ := h.recover hz.1
  refine ⟨C.encode d, C.preserveZero d ρ ⟨hz.1.1, hz.1.2, ?_⟩⟩
  exact (E.exactL K 1 Nat.zero_lt_one π ρ).trans
    (hv.trans (by rw [hz.2, mul_zero]))

/-- An arithmetic continuation can have a translated boundary pole.
Its values outside the strip need not be the totalized strip family's. -/
structure StandardSeries (V : ℂ → ℂ) : Prop where
  regular : ∃ p : ℂ, p.re = 1 ∧ DifferentiableOn ℂ V ({p}ᶜ : Set ℂ)
  series : ∃ b : ℕ → ℂ, ∀ s : ℂ, 1 < s.re → LSeriesHasSum b s (V s)

theorem primitive_series (d : PrimitiveDirichletFactor) : StandardSeries d.value := by
  let _ : NeZero d.modulus := d.nonzero
  change StandardSeries d.character.LFunction
  refine ⟨⟨1, Complex.one_re, fun s hs =>
    (d.character.differentiableAt_LFunction s (Or.inl hs)).differentiableWithinAt⟩,
    fun n => d.character n, fun s hs => ?_⟩
  rw [d.character.LFunction_eq_LSeries hs]
  exact (d.character.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum

def OddMatch (a : ℕ → ℂ) (V : ℂ → ℂ) : Prop :=
  ∃ᶠ j : ℕ in atTop, LSeries a (3 + 2 * (j : ℂ)) = V (3 + 2 * (j : ℂ))

/-- The gamma expansion only asserts convergence somewhere. Discard the
initial samples before subtracting the two convergent series. -/
theorem StandardSeries.right {a : ℕ → ℂ} {V : ℂ → ℂ} (h : StandardSeries V)
    (conv : ∃ z, LSeriesSummable a z) (odd : OddMatch a V) :
    ∀ s : ℂ, 1 < s.re → LSeries a s = V s := by
  obtain ⟨b, hb⟩ := h.series
  obtain ⟨z, hz⟩ := conv
  let x (j : ℕ) : ℝ := 3 + 2 * (j : ℝ)
  have hx : Tendsto x atTop atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro j
    unfold x
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have sub : ∃ᶠ j : ℕ in atTop, LSeriesHasSum (a - b) (x j : ℂ) 0 := by
    unfold OddMatch at odd
    refine (odd.and_eventually (hx.eventually (eventually_gt_atTop (max 1 z.re)))).mono ?_
    rintro j ⟨hj, hj'⟩
    have hr : max 1 z.re < (x j : ℂ).re := by simpa only [Complex.ofReal_re] using hj'
    have ha : LSeriesSummable a (x j : ℂ) :=
      hz.of_re_le_re ((le_max_right 1 z.re).trans hr.le)
    have hd := ha.LSeriesHasSum.sub (hb _ ((le_max_left _ _).trans_lt hr))
    have hc : (x j : ℂ) = 3 + 2 * (j : ℂ) := by simp [x]
    rw [← hc] at hj
    rwa [hj, sub_self] at hd
  obtain ⟨j, hj⟩ := sub.exists
  have ha := hj.LSeriesSummable
  have hab := ha.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have he := lseries_zero_of_frequent ha hx (sub.mono fun _ h0 => h0.LSeries_eq)
  have ev : (fun r : ℝ => LSeries (a - b) (r : ℂ)) =ᶠ[atTop] 0 :=
    Eventually.of_forall fun r => congrFun he (r : ℂ)
  have hc : ∀ {n : ℕ}, n ≠ 0 → a n = b n :=
    fun {n} hn => sub_eq_zero.mp ((LSeries_eventually_eq_zero_iff'.mp ev).resolve_right hab.ne n hn)
  exact fun s hs => (LSeries_congr hc s).trans (hb s hs).LSeries_eq

/-- Clear the gamma product by its entire reciprocal before continuing
across the plane minus p. We never divide by a pole-clearing polynomial
or evaluate a Dirichlet series at a strip point. -/
theorem completion_on_strip {W V : ℂ → ℂ} {A : GammaData}
    (entire : Differentiable ℂ W) (shifts : ∀ i, 0 ≤ (A.shift i).re)
    (regular : ∃ p : ℂ, p.re = 1 ∧ DifferentiableOn ℂ V ({p}ᶜ : Set ℂ))
    (right : ∃ r : ℝ, ∀ z : ℂ, r < z.re → W z = A.factor z * V (z + 1/2))
    {ρ : ℂ} (hρ : InCriticalStrip ρ) :
    W (PoissonLelong.center ρ) = A.factor (PoissonLelong.center ρ) * V ρ := by
  obtain ⟨p, hp, hol⟩ := regular
  obtain ⟨r, hr⟩ := right
  let B (s : ℂ) := A.polynomial.eval (s - 1/2) * Complex.exp ((A.scale : ℂ) * (s - 1/2))
  let P (s : ℂ) := ∏ k, Complex.Gammaℝ (s + A.shift k)
  have hn (s : ℂ) (hs : 0 < s.re) : P s ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ => Complex.Gammaℝ_ne_zero_of_re_pos ?_
    rw [Complex.add_re]
    exact add_pos_of_pos_of_nonneg hs (shifts k)
  have hd : Differentiable ℂ (fun s : ℂ => s - 1/2) := differentiable_id.sub_const _
  have hb : Differentiable ℂ B :=
    (A.polynomial.differentiable.comp hd).mul (hd.const_mul (A.scale : ℂ)).cexp
  have hi : Differentiable ℂ (fun s => (P s)⁻¹) := by
    simp only [P, ← Finset.prod_inv_distrib]
    refine Differentiable.fun_finsetProd fun k _ => ?_
    exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (A.shift k))
  let T (s : ℂ) := W (s - 1/2) * (P s)⁻¹
  have ht : Differentiable ℂ T := (entire.comp hd).mul hi
  have hright (s : ℂ) (hs : max 1 (r + 1/2) < s.re) : T s = B s * V s := by
    obtain ⟨hs1, hsr⟩ := max_lt_iff.mp hs
    have hz : r < (s - 1/2).re := by
      rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
      linarith
    unfold T
    rw [hr _ hz, GammaData.factor, sub_add_cancel]
    change B s * P s * V s * (P s)⁻¹ = B s * V s
    rw [mul_right_comm (B s) (P s), mul_inv_cancel_right₀ (hn s (zero_lt_one.trans hs1))]
  obtain ⟨x, hx⟩ := exists_gt (max 1 (r + 1/2))
  have hx' : max 1 (r + 1/2) < (x : ℂ).re := by simpa using hx
  have hxp : (x : ℂ) ≠ p := by
    intro he
    rw [he, hp] at hx'
    exact (lt_irrefl _ (max_lt_iff.mp hx').1)
  have hc : IsPreconnected ({p}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) p).isPreconnected
  have heq : Set.EqOn T (fun s => B s * V s) ({p}ᶜ : Set ℂ) := by
    have ht' : AnalyticOnNhd ℂ T ({p}ᶜ : Set ℂ) :=
      ht.differentiableOn.analyticOnNhd isOpen_compl_singleton
    refine ht'.eqOn_of_preconnected_of_eventuallyEq
      ((hb.differentiableOn.mul hol).analyticOnNhd isOpen_compl_singleton) hc hxp ?_
    filter_upwards [(Complex.continuous_re.tendsto (x : ℂ)).eventually (Ioi_mem_nhds hx')]
      with s hs
    exact hright s hs
  have hρp : ρ ≠ p := fun e => hρ.2.ne ((congrArg Complex.re e).trans hp)
  have he : W (ρ - 1/2) * (P ρ)⁻¹ = B ρ * V ρ := heq hρp
  have hcenter : PoissonLelong.center ρ = ρ - 1/2 := by
    apply Complex.ext <;> norm_num [PoissonLelong.center]
  rw [hcenter, GammaData.factor, sub_add_cancel]
  change W (ρ - 1/2) = B ρ * P ρ * V ρ
  rw [mul_right_comm (B ρ) (P ρ), ← he, inv_mul_cancel_right₀ (hn ρ hρ.1)]

/-- The local route needs only a one-way strip readout on the chosen objects.
In particular no divisor, reflection, or family-wide PLSI adapter is required. -/
structure LocalCompletion (f : ℂ → ℂ) (Z : ℂ → Prop) where
  V : ℂ → ℂ
  omissions : OmitsFactors f V
  regular : ∃ p : ℂ, p.re = 1 ∧ DifferentiableOn ℂ V ({p}ᶜ : Set ℂ)
  A : GammaData
  shifts : ∀ i, 0 ≤ (A.shift i).re
  W : ℂ → ℂ
  entire : Differentiable ℂ W
  right : ∃ r : ℝ, ∀ z : ℂ, r < z.re → W z = A.factor z * V (z + 1/2)
  mark : ∀ ρ, InCriticalStrip ρ → W (PoissonLelong.center ρ) = 0 → Z ρ

theorem selected_local_cover
    (realize : ∀ L : selectedFamilies.hecke.Object, ∃ g : selectedFamilies.grand.Datum,
      Nonempty (LocalCompletion (selectedFamilies.hecke.value L)
        (selectedFamilies.grand.nontrivialZero g))) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) := by
  intro L
  obtain ⟨g, ⟨M⟩⟩ := realize L
  intro ρ hz
  change InCriticalStrip ρ ∧ selectedFamilies.hecke.value L ρ = 0 at hz
  obtain ⟨v, hv⟩ := M.omissions.recover hz.1
  refine ⟨g, M.mark ρ hz.1 ?_⟩
  rw [completion_on_strip M.entire M.shifts M.regular M.right hz.1, hv, hz.2, mul_zero, mul_zero]

/-- Only the chosen Grand object needs an expansion. Its coefficients,
shifts and normalized Hecke value are fixed before sampling. -/
structure GammaLift (f : ℂ → ℂ) (D : PoissonLelong.Datum) where
  standard : ℂ → ℂ
  continuation : StandardSeries standard
  omissions : OmitsFactors f standard
  gamma : GammaData
  shifts : ∀ i, 0 ≤ (gamma.shift i).re
  expansion : GammaExpansion D gamma
  odd : OddMatch expansion.coeff standard

/-- For the Dirichlet sector it suffices to realize the primitive objects.
The lift to every modulus uses their coefficients at positive indices. -/
theorem character_lift {F : LanglandsFamily} (G : GlobalPLSIAdapter F.nontrivialZero)
    (prim : ∀ d : PrimitiveDirichletFactor, ∃ g : F.Datum, ∃ A : GammaData,
      ∃ E : GammaExpansion (G.data g) A, (∀ i, 0 ≤ (A.shift i).re) ∧
        ∀ n : ℕ, n ≠ 0 → E.coeff n = d.character n)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ g : F.Datum, Nonempty (GammaLift χ.LFunction (G.data g)) := by
  obtain ⟨d, _, h⟩ := conductor_model χ
  obtain ⟨g, A, E, hμ, hc⟩ := prim d
  let _ : NeZero d.modulus := d.nonzero
  refine ⟨g, ⟨⟨d.value, primitive_series d, h, A, hμ, E, ?_⟩⟩⟩
  unfold OddMatch
  refine (Eventually.of_forall ?_).frequently
  intro j
  have hr : 1 < (3 + 2 * (j : ℂ)).re := by
    simp
    linarith [Nat.cast_nonneg (α := ℝ) j]
  change LSeries E.coeff (3 + 2 * (j : ℂ)) = d.character.LFunction (3 + 2 * (j : ℂ))
  rw [d.character.LFunction_eq_LSeries hr]
  exact LSeries_congr (fun {n} hn => hc n hn) _

theorem GammaLift.match_strip {f : ℂ → ℂ} {D : PoissonLelong.Datum}
    (M : GammaLift f D) (entire : Differentiable ℂ D.F)
    (ρ : ℂ) (hs : InCriticalStrip ρ) :
    ∃ u : ℂ, D.F (PoissonLelong.center ρ) = u * f ρ := by
  obtain ⟨v, hv⟩ := M.omissions.recover hs
  have right : ∃ r : ℝ, ∀ z : ℂ, r < z.re →
      D.F z = M.gamma.factor z * M.standard (z + 1/2) := by
    obtain ⟨r, hr⟩ := M.expansion.right
    refine ⟨max r 1, fun z hz => ?_⟩
    obtain ⟨hzr, hz1⟩ := max_lt_iff.mp hz
    have hc : 1 < (z + 1/2).re := by
      rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith
    rw [hr z hzr, M.continuation.right M.expansion.converges M.odd _ hc]
  refine ⟨M.gamma.factor (PoissonLelong.center ρ) * v, ?_⟩
  rw [completion_on_strip entire M.shifts M.continuation.regular right hs, hv, mul_assoc]

section Selected

variable (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (liftL : ∀ L : selectedFamilies.hecke.Object, ∃ g : selectedFamilies.grand.Datum,
      Nonempty (GammaLift (selectedFamilies.hecke.value L) (G.data g)))

include G liftL

/-- WX-01 / WX-I01 at the selected types, conditional on G and liftL. -/
theorem selected_hecke_cover :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) := by
  refine heckeCoverOfCompletion (H := selectedFamilies.hecke) (F := selectedFamilies.grand) G ?_
  intro L
  obtain ⟨g, ⟨M⟩⟩ := liftL L
  exact ⟨g, M.match_strip (G.analytic g).entire⟩

theorem selected_dedekind_cover
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked) :
    ZeroCover (dedekindMarked literalDedekindFamily) (grandMarked selectedFamilies.grand) :=
  h2.trans (selected_hecke_cover G liftL)

/-- The coverage argument of selected_urh_of_images in the R_IMAGE profile. -/
def selected_providers
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies where
  hecke := selected_hecke_cover G liftL
  dedekind := h2
  classField := h3

/-- Replay of the original root. All six remaining arguments stay explicit. -/
theorem selected_root {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root (selected_hecke_cover G liftL) h2 h3 h4 h5 h6 h7

end Selected

#print axioms conductor_model
#print axioms degree_one_cover
#print axioms primitive_series
#print axioms StandardSeries.right
#print axioms completion_on_strip
#print axioms selected_local_cover
#print axioms character_lift
#print axioms GammaLift.match_strip
#print axioms selected_hecke_cover
#print axioms selected_dedekind_cover
#print axioms selected_providers
#print axioms selected_root

end Secondgen.Admission.OddURH.WX01

end
