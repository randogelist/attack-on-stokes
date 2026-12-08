import MasterPackage.MixedPatternAsymptotic_uncompiled
import MasterPackage.UniformSingularSeriesFloor_uncompiled
import MasterPackage.MixedPrimeCompositePatterns_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.ShiftExtensionSingularRatio

open ChallengerDefinitions MixedPatternAsymptotic
open MixedPrimeCompositePatterns
open AffineSingularSeriesPositivityV33 AffineSingularSeriesConvergenceV34

/-!
SOURCE ONLY — UNCOMPILED.
Inserting one new unit-slope shift within [0,D] multiplies the genuine
singular series by at most D (D >= 1). At primes larger than D the new
root is distinct and the local factor cannot increase. At smaller primes
the ratio is at most p/(p-1). Comparing with the product over all
integers 2,...,D gives the elementary telescoping bound D.
This controls the relative triple/pair constant without a coefficient-
dependent absolute bound or an additional analytic assumption.
-/

def UnitShiftBound (S : FiniteAffineSystem) (D : ℕ) : Prop :=
  ∀ L ∈ S.forms, L.slope = 1 ∧ L.intercept ≤ D

def localRoots (S : FiniteAffineSystem) (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun r => ∃ L ∈ S.forms, L.eval r % p = 0)

theorem localRoots_insert_subset (S : FiniteAffineSystem) (K : AffineForm)
    (p : ℕ) : localRoots S p ⊆ localRoots (insertForm S K) p := by
  classical
  intro r hr
  have hh := Finset.mem_filter.mp hr
  obtain ⟨L,hL,hz⟩ := hh.2
  exact Finset.mem_filter.mpr ⟨hh.1,L,Finset.mem_insert_of_mem hL,hz⟩

theorem rootCount_insert_mono (S : FiniteAffineSystem) (K : AffineForm)
    (p : ℕ) :
    S.localRootCount p ≤ (insertForm S K).localRootCount p :=
  Finset.card_le_card (localRoots_insert_subset S K p)

/-- Outside the span, the new unit-slope form kills a fresh residue. -/
theorem rootCount_insert_strict_above_span
    (S : FiniteAffineSystem) (K : AffineForm) (D p : ℕ)
    (hS : UnitShiftBound S D) (hK : K.slope = 1)
    (hKD : K.intercept ≤ D) (hNew : K ∉ S.forms)
    (hp : p.Prime) (hLarge : D < p) :
    S.localRootCount p + 1 ≤ (insertForm S K).localRootCount p := by
  classical
  obtain ⟨r,hr,hz⟩ := root_of_positive_slope_below_prime K p hp
    (by omega) (by have := hp.two_le; omega)
  have hNewRoot : r ∉ localRoots S p := by
    intro hmem
    obtain ⟨L,hL,hLz⟩ := (Finset.mem_filter.mp hmem).2
    have hL1 := (hS L hL).1
    have hLp : L.intercept < p := (hS L hL).2.trans_lt hLarge
    have hKp : K.intercept < p := hKD.trans_lt hLarge
    have hc := common_root_cross_mod L K p r hp hLz hz
    rw [hL1,hK,one_mul,one_mul,Nat.mod_eq_of_lt hKp,
      Nat.mod_eq_of_lt hLp] at hc
    have he : L = K := by
      cases L
      cases K
      simp_all
    exact hNew (by simpa only [he] using hL)
  have hrT : r ∈ localRoots (insertForm S K) p :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,K,
      Finset.mem_insert_self _ _,hz⟩
  have hsub : insert r (localRoots S p) ⊆ localRoots (insertForm S K) p := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hrT
    · exact localRoots_insert_subset S K p hu
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hNewRoot] at hh
  exact hh

def ratioFactor (D p : ℕ) : ℝ :=
  if 2 ≤ p ∧ p ≤ D then (p : ℝ)/((p : ℝ)-1) else 1

theorem ratioFactor_nonneg (D p : ℕ) : 0 ≤ ratioFactor D p := by
  unfold ratioFactor
  split_ifs with h
  · have hp : (2 : ℝ) ≤ p := by exact_mod_cast h.1
    exact div_nonneg (by positivity) (by linarith)
  · norm_num

/-- Literal factor comparison. The only possible increase occurs in
the finite small-prime head. -/
theorem extension_factor_le
    (S : FiniteAffineSystem) (K : AffineForm) (D p : ℕ)
    (hS : UnitShiftBound S D) (hK : K.slope = 1)
    (hKD : K.intercept ≤ D) (hNew : K ∉ S.forms)
    (he : S.Admissible) :
    (insertForm S K).singularFactor p ≤
      S.singularFactor p * ratioFactor D p := by
  classical
  by_cases hp : p.Prime
  · let t : ℝ := 1-1/(p : ℝ)
    let a : ℝ := 1-(S.localRootCount p : ℝ)/(p : ℝ)
    let b : ℝ := 1-((insertForm S K).localRootCount p : ℝ)/(p : ℝ)
    let k := S.forms.card
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have ht : 0 < t := by
      dsimp [t]
      have h := (div_lt_iff₀ hp0).mpr (show (1 : ℝ) < p by linarith)
      linarith
    have hcard : (insertForm S K).forms.card = k+1 := by
      exact Finset.card_insert_of_notMem hNew
    have hSfactor : S.singularFactor p = a/t^k := by
      simp [FiniteAffineSystem.singularFactor,hp,a,t,k]
    have hTfactor : (insertForm S K).singularFactor p = b/(t^k*t) := by
      rw [FiniteAffineSystem.singularFactor,if_pos hp,hcard,pow_succ]
    have hmono : (S.localRootCount p : ℝ) ≤
        ((insertForm S K).localRootCount p : ℝ) := by
      exact_mod_cast rootCount_insert_mono S K p
    have hba : b ≤ a := by
      dsimp [a,b]
      linarith [div_le_div_of_nonneg_right hmono hp0.le]
    rw [hSfactor,hTfactor]
    by_cases hsmall : p ≤ D
    · have hfac : ratioFactor D p = 1/t := by
        unfold ratioFactor
        rw [if_pos ⟨hp.two_le,hsmall⟩]
        dsimp [t]
        field_simp [hp0.ne',show (p : ℝ)-1 ≠ 0 by linarith] <;> ring
      rw [hfac]
      calc
        _ ≤ a/(t^k*t) := div_le_div_of_nonneg_right hba
          (mul_nonneg (pow_nonneg ht.le _) ht.le)
        _ = _ := by field_simp [ht.ne'] <;> ring
    · have hstep : (S.localRootCount p : ℝ)+1 ≤
          ((insertForm S K).localRootCount p : ℝ) := by
        exact_mod_cast rootCount_insert_strict_above_span S K D p
          hS hK hKD hNew hp (by omega)
      have hnum : b ≤ a*t := by
        have hR : 0 ≤ (S.localRootCount p : ℝ)/(p : ℝ) := by positivity
        have hP : 0 ≤ 1/(p : ℝ) := by positivity
        have hdiv := div_le_div_of_nonneg_right hstep hp0.le
        rw [add_div] at hdiv
        dsimp [a,b,t]
        nlinarith only [hdiv,mul_nonneg hR hP]
      rw [ratioFactor,if_neg (fun h => hsmall h.2),mul_one]
      calc
        _ ≤ (a*t)/(t^k*t) := div_le_div_of_nonneg_right hnum
          (mul_nonneg (pow_nonneg ht.le _) ht.le)
        _ = _ := by field_simp [ht.ne'] <;> ring
  · rw [FiniteAffineSystem.singularFactor,if_neg hp,
      FiniteAffineSystem.singularFactor,if_neg hp,one_mul]
    unfold ratioFactor
    split_ifs with h
    · have hpr : (2 : ℝ) ≤ p := by exact_mod_cast h.1
      apply (le_div_iff₀ (show 0 < (p : ℝ)-1 by linarith)).mpr
      linarith
    · exact le_rfl

theorem ratioFactor_prefix (D m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ D) :
    (∏ p ∈ Finset.range (m+1), ratioFactor D p) = (m : ℝ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      norm_num [Finset.prod_range_succ,ratioFactor]
    · have hm1 : 1 ≤ m := by omega
      have hmD : m ≤ D := by omega
      rw [Finset.prod_range_succ,ih hm1 hmD]
      unfold ratioFactor
      rw [if_pos ⟨by omega,hm⟩]
      push_cast
      have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast h
      field_simp [hmr] <;> ring

theorem ratioFactor_stable_product (D n : ℕ) (hD : 1 ≤ D)
    (hn : D+1 ≤ n) :
    (∏ p ∈ Finset.range n, ratioFactor D p) = (D : ℝ) := by
  calc
    _ = ∏ p ∈ Finset.range (D+1), ratioFactor D p := by
      symm
      apply Finset.prod_subset (Finset.range_mono hn)
      intro p hp hnot
      have hh : ¬ (2 ≤ p ∧ p ≤ D) := by
        intro h
        exact hnot (Finset.mem_range.mpr (by omega))
      simp [ratioFactor,hh]
    _ = _ := ratioFactor_prefix D D hD le_rfl

/-- Uniform relative ceiling for a genuine enlarged singular series. -/
theorem SHIFT_EXTENSION_SINGULAR_RATIO_LE_SPAN
    (S : FiniteAffineSystem) (K : AffineForm) (D : ℕ) (hD : 1 ≤ D)
    (hS : UnitShiftBound S D) (hK : K.slope = 1)
    (hKD : K.intercept ≤ D) (hNew : K ∉ S.forms)
    (he : S.Eligible) (heT : (insertForm S K).Eligible) :
    (insertForm S K).singularSeries ≤ (D : ℝ)*S.singularSeries := by
  have hSconv := ELIGIBLE_SINGULAR_SERIES_CONVERGES S he
  have hTconv := ELIGIBLE_SINGULAR_SERIES_CONVERGES (insertForm S K) heT
  have hSlim : Tendsto (fun n : ℕ => ∏ p ∈ Finset.range n, S.singularFactor p)
      atTop (𝓝 S.singularSeries) := hSconv.tendsto_prod_tprod_nat
  have hTlim : Tendsto (fun n : ℕ =>
      ∏ p ∈ Finset.range n, (insertForm S K).singularFactor p)
      atTop (𝓝 (insertForm S K).singularSeries) := hTconv.tendsto_prod_tprod_nat
  apply le_of_tendsto_of_tendsto hTlim (tendsto_const_nhds.mul hSlim)
  filter_upwards [eventually_ge_atTop (D+1)] with n hn
  calc
    _ ≤ ∏ p ∈ Finset.range n, S.singularFactor p * ratioFactor D p := by
      apply Finset.prod_le_prod
      · intro p _
        exact (singularFactor_pos _ heT.2.2 p).le
      · intro p _
        exact extension_factor_le S K D p hS hK hKD hNew he.2.2
    _ = _ := by
      rw [Finset.prod_mul_distrib,ratioFactor_stable_product D n hD hn,mul_comm]

#print axioms rootCount_insert_strict_above_span
#print axioms extension_factor_le
#print axioms SHIFT_EXTENSION_SINGULAR_RATIO_LE_SPAN

end MasterPackage.ShiftExtensionSingularRatio
