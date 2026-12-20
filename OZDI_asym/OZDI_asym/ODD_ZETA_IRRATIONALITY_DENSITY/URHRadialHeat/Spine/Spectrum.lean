import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRadialHeat.Spine.Poles
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The rightmost height of the dilated poles

Sections 102.1–102.2. Heights record real parts only. A compact disk and a
finite range of dilations suffice above every positive threshold.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter

def heights (Q : ℂ → ℂ) : Set ℝ :=
  {x | x = 0 ∨ ∃ ρ : ℂ, Q ρ = 0 ∧ ∃ j : ℕ, 1 ≤ j ∧ (pole j (ρ - 1/2)).re = x}

def NoRight (Q : ℂ → ℂ) : Prop := ∀ ρ : ℂ, 1/2 < ρ.re → Q ρ ≠ 0

def DiscreteHeights (Q : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → {x ∈ heights Q | d < x}.Finite

def Gap (Q : ℂ → ℂ) (δ β : ℝ) : Prop :=
  0 < δ ∧ δ < β ∧ IsGreatest (heights Q) β ∧ ∀ x ∈ heights Q, δ ≤ x → x = β

theorem zero_top_iff (Q : ℂ → ℂ) : IsGreatest (heights Q) 0 ↔ NoRight Q := by
  constructor
  · intro h ρ hρ heq
    have hr : 0 < (ρ - 1/2).re := by
      rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
      exact sub_pos.mpr hρ
    obtain ⟨j, hj, hjp⟩ := (detected_iff _).mpr hr
    exact hjp.not_ge (h.2 (Or.inr ⟨ρ, heq, j, hj, rfl⟩))
  · intro h
    refine ⟨Or.inl rfl, ?_⟩
    intro x hx
    simp only [heights, Set.mem_setOf_eq] at hx
    rcases hx with rfl | ⟨ρ, hρ, j, hj, rfl⟩
    · exact le_rfl
    · apply le_of_not_gt
      intro hp
      have hr := (detected_iff (ρ - 1/2)).mp ⟨j, hj, hp⟩
      rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at hr
      exact h ρ (sub_pos.mp hr) hρ

private theorem finite_top {S : Set ℝ} (hf : S.Finite) (hn : S.Nonempty) :
    ∃ b, IsGreatest S b := by
  have H := hf.toFinset_nonempty.mpr hn
  refine ⟨hf.toFinset.max' H, hf.mem_toFinset.mp (hf.toFinset.max'_mem H), ?_⟩
  intro x hx
  exact hf.toFinset.le_max' x (hf.mem_toFinset.mpr hx)

/-- Choosing a threshold below one observed positive height avoids a
global boundedness or supremum hypothesis. -/
theorem gap_of_right {Q : ℂ → ℂ} (h : DiscreteHeights Q) (hz : ¬ NoRight Q) :
    ∃ δ β, Gap Q δ β := by
  have hpos : ∃ t ∈ heights Q, 0 < t := by
    by_contra hn
    apply hz
    refine (zero_top_iff Q).mp ⟨Or.inl rfl, ?_⟩
    intro x hx
    exact le_of_not_gt fun hp => hn ⟨x, hx, hp⟩
  obtain ⟨t, ht, ht0⟩ := hpos
  have hd := half_pos ht0
  have hs := h (t / 2) hd
  obtain ⟨β, hb⟩ := finite_top hs ⟨t, ht, half_lt_self ht0⟩
  have htβ : t / 2 < β := hb.1.2
  have htop : IsGreatest (heights Q) β := by
    refine ⟨hb.1.1, ?_⟩
    intro x hx
    rcases le_or_gt x (t / 2) with hle | hgt
    · exact hle.trans htβ.le
    · exact hb.2 ⟨hx, hgt⟩
  have hs' := (hs.sep fun x => x < β).insert (t / 2)
  obtain ⟨δ, ha⟩ := finite_top hs' ⟨t / 2, Set.mem_insert _ _⟩
  have hlow : t / 2 ≤ δ := ha.2 (Set.mem_insert _ _)
  have hlt : δ < β := by
    rcases Set.mem_insert_iff.mp ha.1 with hδ | hδ
    · rw [hδ]
      exact htβ
    · exact hδ.2
  obtain ⟨δ', hδδ', hδ'β⟩ := exists_between hlt
  refine ⟨δ', β, (hd.trans_le hlow).trans hδδ', hδ'β, htop, ?_⟩
  intro x hx hδ'x
  have hδx := hδδ'.trans_le hδ'x
  rcases (htop.2 hx).eq_or_lt with he | he
  · exact he
  · exact False.elim (hδx.not_ge (ha.2 (Set.mem_insert_iff.mpr
      (Or.inr ⟨⟨hx, hlow.trans_lt hδx⟩, he⟩))))

/-- For a centered zero with real part at most 1/2 and pole height above
`d`, the scale satisfies `j < 2/d` and the squared radius is below `j/2`. -/
theorem pole_bounds {z : ℂ} {j : ℕ} {d : ℝ} (hd : 0 < d) (hj : 1 ≤ j)
    (hz : z.re ≤ 1/2) (hp : d < (pole j z).re) :
    (j : ℝ) < 2 / d ∧ Complex.normSq z < (j : ℝ) / 2 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := zero_lt_one.trans_le hj1
  have hden : (j : ℂ) - z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, Complex.natCast_re] at hz
    linarith
  have hl : (j : ℝ) ^ 2 / 4 ≤ Complex.normSq ((j : ℂ) - z) := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.natCast_re]
    have hsq := mul_self_le_mul_self (half_pos hj0).le
      (show (j : ℝ) / 2 ≤ (j : ℝ) - z.re by linarith)
    linarith [mul_self_nonneg (((j : ℂ) - z).im)]
  have hu : (j : ℝ) * z.re ≤ (j : ℝ) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hz hj0.le]
  have hsmall := ((pole_re_pos_iff j z).mp (hd.trans hp)).trans_le hu
  rw [pole_re, lt_div_iff₀ (Complex.normSq_pos.mpr hden)] at hp
  refine ⟨(lt_div_iff₀ hd).mpr ?_, hsmall⟩
  apply lt_of_mul_lt_mul_left _ hj0.le
  linarith [mul_le_mul_of_nonneg_left hl hd.le, Complex.normSq_nonneg z]

/-- Entirety and Euler nonvanishing suffice for finiteness above every
strictly positive height. At 3 nonvanishing follows from the same input. -/
theorem finite_pairs {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hEuler : ∀ ρ : ℂ, 1 < ρ.re → Q ρ ≠ 0) {d : ℝ} (hd : 0 < d) :
    {x : ℂ × ℕ | Q x.1 = 0 ∧ 1 ≤ x.2 ∧ d < (pole x.2 (x.1 - 1/2)).re}.Finite := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 / d)
  let K := Metric.closedBall (1/2 : ℂ) (Real.sqrt J)
  have hK : IsCompact K := isCompact_closedBall _ _
  have ha : AnalyticOnNhd ℂ Q Set.univ := fun z _ => hQ.analyticAt z
  have hu : {ρ | Q ρ ≠ 0} ∈ codiscreteWithin (Set.univ : Set ℂ) := by
    rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with he | he
    · exact False.elim (hEuler 3 (by norm_num) (he (Set.mem_univ 3)))
    · exact he
  have hk : {ρ | Q ρ ≠ 0} ∈ codiscreteWithin K :=
    Filter.codiscreteWithin_mono (Set.subset_univ K) hu
  have hfin := (hK.finite_sdiff_of_mem_codiscreteWithin hk).prod (Finset.range J).finite_toSet
  refine hfin.subset ?_
  rintro ⟨ρ, j⟩ ⟨hρ, hj, hdx⟩
  change Q ρ = 0 at hρ
  change 1 ≤ j at hj
  change d < (pole j (ρ - 1/2)).re at hdx
  have hz : (ρ - 1/2).re ≤ 1/2 := by
    rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    have hle : ρ.re ≤ 1 := le_of_not_gt fun he => hEuler ρ he hρ
    linarith
  obtain ⟨hj', hs⟩ := pole_bounds hd hj hz hdx
  have hy : (j : ℝ) < J := hj'.trans hJ
  have hρK : ρ ∈ K := by
    change ρ ∈ Metric.closedBall (1/2 : ℂ) (Real.sqrt J)
    rw [Metric.mem_closedBall, dist_eq_norm, Complex.norm_def]
    exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ (j : ℝ) from Nat.cast_nonneg j])
  have hjJ : j < J := by exact_mod_cast hy
  have hnot : ρ ∉ {w | Q w ≠ 0} := fun hne => (show Q ρ ≠ 0 from hne) hρ
  exact ⟨⟨hρK, hnot⟩, Finset.mem_range.mpr hjJ⟩

theorem discrete_of_entire {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (hEuler : ∀ ρ : ℂ, 1 < ρ.re → Q ρ ≠ 0) : DiscreteHeights Q := by
  intro d hd
  have hfin := finite_pairs hQ hEuler hd
  refine (hfin.image (fun t : ℂ × ℕ => (pole t.2 (t.1 - 1/2)).re)).subset ?_
  rintro x ⟨hx, hdx⟩
  simp only [heights, Set.mem_setOf_eq] at hx
  rcases hx with rfl | ⟨ρ, hρ, j, hj, rfl⟩
  · exact False.elim (hd.not_gt hdx)
  exact ⟨(ρ,j), ⟨hρ,hj,hdx⟩, rfl⟩

end Secondgen.Admission.OddURH.RadialHeat

end
