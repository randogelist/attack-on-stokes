import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_03.LateDigitSeparation_uncompiled
import Frontdoor.FiniteCoverEdge
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! AX06 supplication 04: reuse the actual parent FRONTDOOR finite
prefix space; affine fibers inject into that space. Prepared source only. -/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

def ax06PrefixCode {b : ℕ} {σ : ℝ} (J : ℕ) (c : FrontdoorCode b σ) :
    NumberTheory.Frontdoor.PrefixDigits b σ J :=
  fun k => ⟨c.1 k - 1, by
    have hlo := (c.2 k).1
    have hhi := (c.2 k).2
    omega⟩

theorem ax06_prefix_agreement {b : ℕ} {σ : ℝ} (J : ℕ)
    (c d : FrontdoorCode b σ) (h : ax06PrefixCode J c = ax06PrefixCode J d) :
    ∀ n : ℕ, n < J → c.1 n = d.1 n := by
  intro n hn
  have he := congrArg (fun f : NumberTheory.Frontdoor.PrefixDigits b σ J =>
    (f ⟨n, hn⟩).val) h
  change c.1 n - 1 = d.1 n - 1 at he
  have hc := (c.2 n).1
  have hd := (d.2 n).1
  omega

theorem ax06_affine_fiber_prefix_injective {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h03 : DirichletShiftLeadingCoefficient)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ J : ℕ, ∀ β : ℂ,
      Set.InjOn (ax06PrefixCode (b := b) (σ := σ) J)
        {c : FrontdoorCode b σ | dirichletAffineValue b σ g c = β} := by
  classical
  obtain ⟨N, J, hN, ha, hsep⟩ := ax06_late_digit_separation hb hs ht h03 h04 h05 g hg
  refine ⟨J, ?_⟩
  intro β c hc d hd heq
  by_contra hne
  obtain ⟨j, hj, hpre⟩ := ax06_exists_first_difference c d hne
  have hJ : J ≤ j := by
    by_contra hj'
    exact hj (ax06_prefix_agreement J c d heq j (by omega))
  have hpos : 0 < ‖relationCoefficient g N‖ /
      (4 * (NumberTheory.Frontdoor.denom b (j + 1) : ℝ) *
        (N : ℝ) ^ (2 * (j + 1))) := by
    have ha' : 0 < ‖relationCoefficient g N‖ := norm_pos_iff.mpr ha
    have hq := NumberTheory.Frontdoor.denom_cast_positive b (j + 1)
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    exact div_pos ha' (mul_pos (mul_pos (by norm_num) hq) (pow_pos hNp _))
  have hsep' := hsep c d j hJ hj hpre
  change dirichletAffineValue b σ g c = β at hc
  change dirichletAffineValue b σ g d = β at hd
  rw [hc, hd, sub_self, norm_zero] at hsep'
  exact (not_le_of_gt hpos) hsep'

theorem ax06_affine_finite_fibers {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h03 : DirichletShiftLeadingCoefficient)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE) :
    DirichletAffineFiniteRelationFibers b σ := by
  classical
  intro g hg β
  obtain ⟨J, hJ⟩ := ax06_affine_fiber_prefix_injective hb hs ht h03 h04 h05 g hg
  exact Set.Finite.of_injOn (fun _ _ => Set.mem_univ _)
    (hJ β) (Set.toFinite (Set.univ : Set (NumberTheory.Frontdoor.PrefixDigits b σ J)))

/-- The parent prefix cardinality gives a bound uniform in the affine target.
Nat.card is used to avoid choosing a finite-fiber Fintype in the statement. -/
theorem ax06_affine_fiber_card_bound {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h03 : DirichletShiftLeadingCoefficient)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ J : ℕ, ∀ β : ℂ,
      Nat.card {c : FrontdoorCode b σ // dirichletAffineValue b σ g c = β} ≤
        NumberTheory.Frontdoor.prefixCount b σ J := by
  classical
  obtain ⟨J, hJ⟩ := ax06_affine_fiber_prefix_injective hb hs ht h03 h04 h05 g hg
  refine ⟨J, ?_⟩
  intro β
  let E := {c : FrontdoorCode b σ | dirichletAffineValue b σ g c = β}
  have hfin : E.Finite := ax06_affine_finite_fibers hb hs ht h03 h04 h05 g hg β
  letI : Fintype E := hfin.fintype
  let f : E → NumberTheory.Frontdoor.PrefixDigits b σ J :=
    fun c => ax06PrefixCode J c.1
  have hf : Function.Injective f := by
    intro c d h
    exact Subtype.ext (hJ β c.2 d.2 h)
  change Nat.card E ≤ NumberTheory.Frontdoor.prefixCount b σ J
  rw [Nat.card_eq_fintype_card, ← NumberTheory.Frontdoor.prefixDigits_card b σ J]
  exact Fintype.card_le_of_injective f hf

end NumberTheory.FrontdoorSpecialisation2
