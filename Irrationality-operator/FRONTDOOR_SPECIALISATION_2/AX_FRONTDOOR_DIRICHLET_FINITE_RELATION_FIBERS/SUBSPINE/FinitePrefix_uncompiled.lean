import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE.Separation_uncompiled
import Frontdoor.FiniteCoverEdge
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Lean.Elab.Tactic.Omega

/-! Genuine finite-prefix bridge using the native FRONTDOOR prefix type.
This is proved in the subspine, not assumed as a sub-axiom. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_subspine_first_difference {b : ℕ} {σ : ℝ}
    (c d : FrontdoorCode b σ) (hne : c ≠ d) :
    ∃ j : ℕ, c.1 j ≠ d.1 j ∧ ∀ n : ℕ, n < j → c.1 n = d.1 n := by
  classical
  have hex : ∃ n : ℕ, c.1 n ≠ d.1 n := by
    by_contra h
    apply hne
    apply Subtype.ext
    funext n
    by_contra hn
    exact h ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro n hn
  by_contra h
  exact Nat.find_min hex hn h

def ax06SubspinePrefix {b : ℕ} {σ : ℝ} (J : ℕ) (c : FrontdoorCode b σ) :
    NumberTheory.Frontdoor.PrefixDigits b σ J :=
  fun k => ⟨c.1 k - 1, by
    have hlo := (c.2 k).1
    have hhi := (c.2 k).2
    omega⟩

theorem ax06_subspine_prefix_agreement {b : ℕ} {σ : ℝ} (J : ℕ)
    (c d : FrontdoorCode b σ) (h : ax06SubspinePrefix J c = ax06SubspinePrefix J d) :
    ∀ n : ℕ, n < J → c.1 n = d.1 n := by
  intro n hn
  have he := congrArg (fun f : NumberTheory.Frontdoor.PrefixDigits b σ J =>
    (f ⟨n, hn⟩).val) h
  change c.1 n - 1 = d.1 n - 1 at he
  have hc := (c.2 n).1
  have hd := (d.2 n).1
  omega

theorem ax06_subspine_prefix_injective
    (sa01 : AX06_SA01_SIGNED_EXPANSION)
    (sa02 : AX06_SA02_LATE_DOMINANCE)
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ J : ℕ, ∀ β : ℂ,
      Set.InjOn (ax06SubspinePrefix (b := b) (σ := σ) J)
        {c : FrontdoorCode b σ | dirichletAffineValue b σ g c = β} := by
  classical
  obtain ⟨J, hsep⟩ := ax06_subspine_late_separation sa01 sa02 b σ hb hs ht g hg
  refine ⟨J, ?_⟩
  intro β c hc d hd heq
  by_contra hne
  obtain ⟨j, hj, hpre⟩ := ax06_subspine_first_difference c d hne
  have hJ : J ≤ j := by
    by_contra hj'
    exact hj (ax06_subspine_prefix_agreement J c d heq j (by omega))
  change dirichletAffineValue b σ g c = β at hc
  change dirichletAffineValue b σ g d = β at hd
  exact hsep c d j hJ hj hpre (hd.trans hc.symm)

theorem ax06_subspine_affine_fibers
    (sa01 : AX06_SA01_SIGNED_EXPANSION)
    (sa02 : AX06_SA02_LATE_DOMINANCE)
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1) :
    DirichletAffineFiniteRelationFibers b σ := by
  classical
  intro g hg β
  obtain ⟨J, hJ⟩ := ax06_subspine_prefix_injective sa01 sa02 b σ hb hs ht g hg
  exact Set.Finite.of_injOn (fun _ _ => Set.mem_univ _)
    (hJ β) (Set.toFinite (Set.univ : Set (NumberTheory.Frontdoor.PrefixDigits b σ J)))

end NumberTheory.FrontdoorSpecialisation2
