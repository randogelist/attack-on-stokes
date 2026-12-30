import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS03_MULTIBLOCK_POLYNOMIAL_NOWHERE_DENSE.supplication_01.ClosedRelations
import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS02_UNCOUNTABLE_CARDINALITY_DETECTION.supplication_01.FieldCardinality
import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.«main-endpoints».NativeProvider
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Data.Fin.Tuple.Basic

/-! Royal Court CS03. Prepared theorem source; no new native evidence. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u

/-- KX05 over ANY countable coefficient field supplies one independent block
in every uncountable subset of the chosen real parameter carrier. -/
theorem cs03_choose_block (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 ≤ σ) (ht : σ ≤ 1)
    (Q : Set ℝ) (hQ : Q ⊆ H b σ) (U : Set Q) (hU : ¬ U.Countable) :
    ∃ x ∈ U, AlgebraicIndependent K (rcReadout b σ hb hs ht x.val) := by
  classical
  obtain ⟨E, hEc, _, hGood⟩ :=
    kx05_native_uniform_of_fibers K kx01_native.admission cs01_full_fibers b hb
  have hbad : (((↑) : Q → ℝ) ⁻¹' E).Countable :=
    hEc.preimage Subtype.val_injective
  have hne : (U \ (((↑) : Q → ℝ) ⁻¹' E)).Nonempty := by
    by_contra hn
    apply hU
    apply hbad.mono
    intro x hx
    by_contra he
    exact hn ⟨x, hx, he⟩
  obtain ⟨x, hxU, hxE⟩ := hne
  obtain ⟨c, hc, hcx⟩ := hQ x.property
  let d : FrontdoorCode b σ := ⟨c, hc⟩
  have hnot : value b d.val ∉ E := by
    change value b c ∉ E
    rw [hcx]
    exact hxE
  have hAI := hGood σ hs ht d hnot
  have hread : rcReadout b σ hb hs ht x.val = dirichletLSeries b σ d := by
    funext i
    rw [← hcx]
    exact cs01_readout_at_code b σ hb hs ht d i
  exact ⟨x, hxU, hread.symm ▸ hAI⟩

/-- A finite family of earlier blocks generates a countable intermediate field,
even though each block has infinitely many coordinates. -/
theorem cs03_adjoin_countable (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    {ι : Type} [Countable ι] (g : ι → ℂ) :
    Countable (↥(IntermediateField.adjoin K (Set.range g))) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  exact (cs02_adjoin_card_le K ℂ (Set.range g)).trans
    (sup_le le_rfl (Set.countable_range g).le_aleph0)

/-- Index the new block by inl, and the previous blocks by inr.
The map is injective; no repeated formal variables are introduced. -/
def cs03_blockSplit (n : ℕ) :
    Fin (n+1) × DirichletLIndex → DirichletLIndex ⊕ (Fin n × DirichletLIndex) :=
  fun a => Fin.cases (Sum.inl a.2) (fun j => Sum.inr (j, a.2)) a.1

theorem cs03_blockSplit_injective (n : ℕ) :
    Function.Injective (cs03_blockSplit n) := by
  rintro ⟨j, i⟩ ⟨k, l⟩ h
  induction j using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => simpa [cs03_blockSplit] using h
    | succ k => simp [cs03_blockSplit] at h
  | succ j =>
    induction k using Fin.cases with
    | zero => simp [cs03_blockSplit] at h
    | succ k =>
      have he : (j, i) = (k, l) := by simpa [cs03_blockSplit] using h
      cases he
      rfl

/-- Stronger than avoiding a prescribed polynomial: every uncountable
rectangle contains a tuple for which the ENTIRE indexed finite-block
family is algebraically independent over the original field. -/
theorem cs03_rectangle_independent (K : Type u) [Field K] [Algebra K ℂ] [Countable K]
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) (hs : 0 ≤ σ) (ht : σ ≤ 1)
    (Q : Set ℝ) (hQ : Q ⊆ H b σ) :
    ∀ (n : ℕ) (U : Fin n → Set Q), (∀ j, ¬ (U j).Countable) →
      ∃ t : Fin n → Q, (∀ j, t j ∈ U j) ∧
        AlgebraicIndependent K (fun a : Fin n × DirichletLIndex =>
          rcReadout b σ hb hs ht (t a.1).val a.2) := by
  classical
  intro n
  induction n with
  | zero =>
    intro U _
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
    exact algebraicIndependent_empty_type
  | succ n ih =>
    intro U hU
    obtain ⟨t, htU, hOld⟩ := ih (fun j => U j.succ) (fun j => hU j.succ)
    let F := rcReadout b σ hb hs ht
    let g : Fin n × DirichletLIndex → ℂ := fun a => F (t a.1).val a.2
    let L := IntermediateField.adjoin K (Set.range g)
    letI : Countable (↥L) := cs03_adjoin_countable K g
    obtain ⟨x, hxU, hxAI⟩ :=
      cs03_choose_block (↥L) b σ hb hs ht Q hQ (U 0) (hU 0)
    let gL : Fin n × DirichletLIndex → L := fun a =>
      ⟨g a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩
    have hgL : AlgebraicIndependent K gL := by
      apply AlgebraicIndependent.of_comp L.val
      exact hOld
    have hJoint : AlgebraicIndependent K
        (Sum.elim (F x.val) g : DirichletLIndex ⊕ (Fin n × DirichletLIndex) → ℂ) := by
      have hh := hgL.sumElim_comp hxAI
      exact hh
    refine ⟨Fin.cons x t, ?_, ?_⟩
    · intro j
      induction j using Fin.cases with
      | zero => simpa using hxU
      | succ j => simpa using htU j
    · have hComp := hJoint.comp (cs03_blockSplit n) (cs03_blockSplit_injective n)
      have hEq : (fun a : Fin (n+1) × DirichletLIndex =>
          F ((Fin.cons (α := fun _ => Q) x t) a.1).val a.2) =
          (Sum.elim (F x.val) g) ∘ cs03_blockSplit n := by
        funext a
        rcases a with ⟨j, i⟩
        induction j using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [hEq]
      exact hComp

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
