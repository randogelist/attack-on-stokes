import CanonicalURH.M149Transfer.Spine.Receiver
import CanonicalURH.M149Transfer.Spine.Witness176
import CanonicalURH.M149Transfer.Spine.Prefix176

/-! Equations (176)–(180). The finite estimates are upstream.
The analytic facts about the actual registry are parameters here. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
variable {D I : Type*}

namespace Tests

/-- The arithmetic condition of BX80, with one degree for the whole tail. -/
def Transfer176 (A : Tests D I) : Prop :=
  ∀ i y, (A.block i y).Transfer176

def RowCovered176 (A : Tests D I) (R : Germs D) (i : I) : Prop :=
  (∃ f, R.Comp (A.pick i) f) ∧
  ∀ f z, R.Comp (A.pick i) f → Mark f z → z.re ≠ 1/2 → Reference z

/-- Analytic inputs of BX81. Reconstruction uses the quarter point.
The second field is the local vanishing consequence of (179) and the
source divisor rule at a hypothetical uncovered mark. -/
structure Analysis176 (A : Tests D I) (R : Germs D) : Prop where
  reconstruct : ∀ i, (∀ y : ℤ, PointData176 (A.block i y) (1/4)) →
    ∃ f, R.Comp (A.pick i) f
  vanish : ∀ i f s (y : ℤ), R.Comp (A.pick i) f → Mark f s → s.re ≠ 1/2 →
    ¬ Reference s → ∀ z : ℂ, z = s - (1/2 + (y : ℂ) * Complex.I) →
    Interior176 z → ∀ L, Allowed L → ∀ p : Coeff L,
    (A.block i y L).Trace176 z p → peval p z = 0

/-- BX37 and rounding (77) on the covered pairs. This input is only
needed for recovery and comparisons with the older definitions. -/
def ClearingRecovery176 (A : Tests D I) (R : Germs D) : Prop :=
  ∀ i f, R.Comp (A.pick i) f → (∀ z, Mark f z → z.re ≠ 1/2 → Reference z) →
    ∀ y, (A.block i y).Clearing176

variable {A : Tests D I} {R : Germs D}

theorem rowCovered_of_176 (an : A.Analysis176 R) (i : I)
    (ht : ∀ y, (A.block i y).Transfer176) : A.RowCovered176 R i := by
  refine ⟨an.reconstruct i (fun y => Window.pointData176 (ht y) interior176_quarter), ?_⟩
  intro f s hf hs ho
  by_contra hn
  obtain ⟨y,hy⟩ := center176 s hs.1.1 hs.1.2 ho
  obtain ⟨L,hL,p,hp,he⟩ := Window.pointData176 (ht y) hy
  have hv := an.vanish i f s y hf hs ho hn _ rfl hy L hL p hp
  exact one_ne_zero (he.symm.trans hv)

theorem covered_of_rows176 (h : ∀ i, A.RowCovered176 R i) : A.Covered22 R :=
  ⟨fun i => (h i).1, fun i => (h i).2⟩

theorem covered_of_176 (an : A.Analysis176 R) (ht : A.Transfer176) :
    A.Covered22 R :=
  covered_of_rows176 (fun i => rowCovered_of_176 an i (ht i))

theorem transfer176_of_cover (recov : A.ClearingRecovery176 R) (h : A.Covered22 R) :
    A.Transfer176 := by
  intro i y
  obtain ⟨f,hf⟩ := h.1 i
  exact Window.transfer176_of_clearing (recov i f hf (fun z => h.2 i f z hf) y)

theorem recovery83_of_176 (recov : A.ClearingRecovery176 R) : A.Recovery R :=
  fun i f hf hc y => Window.rootEnergy_of_clearing176 (recov i f hf hc y)

/-- No source line hypotheses are used in these comparisons. -/
theorem transfer176_iff_covered (an : A.Analysis176 R) (recov : A.ClearingRecovery176 R) :
    A.Transfer176 ↔ A.Covered22 R :=
  ⟨covered_of_176 an, transfer176_of_cover recov⟩

theorem transfer176_iff_budget (an : A.Analysis176 R) (old : A.Analysis R)
    (recov : A.ClearingRecovery176 R) : A.Transfer176 ↔ A.CX_M149_TRANSFER :=
  ⟨fun h => budget_of_cover (recovery83_of_176 recov) (covered_of_176 an h),
   fun h => transfer176_of_cover recov (cover_of_split old (split_of_rate (rate_of_transfer h)))⟩

theorem transfer176_iff_rate (an : A.Analysis176 R) (old : A.Analysis R)
    (recov : A.ClearingRecovery176 R) : A.Transfer176 ↔ A.Rate87 :=
  (transfer176_iff_budget an old recov).trans (budget_iff_rate old (recovery83_of_176 recov))

theorem canonical_of_176 (red : A.RegistryReduction R) (an : A.Analysis176 R)
    (hr : CX_RH) (hm : DirichletLine) (ht : A.Transfer176) : R.Canonical :=
  Germs.of_projected hr hm (project red (covered_of_176 an ht))

theorem transfer176_of_canonical (recov : A.ClearingRecovery176 R) (h : R.Canonical) :
    A.Transfer176 :=
  transfer176_of_cover recov
    ⟨fun i => h.1 (A.pick i), fun i f z hf hz ho => (ho (h.2 (A.pick i) f z hf hz)).elim⟩

theorem canonical_iff_176 (red : A.RegistryReduction R) (an : A.Analysis176 R)
    (recov : A.ClearingRecovery176 R) (hr : CX_RH) (hm : DirichletLine) :
    R.Canonical ↔ A.Transfer176 :=
  ⟨transfer176_of_canonical recov, canonical_of_176 red an hr hm⟩

end Tests

namespace R2

/-- Active arithmetic CX. The r1 definition in Tests continues to denote (83). -/
def CX_M149_TRANSFER (A : Tests D I) : Prop := A.Transfer176

end R2
end UniversalRHTransfer
end
