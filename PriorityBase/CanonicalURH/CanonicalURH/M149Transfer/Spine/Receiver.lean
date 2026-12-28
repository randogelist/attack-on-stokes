import CanonicalURH.M149Transfer.Spine.Loss
import CanonicalURH.M149Transfer.Spine.Kernel
import CanonicalURH.M149Transfer.Spine.Rounded

/-! The two source laws and the normalized meromorphic receiver.
The no-argument registry of the paper is not invented here. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer

open Filter Topology

def Strip (z : ℂ) : Prop := 0 < z.re ∧ z.re < 1

def CX_RH : Prop :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → z.re = 1/2

/-- This is the conclusion of M149.dirichlet_of_nonhalting. -/
def DirichletLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2

def PrimitiveRef (z : ℂ) (N : ℕ) [NeZero N] : Prop :=
  ∃ χ : DirichletCharacter ℂ N,
    1 < N ∧ χ.IsPrimitive ∧ DirichletCharacter.LFunction χ z = 0

def Reference (z : ℂ) : Prop :=
  riemannZeta z = 0 ∨ ∃ (N : ℕ) (hN : NeZero N), @PrimitiveRef z N hN

theorem reference_line (hr : CX_RH) (hm : DirichletLine) {z : ℂ}
    (hs : Strip z) (hz : Reference z) : z.re = 1/2 := by
  rcases hz with h | ⟨N,hN,hp⟩
  · exact hr z hs.1 hs.2 h
  · obtain ⟨χ,_,_,h⟩ := hp
    exact @hm N hN χ z hs.1 hs.2 h

def Mark (f : ℂ → ℂ) (z : ℂ) : Prop :=
  Strip z ∧ 0 < (meromorphicOrderAt f z).untop₀

/-- Projection of the germ data of a registry. Conditions on completion
and marks below use the original order convention. -/
structure Germs (D : Type*) where
  germ : D → ℂ → ℂ
  dual : D → D
  phase : D → ℂ

variable {D I : Type*}

namespace Germs

def Continues (R : Germs D) (d : D) (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f Set.univ ∧ (∀ z, meromorphicOrderAt f z ≠ ⊤) ∧
  ∃ b : ℝ, ∀ z : ℂ, b < z.re → f z = R.germ d z

def Comp (R : Germs D) (d : D) (f : ℂ → ℂ) : Prop :=
  R.Continues d f ∧ ∃ g : ℂ → ℂ, R.Continues (R.dual d) g ∧
    ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, f s = R.phase d * g (1-s)

def Total (R : Germs D) : Prop := ∀ d, ∃ f, R.Comp d f

def Canonical (R : Germs D) : Prop :=
  R.Total ∧ ∀ d f z, R.Comp d f → Mark f z → z.re = 1/2

/-- The real-part consequence after allowing shifts of representatives. -/
def Projected (R : Germs D) : Prop :=
  R.Total ∧ ∀ d f z, R.Comp d f → Mark f z → z.re ≠ 1/2 →
    ∃ w : ℂ, w.re = z.re ∧ Reference w

theorem of_projected {R : Germs D} (hr : CX_RH) (hm : DirichletLine)
    (ht : R.Projected) : R.Canonical := by
  refine ⟨ht.1, ?_⟩
  intro d f z hf hz
  by_contra ho
  obtain ⟨w,he,hw⟩ := ht.2 d f z hf hz ho
  have hs : Strip w := by
    unfold Strip
    rw [he]
    exact hz.1
  exact ho (he.symm.trans (reference_line hr hm hs hw))

theorem projected_of_canonical {R : Germs D} (h : R.Canonical) : R.Projected :=
  ⟨h.1,fun d f z hf hz ho => (ho (h.2 d f z hf hz)).elim⟩

end Germs

structure Tests (D I : Type*) where
  pick : I → D
  block : I → ℤ → Window

structure TaylorRows (D I : Type*) where
  pick : I → D
  tables : I → ℤ → (L : ℕ) → Rounded L

def TaylorRows.toTests (T : TaylorRows D I) : Tests D I where
  pick := T.pick
  block i y L := (T.tables i y L).toBlocks

namespace Tests

def CX_M149_TRANSFER (A : Tests D I) : Prop := ∀ i y, (A.block i y).Budget83
def Rate87 (A : Tests D I) : Prop := ∀ i y, (A.block i y).Rate87
def Split88 (A : Tests D I) : Prop := ∀ i y, (A.block i y).Split88
def Paired (A : Tests D I) (R : Germs D) : Prop := ∀ i, ∃ f, R.Comp (A.pick i) f

/-- Both sides of the strip, after dual reflection. The witness is at
the very same complex point for each normalized representative. -/
def Covered22 (A : Tests D I) (R : Germs D) : Prop :=
  A.Paired R ∧ ∀ i f z, R.Comp (A.pick i) f → Mark f z → z.re ≠ 1/2 → Reference z

/-- BX01 and BX34 for the chosen registry. Translations preserve real parts.
A discarded rational row may supply its own source witness. -/
structure RegistryReduction (A : Tests D I) (R : Germs D) : Prop where
  extend : A.Paired R → R.Total
  descend : A.Paired R → ∀ d f z, R.Comp d f → Mark f z → z.re ≠ 1/2 →
    ∃ w : ℂ, w.re = z.re ∧ (Reference w ∨
      ∃ i g, R.Comp (A.pick i) g ∧ Mark g w)

/-- The two analytic obligations at the matrix boundary, with their quantifiers.
Neither assumption depends on either zero-line law. -/
structure Analysis (A : Tests D I) (R : Germs D) : Prop where
  reconstruct : ∀ i, (∀ y, Seed (A.block i y)) → ∃ f, R.Comp (A.pick i) f
  isolate : ∀ i f z, R.Comp (A.pick i) f → Mark f z → z.re ≠ 1/2 →
    ¬ Reference z → ∃ y, Loss (A.block i y)

/-- The reverse energy estimate from a prescribed covered pair. -/
def Recovery (A : Tests D I) (R : Germs D) : Prop :=
  ∀ i f, R.Comp (A.pick i) f → (∀ z, Mark f z → z.re ≠ 1/2 → Reference z) →
    ∀ y, RootEnergy (A.block i y)

variable {A : Tests D I} {R : Germs D}

theorem project (red : A.RegistryReduction R) (h : A.Covered22 R) : R.Projected := by
  refine ⟨red.extend h.1, ?_⟩
  intro d f z hf hz ho
  obtain ⟨w,he,hw⟩ := red.descend h.1 d f z hf hz ho
  refine ⟨w,he,?_⟩
  rcases hw with hw | ⟨i,g,hg,hm⟩
  · exact hw
  · exact h.2 i g w hg hm (fun hline => ho (he.symm.trans hline))

theorem cover_of_split (an : A.Analysis R) (h : A.Split88) : A.Covered22 R := by
  constructor
  · intro i
    exact an.reconstruct i fun y => seed_of_spectral (Window.split_parts (h i y)).1
  · intro i f z hf hz ho
    by_contra hn
    obtain ⟨y,hy⟩ := an.isolate i f z hf hz ho hn
    exact loss_excluded (Window.split_parts (h i y)).2 hy

theorem rate_of_transfer (h : A.CX_M149_TRANSFER) : A.Rate87 :=
  fun i y => Window.rate_of_budget (h i y)

theorem split_of_rate (h : A.Rate87) : A.Split88 :=
  fun i y => Window.split_of_rate (h i y)

theorem budget_of_cover (recov : A.Recovery R) (h : A.Covered22 R) :
    A.CX_M149_TRANSFER := by
  intro i y
  obtain ⟨f,hf⟩ := h.1 i
  exact Window.budget_of_fixed (fixed_of_rootEnergy (recov i f hf (fun z => h.2 i f z hf) y))

theorem budget_iff_rate (an : A.Analysis R) (recov : A.Recovery R) :
    A.CX_M149_TRANSFER ↔ A.Rate87 :=
  ⟨rate_of_transfer,fun h => budget_of_cover recov (cover_of_split an (split_of_rate h))⟩

theorem budget_iff_split (an : A.Analysis R) (recov : A.Recovery R) :
    A.CX_M149_TRANSFER ↔ A.Split88 :=
  ⟨fun h => split_of_rate (rate_of_transfer h),
    fun h => budget_of_cover recov (cover_of_split an h)⟩

theorem canonical_of_rate (red : A.RegistryReduction R) (an : A.Analysis R)
    (hr : CX_RH) (hm : DirichletLine) (h : A.Rate87) : R.Canonical :=
  Germs.of_projected hr hm (project red (cover_of_split an (split_of_rate h)))

theorem canonical_of_budget (red : A.RegistryReduction R) (an : A.Analysis R)
    (hr : CX_RH) (hm : DirichletLine) (h : A.CX_M149_TRANSFER) : R.Canonical :=
  canonical_of_rate red an hr hm (rate_of_transfer h)

theorem budget_of_canonical (recov : A.Recovery R) (h : R.Canonical) :
    A.CX_M149_TRANSFER := by
  apply budget_of_cover recov
  exact ⟨fun i => h.1 (A.pick i),fun i f z hf hz ho =>
    (ho (h.2 (A.pick i) f z hf hz)).elim⟩

end Tests
end UniversalRHTransfer
end
