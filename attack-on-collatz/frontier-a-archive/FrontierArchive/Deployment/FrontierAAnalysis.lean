import FrontierArchive.Imports

/-
Real-sequence deployment of Frontier A.

The residual certificate is an explicit analytic hypothesis; neither an
interchange assertion nor its conclusion is assumed. The proof first obtains
arbitrarily late common smallness, then derives the actual Filter.liminf values.

Mathlib interfaces used here: Filter.liminf_eq, Filter.eventually_atTop,
ciSup_le, le_ciSup, csSup_le, and le_csSup.
Primary documentation:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/LiminfLimsup.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/ConditionallyCompleteLattice/Indexed.html
-/

namespace CollatzFiniteWitness.FrontierA

open Filter

noncomputable def supMass (a : Nat → Nat → ℝ) (X : Nat) : ℝ := ⨆ k, a k X

def CofinalSmall (f : Nat → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ X0 : Nat, ∃ X : Nat, X0 ≤ X ∧ f X < ε

def FixedDepthNull (a : Nat → Nat → ℝ) : Prop :=
  ∀ K : Nat, CofinalSmall (a K)

def UniformSmall (a : Nat → Nat → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ X0 : Nat,
    ∃ X : Nat, X0 ≤ X ∧ ∀ k : Nat, a k X < ε

def FrontierA (a : Nat → Nat → ℝ) : Prop :=
  Filter.liminf (fun X => ⨆ k, a k X) Filter.atTop ≤
    ⨆ k, Filter.liminf (fun X => a k X) Filter.atTop

structure ResidualCertificate (a : Nat → Nat → ℝ) where
  eps : Nat → ℝ
  delta : Nat → ℝ
  eps_nonneg : ∀ K, 0 ≤ eps K
  delta_nonneg : ∀ X, 0 ≤ delta X
  eps_small : ∀ ε : ℝ, 0 < ε → ∃ K0 : Nat,
    ∀ K : Nat, K0 ≤ K → eps K < ε
  delta_small : ∀ ε : ℝ, 0 < ε → ∃ X0 : Nat,
    ∀ X : Nat, X0 ≤ X → delta X < ε
  residual : ∀ K : Nat, 1 ≤ K → ∃ cut : Nat,
    ∀ X : Nat, cut ≤ X → supMass a X - a K X ≤ eps K + delta X

theorem mass_range_bddAbove {a : Nat → Nat → ℝ}
    (hupper : ∀ k X, a k X ≤ 1) (X : Nat) :
    BddAbove (Set.range (fun k => a k X)) := by
  refine ⟨1, ?_⟩
  rintro y ⟨k, rfl⟩
  exact hupper k X

theorem le_supMass {a : Nat → Nat → ℝ}
    (hupper : ∀ k X, a k X ≤ 1) (k X : Nat) : a k X ≤ supMass a X :=
  le_ciSup (mass_range_bddAbove hupper X) k

theorem supMass_nonneg {a : Nat → Nat → ℝ}
    (hnonneg : ∀ k X, 0 ≤ a k X) (hupper : ∀ k X, a k X ≤ 1)
    (X : Nat) : 0 ≤ supMass a X :=
  le_trans (hnonneg 0 X) (le_supMass hupper 0 X)

theorem supMass_le_one {a : Nat → Nat → ℝ}
    (hupper : ∀ k X, a k X ≤ 1) (X : Nat) : supMass a X ≤ 1 :=
  ciSup_le (fun k => hupper k X)

/-- All three error terms are made small at the same arbitrarily late X. -/
theorem residual_supSmall {a : Nat → Nat → ℝ}
    (hdepth : FixedDepthNull a) (cert : ResidualCertificate a) :
    CofinalSmall (supMass a) := by
  intro ε hε X0
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨K0, hK0⟩ := cert.eps_small (ε / 3) hthird
  have heps : cert.eps (K0 + 1) < ε / 3 := hK0 (K0 + 1) (by omega)
  obtain ⟨cut, hcut⟩ := cert.residual (K0 + 1) (by omega)
  obtain ⟨D, hD⟩ := cert.delta_small (ε / 3) hthird
  obtain ⟨X, hX, ha⟩ := hdepth (K0 + 1) (ε / 3) hthird (X0 + cut + D)
  have hX0 : X0 ≤ X := by omega
  have hXcut : cut ≤ X := by omega
  have hXD : D ≤ X := by omega
  have hres := hcut X hXcut
  have hdelta := hD X hXD
  refine ⟨X, hX0, ?_⟩
  linarith

theorem residual_uniformSmall {a : Nat → Nat → ℝ}
    (hupper : ∀ k X, a k X ≤ 1) (hdepth : FixedDepthNull a)
    (cert : ResidualCertificate a) : UniformSmall a := by
  intro ε hε X0
  obtain ⟨X, hX, hsmall⟩ := residual_supSmall hdepth cert ε hε X0
  exact ⟨X, hX, fun k => lt_of_le_of_lt (le_supMass hupper k X) hsmall⟩

theorem uniformSmall_supSmall {a : Nat → Nat → ℝ} (h : UniformSmall a) :
    CofinalSmall (supMass a) := by
  intro ε hε X0
  have hhalf : 0 < ε / 2 := by linarith
  obtain ⟨X, hX, hx⟩ := h (ε / 2) hhalf X0
  have hs : supMass a X ≤ ε / 2 := ciSup_le (fun k => le_of_lt (hx k))
  refine ⟨X, hX, ?_⟩
  linarith

/-- Direct proof from the definition of the genuine real-valued liminf. -/
theorem liminf_eq_zero_of_cofinalSmall (f : Nat → ℝ)
    (hnonneg : ∀ X, 0 ≤ f X) (hsmall : CofinalSmall f) :
    Filter.liminf f Filter.atTop = 0 := by
  have hmem : (0 : ℝ) ∈ {r : ℝ | ∀ᶠ (X : Nat) in atTop, r ≤ f X} := by
    exact Filter.Eventually.of_forall hnonneg
  have hub : ∀ r ∈ {r : ℝ | ∀ᶠ (X : Nat) in atTop, r ≤ f X}, r ≤ 0 := by
    intro r hr
    by_contra hnot
    have hrpos : 0 < r := lt_of_not_ge hnot
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hr
    obtain ⟨X, hX, hf⟩ := hsmall r hrpos N
    have hlo := hN X hX
    linarith
  rw [Filter.liminf_eq]
  apply le_antisymm
  · exact csSup_le ⟨0, hmem⟩ hub
  · exact le_csSup ⟨0, hub⟩ hmem

theorem uniformSmall_liminf_eq_zero {a : Nat → Nat → ℝ}
    (hnonneg : ∀ k X, 0 ≤ a k X) (hupper : ∀ k X, a k X ≤ 1)
    (h : UniformSmall a) :
    Filter.liminf (fun X => ⨆ k, a k X) Filter.atTop = 0 :=
  liminf_eq_zero_of_cofinalSmall (supMass a) (supMass_nonneg hnonneg hupper)
    (uniformSmall_supSmall h)

theorem cofinalSmall_of_liminf_eq_zero (f : Nat → ℝ)
    (hupper : ∀ X, f X ≤ 1) (hlim : Filter.liminf f Filter.atTop = 0) :
    CofinalSmall f := by
  intro ε hε X0
  by_contra hnot
  push_neg at hnot
  have hmem : ε ∈ {r : ℝ | ∀ᶠ (X : Nat) in atTop, r ≤ f X} := by
    exact Filter.eventually_atTop.mpr ⟨X0, hnot⟩
  have hb : BddAbove {r : ℝ | ∀ᶠ (X : Nat) in atTop, r ≤ f X} := by
    refine ⟨1, ?_⟩
    intro r hr
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hr
    exact le_trans (hN N le_rfl) (hupper N)
  have hle : ε ≤ Filter.liminf f Filter.atTop := by
    rw [Filter.liminf_eq]
    exact le_csSup hb hmem
  rw [hlim] at hle
  linarith

theorem uniformSmall_iff_liminf_eq_zero {a : Nat → Nat → ℝ}
    (hnonneg : ∀ k X, 0 ≤ a k X) (hupper : ∀ k X, a k X ≤ 1) :
    UniformSmall a ↔ Filter.liminf (fun X => ⨆ k, a k X) Filter.atTop = 0 := by
  constructor
  · exact uniformSmall_liminf_eq_zero hnonneg hupper
  · intro hlim ε hε X0
    obtain ⟨X, hX, hs⟩ := cofinalSmall_of_liminf_eq_zero (supMass a)
      (supMass_le_one hupper) hlim ε hε X0
    exact ⟨X, hX, fun k => lt_of_le_of_lt (le_supMass hupper k X) hs⟩

theorem fixedDepth_liminf_eq_zero {a : Nat → Nat → ℝ}
    (hnonneg : ∀ k X, 0 ≤ a k X) (hdepth : FixedDepthNull a) (k : Nat) :
    Filter.liminf (a k) Filter.atTop = 0 :=
  liminf_eq_zero_of_cofinalSmall (a k) (hnonneg k) (hdepth k)

theorem fixedDepth_iSup_liminf_eq_zero {a : Nat → Nat → ℝ}
    (hnonneg : ∀ k X, 0 ≤ a k X) (hdepth : FixedDepthNull a) :
    (⨆ k, Filter.liminf (a k) Filter.atTop) = 0 := by
  have heq : ∀ k, Filter.liminf (a k) Filter.atTop = 0 :=
    fixedDepth_liminf_eq_zero hnonneg hdepth
  have hb : BddAbove (Set.range (fun k => Filter.liminf (a k) Filter.atTop)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨k, rfl⟩
    exact le_of_eq (heq k)
  apply le_antisymm
  · exact ciSup_le (fun k => le_of_eq (heq k))
  · have h := le_ciSup hb 0
    rw [heq 0] at h
    exact h

theorem residual_liminf_eq_zero {a : Nat → Nat → ℝ}
    (hnonneg : ∀ k X, 0 ≤ a k X) (hupper : ∀ k X, a k X ≤ 1)
    (hdepth : FixedDepthNull a) (cert : ResidualCertificate a) :
    Filter.liminf (fun X => ⨆ k, a k X) Filter.atTop = 0 :=
  liminf_eq_zero_of_cofinalSmall (supMass a) (supMass_nonneg hnonneg hupper)
    (residual_supSmall hdepth cert)

/-- Frontier A itself is a conclusion, with both sides actually equal to zero. -/
theorem residual_interchange {a : Nat → Nat → ℝ}
    (hnonneg : ∀ k X, 0 ≤ a k X) (hupper : ∀ k X, a k X ≤ 1)
    (hdepth : FixedDepthNull a) (cert : ResidualCertificate a) :
    FrontierA a := by
  exact le_of_eq ((residual_liminf_eq_zero hnonneg hupper hdepth cert).trans
    (fixedDepth_iSup_liminf_eq_zero hnonneg hdepth).symm)

theorem zero_fixedDepthNull {a : Nat → Nat → ℝ}
    (hzero : ∀ k X, a k X = 0) : FixedDepthNull a := by
  intro k ε hε X0
  refine ⟨X0, le_rfl, ?_⟩
  rw [hzero]
  exact hε

theorem zero_uniformSmall {a : Nat → Nat → ℝ}
    (hzero : ∀ k X, a k X = 0) : UniformSmall a := by
  intro ε hε X0
  refine ⟨X0, le_rfl, ?_⟩
  intro k
  rw [hzero]
  exact hε

/-- A globally zero family supplies the genuine interchange without a tail premise. -/
theorem zero_interchange {a : Nat → Nat → ℝ}
    (hzero : ∀ k X, a k X = 0) : FrontierA a := by
  have hnonneg : ∀ k X, 0 ≤ a k X := by
    intro k X
    exact le_of_eq (hzero k X).symm
  have hupper : ∀ k X, a k X ≤ 1 := by
    intro k X
    rw [hzero]
    norm_num
  exact le_of_eq
    ((uniformSmall_liminf_eq_zero hnonneg hupper (zero_uniformSmall hzero)).trans
      (fixedDepth_iSup_liminf_eq_zero hnonneg (zero_fixedDepthNull hzero)).symm)

end CollatzFiniteWitness.FrontierA
