import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Probes

/-!
# WX-06. Fixed character tests and finite linear combinations

Every use of reconstruction below has a visible hypothesis. The
subpower error in the matching is a separate arithmetic obligation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter MeasureTheory LanglandsAssembly LanglandsAssembly.AHVRPNTSharpCutoff
open scoped Topology CompactlySupported ComplexConjugate

theorem small_of_sharp {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (h : SharpReconstruction χ) (f : TestFunction) :
    Small (fun X => primeStatistic χ X f) :=
  Small.of_limit (h f)

/-- This is a match of scalar sequences at the same integer cutoffs. -/
def CharacterReading (u : ℕ → ℝ) : Prop :=
  ∃ (q : ℕ) (_hq : NeZero q) (χ : DirichletCharacter ℂ q) (f : TestFunction),
    χ.IsPrimitive ∧ u = fun X => primeStatistic χ X f

theorem CharacterReading.small {u : ℕ → ℝ} (h : CharacterReading u)
    (cx : AHVRPNT_UNCONDITIONAL) : Small u := by
  obtain ⟨q, hq, χ, f, hp, rfl⟩ := h
  let _ : NeZero q := hq
  exact small_of_sharp (cx q χ hp) f

theorem Small.sum {ι : Type} (s : Finset ι) (u : ι → ℕ → ℝ)
    (h : ∀ i, Small (u i)) : Small (fun X => ∑ i ∈ s, u i X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Small.of_bound (M := 0) le_rfl (fun X => by simp)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

/-- Finitely many fixed character tests, with arbitrary real coefficients
and a remainder. Both the list and the remainder can depend on the datum. -/
def CharacterSpan (u : ℕ → ℝ) : Prop :=
  ∃ (N : ℕ) (v : Fin N → ℕ → ℝ) (c : Fin N → ℝ) (r : ℕ → ℝ),
    (∀ i, CharacterReading (v i)) ∧ Small r ∧
    ∀ X, u X = (∑ i, c i * v i X) + r X

theorem CharacterSpan.small {u : ℕ → ℝ} (h : CharacterSpan u)
    (cx : AHVRPNT_UNCONDITIONAL) : Small u := by
  obtain ⟨N, v, c, r, hv, hr, he⟩ := h
  rw [funext he]
  exact (Small.sum Finset.univ (fun i X => c i * v i X)
    (fun i => ((hv i).small cx).scale (c i))).add hr

/-- The second reading can be taken on the same datum or on a matched
conjugate. The abstract duality map alone supplies no equation here. -/
def CharacterPair (E : ℕ → ℂ) : Prop :=
  CharacterSpan (plusReading E) ∧
    (CharacterSpan (minusReading E) ∨
     ∃ H : ℕ → ℂ, (∀ n, H n = conj (E n)) ∧ CharacterSpan (plusReading H))

theorem CharacterPair.readings {E : ℕ → ℂ} (h : CharacterPair E)
    (cx : AHVRPNT_UNCONDITIONAL) :
    Small (plusReading E) ∧ Small (minusReading E) := by
  refine ⟨h.1.small cx, ?_⟩
  rcases h.2 with hm | ⟨H, hc, hp⟩
  · exact hm.small cx
  · rw [← conjugate_reading hc]
    exact hp.small cx

theorem CharacterPair.of_real {E : ℕ → ℂ}
    (h : ∀ n, (E n).im = 0) (hp : CharacterSpan (plusReading E)) :
    CharacterPair E := by
  refine ⟨hp, Or.inr ⟨E, fun n => ?_, hp⟩⟩
  apply Complex.ext <;> simp [h]

end Secondgen.Admission.OddURH.WX06

end
