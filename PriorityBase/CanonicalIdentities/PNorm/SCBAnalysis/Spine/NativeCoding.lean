import PNorm.SCBAnalysis.Spine.Fixed
import PNorm.Spine.Classes

/-! Native language classes, prefix descent and the series in (1). -/
noncomputable section
set_option autoImplicit false
namespace PNorm.SCBAnalysis

/-- Interfaces to the concrete tagged verifier and the list of clocked
programs. A question outside the regular width can be canonicalized
before it is encoded. Only one compiled index may be used for all rows. -/
structure PrefixData (S : Spectrum) where
  width : ℕ → ℕ
  bounded : ∀ x y, S.verify x y → y < 2 ^ width x
  encode : ℕ → ℕ → ℕ → Word
  language : Bits
  spec : ∀ x r p, language (rank (encode x r p)) = true ↔ feasible S.verify x r p
  inNP : language ∈ PNorm.NP
  compile : ∀ f : Bits, f ∈ PNorm.P → ∃ j, ∀ x, S.answers j x
    (descend (fun y r p => f (rank (encode y r p))) x (width x) 0)

theorem PrefixData.solver {S : Spectrum} (C : PrefixData S)
    (hp : C.language ∈ PNorm.P) : ∃ j, Solves S.verify S.answers j :=
  solver_of_exact_questions_of_bound
    (ask := fun x r p => C.language (rank (C.encode x r p)))
    C.bounded C.spec (C.compile C.language hp)

theorem PrefixData.separate {S : Spectrum} (C : PrefixData S) (h : Escapes S) :
    PNorm.P ≠ PNorm.NP := by
  intro he
  have hp : C.language ∈ PNorm.P := he.symm ▸ C.inNP
  exact no_solver_of_misses h (C.solver hp)

/-- Arithmetic part of R02. none represents timeout or malformed output.
The enumeration and Cook–Levin reduction are explicit inputs. -/
structure Receiver where
  sat : Bits
  clock : ℕ → ℕ → Option Bool
  inNP : sat ∈ PNorm.NP
  enumeration : sat ∈ PNorm.P ↔ ∃ w, ∀ x, clock w x = some (sat x)
  reduction : sat ∈ PNorm.P → ∀ f ∈ PNorm.NP, f ∈ PNorm.P

namespace Receiver

def correct (R : Receiver) (w : ℕ) : Prop := ∀ x, R.clock w x = some (R.sat x)

def density (R : Receiver) : ℝ := alpha R.correct

theorem correct_iff_eq (R : Receiver) :
    (∃ w, R.correct w) ↔ PNorm.P = PNorm.NP := by
  constructor
  · intro h
    exact Set.Subset.antisymm PNorm.P_subset_NP
      (fun {_} hf => R.reduction (R.enumeration.mpr h) _ hf)
  · intro he
    exact R.enumeration.mp (he.symm ▸ R.inNP)

theorem zero_iff_ne (R : Receiver) : R.density = 0 ↔ PNorm.P ≠ PNorm.NP := by
  unfold density
  exact (alpha_eq_zero_iff R.correct).trans (not_congr R.correct_iff_eq)

end Receiver

/-- Separate consequence of (237) with the positive-shell calibration.
This theorem makes no claim about the time of a physical observation. -/
theorem arithmetic_only {S : Spectrum} (C : PrefixData S) (R : Receiver)
    (hs : PositiveShell S) (hp : S.passesOften) :
    PNorm.P ≠ PNorm.NP ∧ R.density = 0 := by
  have hn := C.separate (escapes_of_positive_shell hs hp)
  exact ⟨hn, R.zero_iff_ne.mpr hn⟩

end PNorm.SCBAnalysis
end
