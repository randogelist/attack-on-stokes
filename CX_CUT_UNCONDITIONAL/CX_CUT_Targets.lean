import CX_CUT_Registry

/-! Statements and tail reductions. The analytic proofs of the prefix
bounds are in the accompanying paper. No proof of a prefix is assumed globally. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment

def AbsolutePrefix (R : ℕ → Row) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 115 → |total (cut R) m| < bound m

def PrefixTarget : Prop :=
  AbsolutePrefix coreRows ∧ ∀ S : Registry, AbsolutePrefix (UniversalRows S)

def MonicTarget : Prop :=
  ∀ xs : List ℤ, xs ≠ [] → ∀ k : ℕ, 1 ≤ k → k ≤ 130 →
    |moment (oneCut (filtered xs)) k| < allowance (oneCut (filtered xs)) k

def CubicTarget : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 144 →
    |moment (oneCut (filtered [-2,0,0])) k| <
      allowance (oneCut (filtered [-2,0,0])) k

def RegistryDifferenceTarget : Prop :=
  ∀ (S T : Registry) (m : ℕ), 1 ≤ m → m ≤ 29869 →
    |registryTotal S m - registryTotal T m| <
      (if m ≤ 28129 then (64 : ℝ) else 320) * (m : ℝ)^3

def MonicBoundTarget : Prop :=
  ∀ xs : List ℤ, xs ≠ [] → ∀ k : ℕ, 100 ≤ k →
    |moment (oneCut (filtered xs)) k| ≤
      (xs.length : ℝ) * (7/6 : ℝ)^k *
      ((22/5 : ℝ) * (Real.log ((k : ℝ) / (2*Real.log k)) + (3/2 : ℝ) / Real.log k))

def ArithmeticTarget : Prop :=
  PrefixTarget ∧ MonicTarget ∧ CubicTarget ∧ RegistryDifferenceTarget ∧ MonicBoundTarget

theorem full_prefix_iff_empty :
    (∀ S : Registry, AbsolutePrefix (UniversalRows S)) ↔
      AbsolutePrefix (UniversalRows ∅) := by
  refine ⟨fun h => h ∅, ?_⟩
  intro h S m hm le
  change |registryTotal S m| < bound m
  rw [registryTotal_eq S ∅ m (Or.inl (by omega))]
  exact h m hm le

theorem cut_iff_tail_of_prefix {R : ℕ → Row} (h : AbsolutePrefix R) :
    CX_CUT R ↔ ∀ m : ℕ, 116 ≤ m → total (cut R) m ≤ bound m := by
  constructor
  · exact fun t m hm => t m (by omega)
  · intro t m hm
    by_cases small : m ≤ 115
    · exact (le_abs_self _).trans (h m hm small).le
    · exact t m (by omega)

end CutConstruction
end
