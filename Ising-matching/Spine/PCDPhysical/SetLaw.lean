import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Physical pc31 spine S01: the independently defined Bernoulli lattice law.
No finite approximation is used to define this measure. -/
namespace IsingMatching.PC31Physical
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

abbrev Vertex := Fin 3 → ℤ

def step (x : Vertex) (i : Fin 3) : Vertex :=
  fun j => x j + if i = j then 1 else 0

/-- Each unoriented nearest-neighbor bond is recorded once, at its lower
endpoint together with its positive coordinate direction. -/
abbrev Bond := Vertex × Fin 3

abbrev Configuration := Set Bond

noncomputable def bondLaw (p : Set.Icc (0 : ℝ) 1) : Measure Configuration :=
  setBernoulli (Set.univ : Set Bond) p

instance bondLaw_probability (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bondLaw p) := by
  unfold bondLaw
  infer_instance

/-- The actual finite weight is already provided by the set-Bernoulli law.
No odds conversion, division by p, or approximating formula is used. -/
theorem PCD_FINITE_SET_BERNOULLI_WEIGHT {ι : Type*} [Countable ι]
    (p : Set.Icc (0 : ℝ) 1) (S A : Finset ι) (hA : A ⊆ S) :
    (setBernoulli (S : Set ι) p).real {(A : Set ι)} =
      (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ (S.card - A.card) := by
  have hs : (A : Set ι) ⊆ (S : Set ι) := by
    intro x hx
    exact hA hx
  rw [setBernoulli_real_singleton p hs S.finite_toSet,
      Set.ncard_sdiff' hs S.finite_toSet]
  simp

/-- Global open adjacency in the actual lattice (not defined by a box). -/
def OpenAdj (ω : Configuration) (x y : Vertex) : Prop :=
  (∃ i : Fin 3, y = step x i ∧ (x,i) ∈ ω) ∨
  (∃ i : Fin 3, x = step y i ∧ (y,i) ∈ ω)

def Connected (ω : Configuration) (x y : Vertex) : Prop :=
  Relation.ReflTransGen (OpenAdj ω) x y

def originCluster (ω : Configuration) : Set Vertex :=
  {x | Connected ω (0 : Vertex) x}

def infiniteOrigin : Set Configuration :=
  {ω | (originCluster ω).Infinite}

noncomputable def parameter (p : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 p), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem parameter_eq (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (parameter p : ℝ) = p := by
  unfold parameter
  simp [min_eq_right hp.2, max_eq_right hp.1]

noncomputable def physicalTheta (p : ℝ) : ℝ :=
  (bondLaw (parameter p)).real infiniteOrigin

end IsingMatching.PC31Physical
