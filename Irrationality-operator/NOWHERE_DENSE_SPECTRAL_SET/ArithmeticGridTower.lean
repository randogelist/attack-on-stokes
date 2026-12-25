import NOWHERE_DENSE_SPECTRAL_SET.FiniteGridClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer-only grid refinement schedule for the finite-grid receiver.
Cell nesting and hole geometry are proved rather than assumed.
The remaining tower input contains finite Fourier equations, cardinal
mass, cofinal integer mesh, and omitted subcell witnesses. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology

/-- Child inclusion expressed only in integer endpoint inequalities. -/
def gridRefines {d : ℕ} (q r : ℕ) (a b : GridIndex d) : Prop :=
  ∀ i, a i * r ≤ b i * q ∧ (b i+1)*q ≤ (a i+1)*r

theorem NDS_gridRefines_subset {d : ℕ} {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {a b : GridIndex d} (h : gridRefines q r a b) :
    gridClosedCell r b ⊆ gridClosedCell q a := by
  intro x hx
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  constructor
  · intro i
    have hi : (a i : ℝ) / q ≤ (b i : ℝ) / r := by
      apply (div_le_div_iff₀ hqr hrr).mpr
      exact_mod_cast (h i).1
    exact hi.trans (hx.1 i)
  · intro i
    have hi : ((b i : ℝ)+1) / r ≤ ((a i : ℝ)+1) / q := by
      apply (div_le_div_iff₀ hrr hqr).mpr
      exact_mod_cast (h i).2
    exact (hx.2 i).trans hi

def gridMid {d : ℕ} (q : ℕ) (a : GridIndex d) : X d :=
  fun i => ((a i : ℝ)+1/2)/q

theorem NDS_gridMid_mem {d : ℕ} (q : ℕ) (hq : 0 < q) (a : GridIndex d) :
    gridMid q a ∈ gridClosedCell q a := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · intro i
    apply (div_le_div_iff_of_pos_right hqr).mpr
    linarith
  · intro i
    apply (div_le_div_iff_of_pos_right hqr).mpr
    linarith

theorem NDS_gridMid_not_other {d : ℕ} (q : ℕ) (hq : 0 < q)
    {a b : GridIndex d} (hab : a ≠ b) :
    gridMid q b ∉ gridClosedCell q a := by
  intro hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hs : (a i : ℝ)+1 ≤ (b i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hlt' : ((a i : ℝ)+1)/q < ((b i : ℝ)+1/2)/q :=
      (div_lt_div_iff_of_pos_right hqr).mpr (by linarith)
    exact (not_lt_of_ge (hx.2 i)) hlt'
  · have hs : (b i : ℝ)+1 ≤ (a i : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hlt' : ((b i : ℝ)+1/2)/q < (a i : ℝ)/q :=
      (div_lt_div_iff_of_pos_right hqr).mpr (by linarith)
    exact (not_lt_of_ge (hx.1 i)) hlt'

theorem NDS_gridMid_omitted {d : ℕ} (q : ℕ) (hq : 0 < q)
    (A : Finset (GridIndex d)) {b : GridIndex d} (hb : b ∉ A) :
    gridMid q b ∉ gridClosedDomain q A := by
  intro hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  obtain ⟨haA,hm⟩ := mem_iUnion.mp ha
  have hne : a ≠ b := fun he => hb (he ▸ haA)
  exact NDS_gridMid_not_other q hq hne hm

/-- Each cell has sup-metric diameter at most 1/q. -/
theorem NDS_gridCell_dist_le {d : ℕ} (q : ℕ) (hq : 0 < q)
    (a : GridIndex d) {x y : X d} (hx : x ∈ gridClosedCell q a)
    (hy : y ∈ gridClosedCell q a) :
    dist x y ≤ (q : ℝ)⁻¹ := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hwidth : gridHi q a i - gridLo q a i = (q : ℝ)⁻¹ := by
    unfold gridHi gridLo
    ring
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hx.1 i,hx.2 i,hy.1 i,hy.2 i]

/-- Every arithmetic grid constraint can be checked on finite stages;
cofinal mesh and omission are countable scheduling requirements. -/
structure ArithmeticSpectralGridTower (d : ℕ) where
  q : ℕ → ℕ
  A : ℕ → Finset (GridIndex d)
  L : ℕ → Finset (GridIndex d)
  pair : ∀ n, gridPair (q n) (A n) (L n)
  cofinalMesh : ∀ m : ℕ, ∃ n, m < q n
  parent : ∀ n b, b ∈ A (n+1) →
    ∃ a ∈ A n, gridRefines (q n) (q (n+1)) a b
  mass : ∃ c : ℝ≥0∞, 0 < c ∧
    ∀ n, c ≤ ((A n).card : ℝ≥0∞) * (ENNReal.ofReal ((q n : ℝ)⁻¹))^d
  omittedCell : ∀ n a, a ∈ A n →
    ∃ m b, b ∉ A m ∧ gridRefines (q n) (q m) a b

theorem NDS_arithmeticGrid_nested {d : ℕ} (T : ArithmeticSpectralGridTower d) :
    Antitone (fun n => gridClosedDomain (T.q n) (T.A n)) := by
  apply antitone_nat_of_succ_le
  intro n x hx
  obtain ⟨b,hb⟩ := mem_iUnion.mp hx
  obtain ⟨hbA,hxb⟩ := mem_iUnion.mp hb
  obtain ⟨a,ha,href⟩ := T.parent n b hbA
  exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,
    NDS_gridRefines_subset (T.pair n).1 (T.pair (n+1)).1 href hxb⟩⟩

theorem NDS_arithmeticGrid_holes {d : ℕ} (T : ArithmeticSpectralGridTower d)
    (U : Set (X d)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n, ¬ U ⊆ gridClosedDomain (T.q n) (T.A n) := by
  by_contra! h
  obtain ⟨x,hx⟩ := hne
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨m,hm⟩ := exists_nat_gt ε⁻¹
  obtain ⟨n,hn⟩ := T.cofinalMesh m
  have hqn : (0 : ℝ) < T.q n := by exact_mod_cast (T.pair n).1
  have hqgt : ε⁻¹ < (T.q n : ℝ) := hm.trans (by exact_mod_cast hn)
  have hsmall : (T.q n : ℝ)⁻¹ < ε := (inv_lt_comm₀ hqn hε).mpr hqgt
  have hxn := h n hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hxn
  obtain ⟨haA,hxa⟩ := mem_iUnion.mp ha
  obtain ⟨k,b,hb,href⟩ := T.omittedCell n a haA
  let z := gridMid (T.q k) b
  have hza : z ∈ gridClosedCell (T.q n) a :=
    NDS_gridRefines_subset (T.pair n).1 (T.pair k).1 href
      (NDS_gridMid_mem _ (T.pair k).1 b)
  have hzU : z ∈ U := hball
    ((NDS_gridCell_dist_le _ (T.pair n).1 a hza hxa).trans_lt hsmall)
  exact NDS_gridMid_omitted _ (T.pair k).1 (T.A k) hb (h k hzU)

def ArithmeticSpectralGridTower.toGeometry {d : ℕ}
    (T : ArithmeticSpectralGridTower d) : SpectralGridTower d where
  q := T.q
  A := T.A
  L := T.L
  pair := T.pair
  nested := NDS_arithmeticGrid_nested T
  mass := T.mass
  holes := NDS_arithmeticGrid_holes T

/-- All grid geometry is native. Only the arithmetic tower and the
explicit literature/paper spectral-lift and convergence inputs remain. -/
theorem NDS_remote_from_arithmeticGrid {d : ℕ} (hd : 2 ≤ d)
    (KM : CX_KM_gridLift) (Glim : GL_antitoneSpectralLimit)
    (T : ArithmeticSpectralGridTower d) : RemoteEndpoint :=
  NDS_remote_from_gridTower hd KM Glim T.toGeometry

#print axioms NDS_gridRefines_subset
#print axioms NDS_gridMid_omitted
#print axioms NDS_gridCell_dist_le
#print axioms NDS_arithmeticGrid_nested
#print axioms NDS_arithmeticGrid_holes
#print axioms NDS_remote_from_arithmeticGrid

end NowhereDenseSpectralNative
