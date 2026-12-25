import NOWHERE_DENSE_SPECTRAL_SET.DLUniformity
import Mathlib.Tactic.Ring

/-! Native arithmetic side of the canonical DL density obstruction.
This proves the actual lattice-coset cover with an exact finite
cardinality bound. The Fourier-integral volume bound and torus
Haar argument remain indexed paper deductions, not admitted results. -/

set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set
open scoped BigOperators

def IntegralVector {d : ℕ} (x : X d) : Prop :=
  ∀ i, ∃ k : ℤ, x i = (k : ℝ)

def IntegralMatrix {d : ℕ} (A : RMatrix d) : Prop :=
  ∀ i j, ∃ k : ℤ, A i j = (k : ℝ)

theorem NDS_integral_zero (d : ℕ) : IntegralVector (0 : X d) := by
  intro i
  exact ⟨0,by simp⟩

theorem NDS_integral_add {d : ℕ} {a b : X d}
    (ha : IntegralVector a) (hb : IntegralVector b) : IntegralVector (a+b) := by
  intro i
  obtain ⟨u,hu⟩ := ha i
  obtain ⟨v,hv⟩ := hb i
  exact ⟨u+v,by simp [Pi.add_apply,hu,hv]⟩

theorem NDS_integral_transpose {d : ℕ} {A : RMatrix d}
    (hA : IntegralMatrix A) : IntegralMatrix (matTranspose A) := by
  intro i j
  exact hA j i

theorem NDS_integral_apply {d : ℕ} {A : RMatrix d} {z : X d}
    (hA : IntegralMatrix A) (hz : IntegralVector z) :
    IntegralVector (matApply A z) := by
  classical
  choose v hv using hA
  choose w hw using hz
  intro i
  refine ⟨∑ j, v i j * w j,?_⟩
  simp only [matApply,hv,hw,Int.cast_sum,Int.cast_mul]

theorem NDS_matApply_zero {d : ℕ} (A : RMatrix d) :
    matApply A 0 = 0 := by
  funext i
  simp [matApply]

theorem NDS_matApply_add {d : ℕ} (A : RMatrix d) (x y : X d) :
    matApply A (x+y) = matApply A x + matApply A y := by
  funext i
  simp [matApply,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem NDS_matApply_prod {d : ℕ} (A B : RMatrix d) (x : X d) :
    matApply (matProd A B) x = matApply A (matApply B x) := by
  funext i
  simp only [matApply,matProd,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem NDS_matTranspose_prod {d : ℕ} (A B : RMatrix d) :
    matTranspose (matProd A B) = matProd (matTranspose B) (matTranspose A) := by
  funext i j
  simp [matTranspose,matProd,mul_comm]

/-- The actual frequency lattice P_n^T Z^d. -/
def DL_frequencyLattice {d : ℕ} (D : DLHadamardTower d) (n : ℕ) : Set (X d) :=
  {x | ∃ z : X d, IntegralVector z ∧ x = matApply (matTranspose (DL_Rprod D n)) z}

theorem NDS_DL_lattice_zero {d : ℕ} (D : DLHadamardTower d) (n : ℕ) :
    0 ∈ DL_frequencyLattice D n :=
  ⟨0,NDS_integral_zero d,(NDS_matApply_zero _).symm⟩

theorem NDS_DL_lattice_add {d : ℕ} (D : DLHadamardTower d) (n : ℕ)
    {x y : X d} (hx : x ∈ DL_frequencyLattice D n) (hy : y ∈ DL_frequencyLattice D n) :
    x+y ∈ DL_frequencyLattice D n := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u+v,NDS_integral_add hu hv,(NDS_matApply_add _ _ _).symm⟩

theorem NDS_DL_lattice_step {d : ℕ} (D : DLHadamardTower d) (n : ℕ) :
    DL_frequencyLattice D (n+1) ⊆ DL_frequencyLattice D n := by
  rintro x ⟨z,hz,rfl⟩
  refine ⟨matApply (matTranspose (D.R n)) z,
    NDS_integral_apply (NDS_integral_transpose (D.integralR n)) hz,?_⟩
  rw [DL_Rprod,NDS_matTranspose_prod,NDS_matApply_prod]

theorem NDS_DL_lattice_antitone {d : ℕ} (D : DLHadamardTower d) :
    Antitone (DL_frequencyLattice D) :=
  antitone_nat_of_succ_le (NDS_DL_lattice_step D)

/-- Zero digits mean every earlier frequency persists. -/
theorem NDS_DL_freq_mono {d : ℕ} (D : DLHadamardTower d) :
    Monotone (DL_freq D) := by
  apply monotone_nat_of_le_succ
  intro n
  show DL_freq D n ⊆ DL_freq D (n+1)
  intro x hx
  rw [DL_freq]
  apply Finset.mem_image.mpr
  refine ⟨(x,0),Finset.mem_product.mpr ⟨hx,D.zeroL n⟩,?_⟩
  simp [NDS_matApply_zero]

/-- Finite prefix cardinality, without any assumed injectivity. -/
theorem NDS_DL_freq_card_le {d : ℕ} (D : DLHadamardTower d) (n : ℕ) :
    (DL_freq D n).card ≤ DL_M D n := by
  induction n with
  | zero => simp [DL_freq,DL_M]
  | succ n ih =>
    rw [DL_freq,DL_M,Finset.prod_range_succ,D.sameCard n]
    calc
      _ ≤ ((DL_freq D n).product (D.L n)).card := Finset.card_image_le
      _ = (DL_freq D n).card * (D.L n).card := Finset.card_product _ _
      _ ≤ DL_M D n * (D.L n).card := Nat.mul_le_mul_right _ ih

/-- Every frequency after stage n is in a coset of the actual
P_n^T Z^d with representative in the native finite prefix. -/
theorem NDS_DL_freq_coset_after {d : ℕ} (D : DLHadamardTower d) (n k : ℕ) :
    ∀ x ∈ DL_freq D (n+k), ∃ a ∈ DL_freq D n,
      ∃ z ∈ DL_frequencyLattice D n, x = a+z := by
  induction k with
  | zero =>
    intro x hx
    exact ⟨x,by simpa using hx,0,NDS_DL_lattice_zero D n,by simp⟩
  | succ k ih =>
    intro x hx
    rw [Nat.add_succ,DL_freq] at hx
    obtain ⟨⟨b,l⟩,hbl,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hb,hl⟩ := Finset.mem_product.mp hbl
    obtain ⟨a,ha,z,hz,rfl⟩ := ih b hb
    have hu : matApply (matTranspose (DL_Rprod D (n+k))) l ∈
        DL_frequencyLattice D (n+k) :=
      ⟨l,D.integralL _ _ hl,rfl⟩
    have hun := NDS_DL_lattice_antitone D (Nat.le_add_right n k) hu
    exact ⟨a,ha,z+_,NDS_DL_lattice_add D n hz hun,by simp [add_assoc]⟩

/-- Exact coset cover of the entire canonical frequency set. -/
theorem NDS_DL_spectrum_coset_cover {d : ℕ} (D : DLHadamardTower d) (n : ℕ) :
    ∀ x ∈ DL_spectrumSet D, ∃ a ∈ DL_freq D n,
      ∃ z ∈ DL_frequencyLattice D n, x = a+z := by
  intro x hx
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
  by_cases h : m ≤ n
  · exact ⟨x,NDS_DL_freq_mono D h hm,0,NDS_DL_lattice_zero D n,by simp⟩
  · have hnm : n ≤ m := le_of_lt (lt_of_not_ge h)
    have he : n+(m-n) = m := Nat.add_sub_of_le hnm
    exact NDS_DL_freq_coset_after D n (m-n) x (by rwa [he])

#print axioms NDS_DL_lattice_antitone
#print axioms NDS_DL_freq_card_le
#print axioms NDS_DL_freq_coset_after
#print axioms NDS_DL_spectrum_coset_cover

end NowhereDenseSpectralNative
