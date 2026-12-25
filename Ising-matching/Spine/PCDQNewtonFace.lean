import Spine.PCDQAlgebraicityResidual

/-! PreLean Newton-face finite sum donor. The physical high-q asymptotic
is the literature input of Grimmett 7.34; this module does not claim
to have formalized that theorem or to have found an algebraic relation. -/
namespace IsingMatching
open Filter Topology
open scoped BigOperators

def newtonWeight (d L : ℕ) (x : ℕ × ℕ) : ℕ :=
  d*(L-x.1)+x.2

theorem PCDQ_NEWTON_NORMALIZED_LIMIT {I : Type*}
    (S : Finset I) (a : I → ℝ) (e b : I → ℕ) (t u : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun n => ∑ i ∈ S, a i*(t n)^e i*(u n)^b i) atTop
      (𝓝 (∑ i ∈ S, if e i = 0 then a i else 0)) := by
  apply tendsto_finset_sum
  intro i hi
  have h : Tendsto (fun n => a i*(t n)^e i*(u n)^b i) atTop
      (𝓝 (a i*(0:ℝ)^e i*(1:ℝ)^b i)) :=
    (tendsto_const_nhds.mul (ht.pow (e i))).mul (hu.pow (b i))
  by_cases he : e i = 0
  · simpa [he] using h
  · simpa [he, zero_pow he] using h

theorem PCDQ_NEWTON_NORMALIZED_ZERO {I : Type*}
    (S : Finset I) (a : I → ℝ) (e b : I → ℕ) (t u : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 1))
    (hzero : ∀ n, (∑ i ∈ S, a i*(t n)^e i*(u n)^b i)=0) :
    (∑ i ∈ S, if e i=0 then a i else 0)=0 := by
  have hz : Tendsto (fun n => ∑ i ∈ S, a i*(t n)^e i*(u n)^b i)
      atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (PCDQ_NEWTON_NORMALIZED_LIMIT S a e b t u ht hu) hz

private theorem newtonWeight_injective_low (d L : ℕ) (x y : ℕ × ℕ)
    (hx : x.1 ≤ L) (hy : y.1 ≤ L) (hxj : x.2 < d) (hyj : y.2 < d)
    (hw : newtonWeight d L x = newtonWeight d L y) : x=y := by
  unfold newtonWeight at hw
  have hhead : x.1=y.1 := by
    by_contra hh
    rcases lt_or_gt_of_ne hh with h|h
    · have hgap : L-y.1+1 ≤ L-x.1 := by omega
      have hm := Nat.mul_le_mul_left d hgap
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    · have hgap : L-x.1+1 ≤ L-y.1 := by omega
      have hm := Nat.mul_le_mul_left d hgap
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  have hj : x.2=y.2 := by rw [hhead] at hw; omega
  exact Prod.ext hhead hj

/-- An annihilating nonempty leading face cannot lie inside Y-degree < d. -/
theorem PCDQ_NEWTON_FACE_DEGREE_LOWER_BOUND
    (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) (d L m : ℕ)
    (hL : ∀ x ∈ S, x.1 ≤ L) (ha : ∀ x ∈ S, a x ≠ 0)
    (hm : ∃ x ∈ S, newtonWeight d L x=m)
    (hface : (∑ x ∈ S, if newtonWeight d L x=m then a x else 0)=0) :
    ∃ x ∈ S, d ≤ x.2 := by
  classical
  by_contra! hsmall
  obtain ⟨x,hx,he⟩ := hm
  rw [Finset.sum_eq_single x] at hface
  · simp [he] at hface
    exact ha x hx hface
  · intro y hy hyn
    have hne : newtonWeight d L y ≠ m := by
      intro hey
      apply hyn
      exact newtonWeight_injective_low d L y x (hL y hy) (hL x hx)
        (hsmall y hy) (hsmall x hx) (hey.trans he.symm)
    simp [hne]
  · exact fun h => (h hx).elim

#print axioms PCDQ_NEWTON_NORMALIZED_LIMIT
#print axioms PCDQ_NEWTON_NORMALIZED_ZERO
#print axioms PCDQ_NEWTON_FACE_DEGREE_LOWER_BOUND
end IsingMatching
