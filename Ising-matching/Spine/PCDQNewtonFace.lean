import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic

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

/-- Actual change of variables, not a separately postulated zero
of the normalized expression. The input sequence satisfies t^d*q=1,
z=t*u, t->0, u->1, as in the large-q physical asymptotic. -/
theorem PCDQ_NEWTON_FACE_OF_RELATION
    (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) (d L : ℕ)
    (hL : ∀ x ∈ S, x.1 ≤ L) (hne : S.Nonempty)
    (ha : ∀ x ∈ S, a x ≠ 0)
    (t u q z : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 1))
    (htne : ∀ n, t n ≠ 0)
    (hq : ∀ n, (t n)^d*q n=1) (hz : ∀ n, z n=t n*u n)
    (hroot : ∀ n, (∑ x ∈ S, a x*(q n)^x.1*(z n)^x.2)=0) :
    ∃ x ∈ S, d ≤ x.2 := by
  classical
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image S (newtonWeight d L) hne
  let m := newtonWeight d L y
  have hm (x : ℕ × ℕ) (hx : x ∈ S) : m ≤ newtonWeight d L x := hmin x hx
  have hnorm (n : ℕ) :
      (∑ x ∈ S, a x*(t n)^(newtonWeight d L x-m)*(u n)^x.2)=0 := by
    have hscale : (t n)^m *
        (∑ x ∈ S, a x*(t n)^(newtonWeight d L x-m)*(u n)^x.2) =
        (t n)^(d*L)*(∑ x ∈ S, a x*(q n)^x.1*(z n)^x.2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      have hle := hm x hx
      have hsplit : m + (newtonWeight d L x-m)=newtonWeight d L x := by
        omega
      have hpow : (t n)^m*(t n)^(newtonWeight d L x-m) =
          (t n)^newtonWeight d L x := by
        rw [← pow_add, hsplit]
      have hLsplit : d*L=d*(L-x.1)+d*x.1 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (hL x hx)]
      have hqpow : ((t n)^(d*x.1))*(q n)^x.1=1 := by
        rw [pow_mul, ← mul_pow, hq n, one_pow]
      calc
        _ = a x*((t n)^m*(t n)^(newtonWeight d L x-m))*(u n)^x.2 := by ring
        _ = a x*(t n)^newtonWeight d L x*(u n)^x.2 := by rw [hpow]
        _ = a x*(t n)^(d*(L-x.1))*(t n)^x.2*(u n)^x.2 := by
          rw [newtonWeight, pow_add]
          ring
        _ = a x*(t n)^(d*(L-x.1))*((t n)^(d*x.1)*(q n)^x.1)*
              (t n)^x.2*(u n)^x.2 := by rw [hqpow]; ring
        _ = (t n)^(d*L)*(a x*(q n)^x.1*(z n)^x.2) := by
          rw [hLsplit, pow_add, hz n, mul_pow]
          ring
    rw [hroot n, mul_zero] at hscale
    exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero _ (htne n))
  have hface := PCDQ_NEWTON_NORMALIZED_ZERO S a
    (fun x => newtonWeight d L x-m) Prod.snd t u ht hu hnorm
  have heq : (∑ x ∈ S, if newtonWeight d L x=m then a x else 0)=0 := by
    calc
      _ = ∑ x ∈ S, if newtonWeight d L x-m=0 then a x else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        have h := hm x hx
        have he : newtonWeight d L x-m=0 ↔ newtonWeight d L x=m := by omega
        simp [he]
      _ = 0 := hface
  exact PCDQ_NEWTON_FACE_DEGREE_LOWER_BOUND S a d L m hL ha ⟨y,hy,rfl⟩ heq

#print axioms PCDQ_NEWTON_FACE_OF_RELATION

#print axioms PCDQ_NEWTON_NORMALIZED_LIMIT
#print axioms PCDQ_NEWTON_NORMALIZED_ZERO
#print axioms PCDQ_NEWTON_FACE_DEGREE_LOWER_BOUND
end IsingMatching
