import Spine.Expansion
import Spine.Dyadic
import Spine.Dominance
import Spine.Cert
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

noncomputable section

namespace OddZetaTwoThirds

/-- A summable majorant for a sequence, normalized by a pointwise factor C.
The bound 32 r² is the common grid estimate in BX05 and BX08. -/
def GridBound (r : ℕ) (C : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ (w : ℕ → ℝ) (total : ℝ), HasSum w total ∧ total ≤ 32 * (r : ℝ)^2 ∧
    ∀ i, |f i| ≤ C * w i

theorem GridBound.sum_bound {r : ℕ} {C v : ℝ} {f : ℕ → ℝ}
    (h : GridBound r C f) (hc : 0 ≤ C) (hf : HasSum f v) :
    |v| ≤ 32 * (r : ℝ)^2 * C := by
  obtain ⟨w, t, hw, ht, hpt⟩ := h
  have ha : v ≤ C * t :=
    hasSum_le (fun i => (le_abs_self _).trans (hpt i)) hf (hw.mul_left C)
  have hb : -v ≤ C * t :=
    hasSum_le (fun i => (neg_le_abs _).trans (hpt i)) hf.neg (hw.mul_left C)
  calc
    |v| ≤ C * t := abs_le.mpr ⟨neg_le.mp hb, ha⟩
    _ ≤ C * (32 * (r : ℝ)^2) := mul_le_mul_of_nonneg_left ht hc
    _ = _ := mul_comm _ _

/-- Weighted evaluation of the same family of basis terms. The outer
index i enumerates grid points, starting at the first surviving point. -/
def testTerm (J : Finset ℕ) (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ J, u j * f j i

theorem testTerm_sum {J : Finset ℕ} {f : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (u : ℕ → ℝ) (hf : ∀ j ∈ J, HasSum (f j) (v j)) :
    HasSum (testTerm J u f) (∑ j ∈ J, u j * v j) := by
  exact hasSum_sum (f := fun j i => u j * f j i) (a := fun j => u j * v j)
    (s := J) (fun j hj => (hf j hj).mul_left (u j))

/-- The basis is indexed exactly by the even degrees through floor(sn/100). -/
def basisIndices (N n : ℕ) : Finset ℕ :=
  (Finset.range ((2 * N + 1) * n / 100 + 1)).filter (fun j => j % 2 = 0)

/-- The remaining problem is to construct these data from the joint
numerators. Both bounds concern the very same array f of scaled terms.
No nonvanishing conclusion or irrationality information is a field. -/
structure MomentData (x : ℕ → ℝ) (N r : ℕ) (I : Finset ℕ) (n : ℕ) where
  f : ℕ → ℕ → ℝ
  v : ℕ → ℝ
  u : ℕ → ℝ
  E : ℝ
  scale : ℝ
  m : ℕ
  hE : 1 ≤ E
  hs : 0 < scale
  hr : 32 * (r : ℝ)^2 ≤ Real.exp E
  hm : 200000 * E ≤ (m : ℝ)
  polar : ∀ j ∈ basisIndices N n, PolarExpansion x N I n (v j)
  sums : ∀ j ∈ basisIndices N n, HasSum (f j) (v j)
  small : ∀ j ∈ basisIndices N n, GridBound r (Real.exp (-(exponent N n : ℝ))) (f j)
  first : scale * Real.exp (-(8000 * E)) ≤ |testTerm (basisIndices N n) u f 0|
  tail : GridBound r (scale * Real.exp (43013 * E) * ((4 : ℝ)⁻¹)^m)
    (fun i => testTerm (basisIndices N n) u f (i + 1))

namespace MomentData

variable {x : ℕ → ℝ} {N r : ℕ} {I : Finset ℕ} {n : ℕ}

/-- Pass from pointwise bounds to a nonzero basis moment by linearity,
removal of the initial term and strict tail control. -/
theorem exists_nonzero (d : MomentData x N r I n) :
    ∃ j ∈ basisIndices N n, 0 < |d.v j| := by
  let J := basisIndices N n
  let F := testTerm J d.u d.f
  let V := ∑ j ∈ J, d.u j * d.v j
  have hsum : HasSum F V := testTerm_sum d.u d.sums
  have htail : HasSum (fun i => F (i + 1)) (V - F 0) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hsum
  have hs := d.hs
  have ht := d.tail.sum_bound (by positivity) htail
  have hR : |V - F 0| ≤ d.scale *
      (32 * (r : ℝ)^2 * Real.exp (43013 * d.E) * ((4 : ℝ)⁻¹)^d.m) := by
    refine ht.trans_eq ?_
    ring
  obtain ⟨hM, hhalf⟩ := dominance d.hE d.hs d.hr d.hm d.first hR
  have heq : ∑ j ∈ J, d.u j * d.v j = F 0 + (V - F 0) := by
    change V = F 0 + (V - F 0)
    ring
  obtain ⟨hpos, j, hj, hj'⟩ := bx09_lb_of_tail (J := J) (u := d.u) (vals := d.v)
    hM hhalf heq
  exact ⟨j, hj, hpos.trans_le hj'⟩

/-- [W] with explicit control of all Q up to the dyadic bound. -/
theorem smallForm (d : MomentData x N r I n) (hr : 16 ≤ r)
    (hp : 100*r ≤ exponent N n) {Q : ℕ} (hQ : Q ≤ 2 ^ exponent N n) :
    SmallForm x (Finset.Icc 1 N \ I) Q := by
  obtain ⟨j, hj, hpos⟩ := d.exists_nonzero
  obtain ⟨c, b, he⟩ := (d.polar j hj).integer_form
  have hv := (d.small j hj).sum_bound (Real.exp_pos _).le (d.sums j hj)
  refine ⟨c, b, ?_⟩
  rw [← he]
  exact ⟨hpos, form_size hr hp hQ hv⟩

end MomentData

end OddZetaTwoThirds

end
