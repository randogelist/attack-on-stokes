import Spine.Envelope
import Spine.TailPoint
import Spine.BasisPoint

noncomputable section

namespace OddZetaTwoThirds

/-- Raw data for the sorted grid after dropping the zero initial segment.
Here z i is the normalized coordinate, H i the value of the translated
numerator at the corresponding point, and nodes the interpolation list.
The scale is the common denominator power times the first kernel value. -/
structure GridMoments (x : ℕ → ℝ) (N r : ℕ) (I : Finset ℕ) (n : ℕ) where
  z : ℕ → ℝ
  H : ℕ → ℝ
  nodes : ℕ → ℝ
  f : ℕ → ℕ → ℝ
  v : ℕ → ℝ
  u : ℕ → ℝ
  a : ℝ
  δ : ℝ
  E : ℝ
  scale : ℝ
  m : ℕ
  M : ℕ
  J : ℕ
  K : ℕ
  hK : 0 < K
  card : K ≤ 16*r^2
  sorted : Monotone z
  step : ∀ i, (n : ℝ) * z i + 1 ≤ (n : ℝ) * z (i+K)
  origin : z 0 = a
  ha : 10 ≤ a
  ha' : a ≤ 11
  hδ : 0 < δ
  hE : E = (r : ℝ)^2 * (n : ℝ) * δ
  hE1 : 1 ≤ E
  hs : 0 < scale
  growth : 32 * (r : ℝ)^2 ≤ Real.exp E
  hm : 40000 ≤ (m : ℝ)^2 * δ
  hM : 200000 * E ≤ (M : ℝ)
  hJM : J ≤ M
  degree : (2000*r+1)*n + 2*m*M ≤ (2*N+1)*n/4
  spacing : ∀ j < J, ((j : ℝ)+1) / (16 * (r : ℝ))^2 ≤ nodes j - (n : ℝ) * a
  upper : ∀ j < J, nodes j ≤ (n : ℝ) * (a + δ)
  near : ∀ i, z (i+1) < a + δ → ∃ j < J, (n : ℝ) * z (i+1) = nodes j
  initial : Real.exp (-(8000 * E)) ≤ |H 0|
  numerator : ∀ i, |H i| ≤ Real.exp (43000 * E) * (z i / a)^((2000*r+1)*n)
  polar : ∀ j ∈ basisIndices N n, PolarExpansion x N I n (v j)
  sums : ∀ j ∈ basisIndices N n, HasSum (f j) (v j)
  test : ∀ i, testTerm (basisIndices N n) u f i =
    scale * (Kernel.R n (2*N+1) (Kernel.shift n (z i)) /
      Kernel.R n (2*N+1) (Kernel.shift n a)) * H i *
      Interpolation.P J nodes ((n : ℝ) * a) ((n : ℝ) * z i) *
      Localization.B m (Localization.argument a (z i))^M
  cost : 40001 * E ≤ (((2*N+1)*n : ℕ) : ℝ) / 1000
  degreeH : (2000*r+1)*n ≤ (2*N+1)*n/1000
  degreeU : (2*N+1)*n/100 + n ≤ (2*N+1)*n/50
  product : ∀ j ∈ basisIndices N n, ∀ i,
    |f j i| ≤ 2 * Real.exp (40000 * E) * (1 / (2 : ℝ)^((2*N+1)*n)) *
      (11 * Real.exp 1)^((2*N+1)*n/100+n) * (10 / z i)^((2*N+1)*n) *
      (z i / 10)^((2000*r+1)*n + (2*N+1)*n/100 + n)

namespace GridMoments

variable {x : ℕ → ℝ} {N r : ℕ} {I : Finset ℕ} {n : ℕ}

theorem basis (g : GridMoments x N r I n) (j : ℕ) (hj : j ∈ basisIndices N n) (i : ℕ) :
    |g.f j i| ≤ Real.exp (-(exponent N n : ℝ)) * (10 / g.z i)^(exponent N n) := by
  have hz : 10 ≤ g.z i := g.ha.trans (g.origin.symm.le.trans (g.sorted (Nat.zero_le i)))
  exact basis_point_of_product (s := 2*N+1) (n := n) (D := 2000*r)
    (q := (2*N+1)*n/100) hz g.hE1 g.cost g.degreeU g.degreeH (g.product j hj i)

theorem first_term (g : GridMoments x N r I n) (hr : 0 < r) (hn : 0 < n) :
    g.scale * Real.exp (-(8000 * g.E)) ≤ |testTerm (basisIndices N n) g.u g.f 0| := by
  have hp : ∀ j < g.J, ((n : ℝ) * g.a)^2 ≠ (g.nodes j)^2 := by
    intro j hj
    have hlt : (n : ℝ) * g.a < g.nodes j :=
      sub_pos.mp (lt_of_lt_of_le (by positivity) (g.spacing j hj))
    have ha : 0 < g.a := lt_of_lt_of_le (by norm_num) g.ha
    exact ne_of_lt (pow_lt_pow_left₀ hlt (by positivity) (by decide : (2 : ℕ) ≠ 0))
  have hk := Kernel.R_pos n (2*N+1) (Kernel.shift_pos hn g.ha)
  have he : Localization.argument g.a g.a = 1 := by simp [Localization.argument]
  rw [g.test 0, g.origin, div_self hk.ne', mul_one, Interpolation.P_self hp, mul_one,
    he, Localization.B_at_one, one_pow, mul_one, abs_mul, abs_of_pos g.hs]
  exact mul_le_mul_of_nonneg_left g.initial g.hs.le

theorem after_first (g : GridMoments x N r I n) (hr : 0 < r) (hn : 0 < n) (i : ℕ) :
    |testTerm (basisIndices N n) g.u g.f (i+1)| ≤
      g.scale * Real.exp (43013 * g.E) * ((4 : ℝ)⁻¹)^g.M *
        (g.a / g.z (i+1))^((2*N+1)*n/4) := by
  rw [g.test]
  rcases lt_or_ge (g.z (i+1)) (g.a + g.δ) with h | h
  · obtain ⟨j, hj, hj'⟩ := g.near i h
    rw [hj', Interpolation.P_node _ _ hj, mul_zero, zero_mul, abs_zero]
    have ha : 0 < g.a := lt_of_lt_of_le (by norm_num) g.ha
    have hz : 0 < g.z (i+1) := ha.trans_le (g.origin.symm.le.trans (g.sorted (Nat.zero_le (i+1))))
    have hs := g.hs
    positivity
  · exact bx08_tail_point hr hn g.hδ g.hE g.ha g.ha' h g.spacing g.upper g.hm g.hJM
      (g.numerator (i+1)) g.degree g.hs.le

theorem rank (g : GridMoments x N r I n) (i : ℕ) :
    (n : ℝ) * g.a + ((i / g.K : ℕ) : ℝ) ≤ (n : ℝ) * g.z i := by
  rw [← g.origin]
  exact rank_lower (y := fun j => (n : ℝ) * g.z j)
    (fun _ _ h => mul_le_mul_of_nonneg_left (g.sorted h) (Nat.cast_nonneg _)) g.step i

/-- Both summation bounds are now derived from the sorted coordinates.
The test and the basis rows use a single array of summands. -/
def toMoments (g : GridMoments x N r I n) (hN : 24 ≤ N) (hr : 0 < r) (hn : 0 < n) :
    MomentData x N r I n where
  f := g.f
  v := g.v
  u := g.u
  E := g.E
  scale := g.scale
  m := g.M
  hE := g.hE1
  hs := g.hs
  hr := g.growth
  hm := g.hM
  polar := g.polar
  sums := g.sums
  small := by
    intro j hj
    have hp : 11*n+1 ≤ exponent N n := by
      unfold exponent
      have := grid_exponent hN hn
      omega
    refine GridBound.of_normalized (z := g.z) hn (by norm_num : (0 : ℝ) < 10)
      (by norm_num) hp g.hK g.card (Real.exp_pos _).le ?_ (g.basis j hj)
    intro i
    refine le_trans ?_ (g.rank i)
    exact add_le_add_left (mul_le_mul_of_nonneg_left g.ha (Nat.cast_nonneg _)) _
  first := g.first_term hr hn
  tail := by
    have ha : 0 < g.a := lt_of_lt_of_le (by norm_num) g.ha
    have hs := g.hs
    refine GridBound.of_normalized (z := fun i => g.z (i+1)) hn ha g.ha'
      (grid_exponent hN hn) g.hK g.card (by positivity) ?_ (g.after_first hr hn)
    intro i
    exact (g.rank i).trans (mul_le_mul_of_nonneg_left (g.sorted (Nat.le_succ i))
      (Nat.cast_nonneg _))

end GridMoments

end OddZetaTwoThirds

end
