import Mathlib

/-!
# A uniform 2.00924 bound for Peng's cubic convolution problem

This file proves `OldroydBConcentration.universal` for every finite nonnegative
input. The conjectured factor 2 remains open. See `concentration_P` for the
stronger estimate that tracks the mass on long runs.

Extracted from randogelist/attack-on-stokes at 67d939062845dd239438d64973f91f73f9373ae1
using the dependency graph of OldroydBConcentration.universal.
Lean 4.33.0 and Mathlib. The original source modules are indicated below.
-/

-- Spine/Runs.lean
section
/-! Partition the nonzero terms of a finite sequence into arithmetic progressions. -/

namespace OldroydBConcentration

open Finset
noncomputable section

private def active (N : ℕ) (x : ℕ → ℝ) : Finset ℕ :=
  (Icc 1 N).filter (fun i => x i ≠ 0)

private def heads (N n : ℕ) (x : ℕ → ℝ) : Finset ℕ :=
  (active N x).filter (fun a => a - n ∉ active N x)

/-- A zero step has length zero by convention. -/
private theorem exists_stop (N n : ℕ) (x : ℕ → ℝ) (a : ℕ) :
    ∃ k : ℕ, a + k * n ∉ active N x ∨ n = 0 := by
  by_cases hn : n = 0
  · exact ⟨0, Or.inr hn⟩
  have hn' : 1 ≤ n := by omega
  have h : N + 1 ≤ (N + 1) * n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N + 1) hn'
  refine ⟨N + 1, Or.inl ?_⟩
  intro hi
  have hle := (mem_Icc.mp (mem_filter.mp hi).1).2
  omega

private def runLen (N n : ℕ) (x : ℕ → ℝ) (a : ℕ) : ℕ :=
  Nat.find (exists_stop N n x a)

private def progression (N n : ℕ) (x : ℕ → ℝ) (a : ℕ) : Finset ℕ :=
  (range (runLen N n x a)).image (fun k => a + k * n)

/-- Maximal runs of nonzero entries in the cutoff interval, with step n. -/
def runs (N n : ℕ) (x : ℕ → ℝ) : Finset (Finset ℕ) :=
  (heads N n x).image (progression N n x)

private theorem before_stop {N n : ℕ} {x : ℕ → ℝ} {a k : ℕ}
    (hk : k < runLen N n x a) : a + k * n ∈ active N x := by
  by_contra h
  exact Nat.find_min (exists_stop N n x a) hk (Or.inl h)

private theorem at_stop {N n : ℕ} {x : ℕ → ℝ} (hn : 0 < n) (a : ℕ) :
    a + runLen N n x a * n ∉ active N x :=
  (Nat.find_spec (exists_stop N n x a)).resolve_right hn.ne'

private theorem len_pos {N n : ℕ} {x : ℕ → ℝ} {a : ℕ} (hn : 0 < n)
    (ha : a ∈ heads N n x) : 0 < runLen N n x a := by
  apply Nat.pos_of_ne_zero
  intro h
  have ht := at_stop (N := N) (x := x) hn a
  rw [h, Nat.zero_mul, Nat.add_zero] at ht
  exact ht (mem_filter.mp ha).1

private theorem cover {N n : ℕ} {x : ℕ → ℝ} (hn : 0 < n) (i : ℕ)
    (hi : i ∈ active N x) : ∃ J ∈ runs N n x, i ∈ J := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hp : i - n ∈ active N x
    · have hpos : 1 ≤ i - n := (mem_Icc.mp (mem_filter.mp hp).1).1
      obtain ⟨J, hJ, hprev⟩ := ih (i - n) (by omega) hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hJ
      obtain ⟨k, hk, he⟩ := mem_image.mp hprev
      have hk' : k < runLen N n x a := mem_range.mp hk
      have he' : a + (k + 1) * n = i := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, he]
        omega
      have hnext : k + 1 < runLen N n x a := by
        by_contra h
        have hlast : k + 1 = runLen N n x a := by omega
        rw [hlast] at he'
        exact at_stop (N := N) (x := x) hn a (he'.symm ▸ hi)
      exact ⟨progression N n x a, mem_image_of_mem _ ha,
        mem_image.mpr ⟨k + 1, mem_range.mpr hnext, he'⟩⟩
    · have ha : i ∈ heads N n x := mem_filter.mpr ⟨hi, hp⟩
      exact ⟨progression N n x i, mem_image_of_mem _ ha,
        mem_image.mpr ⟨0, mem_range.mpr (len_pos hn ha), by simp⟩⟩

/-- Two heads whose runs meet cannot occur at different positions. -/
private theorem head_le {N n : ℕ} {x : ℕ → ℝ} {a b i : ℕ}
    (ha : a ∈ heads N n x) (hi : i ∈ progression N n x a)
    (hj : i ∈ progression N n x b) : a ≤ b := by
  obtain ⟨k, _, hk⟩ := mem_image.mp hi
  obtain ⟨j, hj', he⟩ := mem_image.mp hj
  have hlen : j < runLen N n x b := mem_range.mp hj'
  by_contra h
  have hkj : k < j := by
    by_contra h'
    have hmul := Nat.mul_le_mul_right n (show j ≤ k by omega)
    omega
  have hprev : a - n = b + (j - (k + 1)) * n := by
    have hmul := Nat.mul_le_mul_right n (show k + 1 ≤ j from hkj)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul]
    omega
  apply (mem_filter.mp ha).2
  rw [hprev]
  exact before_stop (by omega)

private theorem runs_disjoint (N n : ℕ) (x : ℕ → ℝ) :
    Set.PairwiseDisjoint (↑(runs N n x) : Set (Finset ℕ)) (fun J => J) := by
  intro J hJ L hL hne
  change J ∈ runs N n x at hJ
  change L ∈ runs N n x at hL
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hJ
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hL
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hne (congrArg (progression N n x) (le_antisymm (head_le ha hi hj) (head_le hb hj hi)))

theorem sum_runs (N n : ℕ) (x f : ℕ → ℝ) (hn : 0 < n)
    (hz : ∀ i, x i = 0 → f i = 0) :
    (∑ J ∈ runs N n x, ∑ i ∈ J, f i) = ∑ i ∈ Icc 1 N, f i := by
  have hu : (runs N n x).biUnion (fun J => J) = active N x := by
    ext i
    rw [mem_biUnion]
    constructor
    · rintro ⟨J, hJ, hi⟩
      obtain ⟨a, _, rfl⟩ := mem_image.mp hJ
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      exact before_stop (mem_range.mp hk)
    · exact cover hn i
  calc
    (∑ J ∈ runs N n x, ∑ i ∈ J, f i) =
        ∑ i ∈ (runs N n x).biUnion (fun J => J), f i :=
      (Finset.sum_biUnion (runs_disjoint N n x)).symm
    _ = ∑ i ∈ active N x, f i := by rw [hu]
    _ = ∑ i ∈ Icc 1 N, f i := by
      apply Finset.sum_subset (filter_subset _ _)
      intro i hi hi'
      apply hz
      by_contra h
      exact hi' (mem_filter.mpr ⟨hi, h⟩)

theorem run_spec (N n : ℕ) (x : ℕ → ℝ) (hn : 0 < n)
    (cut : ∀ i, N < i → x i = 0) {J : Finset ℕ} (hj : J ∈ runs N n x) :
    ∃ a l : ℕ, 0 < a ∧ 0 < l ∧ J = (range l).image (fun k => a + k*n) ∧
      (∀ k < l, x (a+k*n) ≠ 0) ∧ x (a+l*n) = 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
  have ha' : 1 ≤ a := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  refine ⟨a, runLen N n x a, ha', len_pos hn ha, rfl, ?_, ?_⟩
  · intro k hk
    exact (mem_filter.mp (before_stop hk)).2
  · by_cases ht : N < a + runLen N n x a * n
    · exact cut _ ht
    · by_contra h
      exact at_stop (N := N) (x := x) hn a
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_of_not_gt ht⟩, h⟩)

theorem run_sum (n a l : ℕ) (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ i ∈ (range l).image (fun k => a + k*n), f i) = ∑ k ∈ range l, f (a+k*n) := by
  apply Finset.sum_image
  intro i _ j _ he
  exact mul_right_cancel₀ hn.ne' (Nat.add_left_cancel he)

end
end OldroydBConcentration
end

-- Spine/Defs.lean
section
noncomputable section
namespace OldroydBConcentration
open Finset

def A (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, x n

/-- `E₃ = ∑_{1 ≤ n ≤ N} n³ xₙ²`. -/
def E3 (N : ℕ) (x : ℕ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ 3 * x n ^ 2

/-- `C(x) = ∑_{1 ≤ a, b ≤ N} (a + b)(a² + ab + b²) x_a x_b x_{a+b}`. -/
def C (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
    ((a : ℝ) + b) * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2) * x a * x b * x (a + b)


def u (x : ℕ → ℝ) (i : ℕ) : ℝ := (i : ℝ) * Real.sqrt i * x i
def energy (x : ℕ → ℝ) (J : Finset ℕ) : ℝ := ∑ i ∈ J, (u x i)^2
def corr (x : ℕ → ℝ) (n : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ i ∈ J, u x i * u x (i+n)
def weight (p : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) (J : Finset ℕ) : ℝ :=
  ∑ i ∈ J, p n i * (u x i * u x (i+n))

def Good (x : ℕ → ℝ) (n D H : ℕ) (t : ℝ) (J : Finset ℕ) : Prop :=
  D ≤ J.card ∧ (∃ i ∈ J, H*n < i) ∧ t * energy x J < corr x n J

open scoped Classical in
def X (N : ℕ) (x : ℕ → ℝ) (D H : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, x n *
    (if t * E3 N x < corr x n (Icc 1 N) then
      ∑ J ∈ runs N n x, if Good x n D H t J then energy x J else 0
     else 0)

def Allocation (p : ℕ → ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (x : ℕ → ℝ), (∀ i, 0 ≤ x i) →
    C N x ≤ 2 * ∑ n ∈ Icc 1 N, x n * weight p x n (Icc 1 N)

def FullBound (p : ℕ → ℕ → ℝ) (α ε : ℝ) : Prop :=
  ∀ (N n : ℕ) (x : ℕ → ℝ), 0 < n → (∀ i, 0 ≤ x i) → (∀ i, N < i → x i = 0) →
    ∀ J ∈ runs N n x, weight p x n J ≤ (1-α+ε)*energy x J + α*corr x n J

def ShortBound (p : ℕ → ℕ → ℝ) (D H : ℕ) (δ : ℝ) : Prop :=
  ∀ (N n : ℕ) (x : ℕ → ℝ), 0 < n → (∀ i, 0 ≤ x i) → (∀ i, N < i → x i = 0) →
    ∀ J ∈ runs N n x, (J.card < D ∨ ∀ i ∈ J, i ≤ H*n) →
      weight p x n J ≤ (1-δ)*energy x J

theorem u_nonneg {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ℕ) : 0 ≤ u x i := by
  unfold u
  exact mul_nonneg (by positivity) (hx i)

theorem energy_eq (N : ℕ) (x : ℕ → ℝ) : energy x (Icc 1 N) = E3 N x := by
  unfold energy u E3
  apply sum_congr rfl
  intro i _
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg i)]
  ring

end OldroydBConcentration
end
end

-- Spine/Cone.lean
section
/-! Interpolate lower bounds for the two geometric means on a planar cone. -/

namespace OldroydBConcentration

private lemma cone_geom_mean {s t x y X Y U W : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (hu2 : U ^ 2 ≤ x * X) (hw2 : W ^ 2 ≤ y * Y) :
    s * U + t * W ≤ Real.sqrt ((s * x + t * y) * (s * X + t * Y)) := by
  have cross : 2 * U * W ≤ x * Y + y * X := by
    have prod : U ^ 2 * W ^ 2 ≤ x * X * (y * Y) :=
      mul_le_mul hu2 hw2 (sq_nonneg W) (mul_nonneg hx hX)
    have diff := sq_nonneg (x * Y - y * X)
    apply (sq_le_sq₀ (by positivity : 0 ≤ 2 * U * W)
      (by positivity : 0 ≤ x * Y + y * X)).mp
    linear_combination 4 * prod + diff
  have hrad : 0 ≤ (s * x + t * y) * (s * X + t * Y) := by positivity
  apply (sq_le_sq₀ (by positivity : 0 ≤ s * U + t * W)
    (Real.sqrt_nonneg ((s * x + t * y) * (s * X + t * Y)))).mp
  rw [Real.sq_sqrt hrad]
  have l := mul_le_mul_of_nonneg_left hu2 (sq_nonneg s)
  have r := mul_le_mul_of_nonneg_left hw2 (sq_nonneg t)
  have m := mul_le_mul_of_nonneg_left cross (mul_nonneg hs ht)
  linear_combination l + m + r

private lemma cone_combine {s t a b d e q c U V W Z : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hleft : a^2+a*b+b^2 ≤ q*a*U + c*b*V)
    (hright : d^2+d*e+e^2 ≤ q*d*W+c*e*Z)
    (hmix : 2*a*d+a*e+b*d+2*b*e ≤ q*(a*W+d*U)+c*(b*Z+e*V)) :
    (s*a+t*d)^2 + (s*a+t*d)*(s*b+t*e) + (s*b+t*e)^2 ≤
      q*(s*a+t*d)*(s*U+t*W) + c*(s*b+t*e)*(s*V+t*Z) := by
  have l := mul_le_mul_of_nonneg_left hleft (sq_nonneg s)
  have r := mul_le_mul_of_nonneg_left hright (sq_nonneg t)
  have m := mul_le_mul_of_nonneg_left hmix (mul_nonneg hs ht)
  linear_combination l + m + r

/-- The two endpoint bounds and their mixed coefficient suffice throughout
the sector bounded by the rays through (a,b) and (d,e). -/
lemma cone_bound {i n a b d e q c U V W Z : ℝ}
    (hi : 0 ≤ i) (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W) (hz : 0 ≤ Z)
    (hdet : d*b > a*e) (hlo : a*n ≤ b*i) (hhi : e*i ≤ d*n)
    (hu2 : U^2 ≤ a*(a+b)) (hv2 : V^2 ≤ b*(a+b))
    (hw2 : W^2 ≤ d*(d+e)) (hz2 : Z^2 ≤ e*(d+e))
    (hleft : a^2+a*b+b^2 ≤ q*a*U + c*b*V)
    (hright : d^2+d*e+e^2 ≤ q*d*W+c*e*Z)
    (hmix : 2*a*d+a*e+b*d+2*b*e ≤ q*(a*W+d*U)+c*(b*Z+e*V)) :
    i^2+i*n+n^2 ≤ q*i*Real.sqrt (i*(i+n)) + c*n*Real.sqrt (n*(i+n)) := by
  let s := (d*n - e*i) / (d*b - a*e)
  let t := (b*i - a*n) / (d*b - a*e)
  have hpos : 0 < d*b - a*e := sub_pos.mpr hdet
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hhi) hpos.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hpos.le
  have hi' : s*a + t*d = i := by
    dsimp only [s, t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
    ring
  have hn' : s*b + t*e = n := by
    dsimp only [s, t]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
    ring
  have hsum : s*(a+b) + t*(d+e) = i+n := by
    linear_combination hi' + hn'
  have h₁ := cone_geom_mean hs ht ha hd (add_nonneg ha hb) (add_nonneg hd he)
    hu hw hu2 hw2
  have h₂ := cone_geom_mean hs ht hb he (add_nonneg ha hb) (add_nonneg hd he)
    hv hz hv2 hz2
  have h := cone_combine hs ht hleft hright hmix
  rw [hi', hsum] at h₁
  rw [hn', hsum] at h₂
  rw [hi', hn'] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hq hi))
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hc hn)))

end OldroydBConcentration
end

-- Spine/NatCone.lean
section
/-! Exact integer certificates for interpolation between two rays. -/

namespace OldroydBConcentration

/-- The two rays have unscaled coordinates. The two coefficients and
the four lower bounds for square roots are all in billionths. -/
def natCone (a b d e q c U V W Z : ℕ) : Bool :=
  decide (
    d*b > a*e ∧
    U^2 ≤ 1000000000^2 * (a*(a+b)) ∧
    V^2 ≤ 1000000000^2 * (b*(a+b)) ∧
    W^2 ≤ 1000000000^2 * (d*(d+e)) ∧
    Z^2 ≤ 1000000000^2 * (e*(d+e)) ∧
    1000000000^2 * (a^2+a*b+b^2) ≤ q*(a*U) + c*(b*V) ∧
    1000000000^2 * (d^2+d*e+e^2) ≤ q*(d*W) + c*(e*Z) ∧
    1000000000^2 * (2*a*d+a*e+b*d+2*b*e) ≤ q*(a*W+d*U) + c*(b*Z+e*V))

private lemma cone_unscale_square {s u X : ℝ} (hs : 0 < s) (h : u^2 ≤ s^2*X) :
    (u/s)^2 ≤ X := by
  rw [div_pow, div_le_iff₀ (pow_pos hs 2), mul_comm X]
  exact h

private lemma cone_unscale_linear {s q c X Y p : ℝ} (hs : 0 < s)
    (h : s^2*p ≤ q*X + c*Y) : p ≤ q/s*(X/s) + c/s*(Y/s) := by
  calc
    p ≤ (q*X + c*Y)/s^2 := by
      apply (le_div_iff₀ (pow_pos hs 2)).mpr
      rw [mul_comm p]
      exact h
    _ = q/s*(X/s) + c/s*(Y/s) := by
      simp only [div_mul_div_comm, add_div, sq]

/-- A successful integer check implies the real kernel bound on the entire cone. -/
theorem natCone_sound {a b d e q c U V W Z i n : ℕ}
    (ok : natCone a b d e q c U V W Z = true)
    (hlo : a*n ≤ b*i) (hhi : e*i ≤ d*n) :
    (i:ℝ)^2 + (i:ℝ)*n + (n:ℝ)^2 ≤
      ((q:ℝ)/1000000000) * i * Real.sqrt ((i:ℝ)*(i+n)) +
      ((c:ℝ)/1000000000) * n * Real.sqrt ((n:ℝ)*(i+n)) := by
  unfold natCone at ok
  obtain ⟨hdet, hu, hv, hw, hz, hl, hr, hm⟩ := of_decide_eq_true ok
  have hs : (0:ℝ) < 1000000000 := by norm_num
  try simp only [Nat.cast_add]
  refine cone_bound (i := (i:ℝ)) (n := (n:ℝ))
    (a := (a:ℝ)) (b := (b:ℝ)) (d := (d:ℝ)) (e := (e:ℝ))
    (q := (q:ℝ)/1000000000) (c := (c:ℝ)/1000000000)
    (U := (U:ℝ)/1000000000) (V := (V:ℝ)/1000000000)
    (W := (W:ℝ)/1000000000) (Z := (Z:ℝ)/1000000000)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hdet) (by exact_mod_cast hlo) (by exact_mod_cast hhi)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply cone_unscale_square hs
    exact_mod_cast hu
  · apply cone_unscale_square hs
    exact_mod_cast hv
  · apply cone_unscale_square hs
    exact_mod_cast hw
  · apply cone_unscale_square hs
    exact_mod_cast hz
  · have h : (1000000000:ℝ)^2 * ((a:ℝ)^2+(a:ℝ)*b+(b:ℝ)^2) ≤
        (q:ℝ)*((a:ℝ)*U) + (c:ℝ)*((b:ℝ)*V) := by exact_mod_cast hl
    simpa only [mul_assoc, mul_div_assoc] using cone_unscale_linear hs h
  · have h : (1000000000:ℝ)^2 * ((d:ℝ)^2+(d:ℝ)*e+(e:ℝ)^2) ≤
        (q:ℝ)*((d:ℝ)*W) + (c:ℝ)*((e:ℝ)*Z) := by exact_mod_cast hr
    simpa only [mul_assoc, mul_div_assoc] using cone_unscale_linear hs h
  · have h : (1000000000:ℝ)^2 * (2*(a:ℝ)*d+(a:ℝ)*e+(b:ℝ)*d+2*(b:ℝ)*e) ≤
        (q:ℝ)*((a:ℝ)*W+(d:ℝ)*U) + (c:ℝ)*((b:ℝ)*Z+(e:ℝ)*V) := by
      exact_mod_cast hm
    simpa only [add_div, mul_div_assoc] using cone_unscale_linear hs h

end OldroydBConcentration
end

-- Spine/Grid.lean
section
/-!
Right-closed cells for the ratio of a vertex index to its positive shift.
The allocation lemma keeps the pair estimate independent of the run partition.
-/

namespace OldroydBConcentration

open Finset

def grid (M n i : ℕ) : ℕ := (M * i - 1) / n

noncomputable def rate (M K : ℕ) (Q : ℕ → ℕ → ℕ) (n i : ℕ) : ℝ :=
  (Q (grid M n i % M) (min (grid M n i / M) K) : ℝ) / 1000000000

private theorem quotient_bounds {n : ℕ} (hn : 0 < n) (x : ℕ) :
    x / n * n ≤ x ∧ x < (x / n + 1) * n := by
  have hd := Nat.mod_add_div x n
  have hr := Nat.mod_lt x hn
  rw [Nat.mul_comm n (x / n)] at hd
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem quotient_unique {n x q : ℕ} (hn : 0 < n)
    (hl : q * n ≤ x) (hu : x < (q + 1) * n) : x / n = q := by
  obtain ⟨hlo, hhi⟩ := quotient_bounds hn x
  apply le_antisymm
  · by_contra ht
    have hh : q + 1 ≤ x / n := by omega
    exact (not_le_of_gt hu) ((Nat.mul_le_mul_right n hh).trans hlo)
  · by_contra ht
    have hh : x / n + 1 ≤ q := by omega
    exact (not_le_of_gt hhi) ((Nat.mul_le_mul_right n hh).trans hl)

private theorem quotient_step {n : ℕ} (hn : 0 < n) (x k : ℕ) :
    (x + k * n) / n = x / n + k := by
  obtain ⟨hl, hu⟩ := quotient_bounds hn x
  apply quotient_unique hn
  · rw [Nat.add_mul]
    omega
  · rw [show x / n + k + 1 = x / n + 1 + k by omega,
      Nat.add_mul (x / n + 1) k n]
    omega

private theorem remainder_step {n : ℕ} (hn : 0 < n) (x k : ℕ) :
    (x + k * n) % n = x % n := by
  have hl := Nat.mod_add_div (x + k * n) n
  have hr := Nat.mod_add_div x n
  rw [quotient_step hn x k, Nat.mul_add, Nat.mul_comm n k] at hl
  omega

/-- Subtraction of one assigns an exact cell boundary to the preceding cell. -/
theorem grid_spec {M n i : ℕ} (hm : 0 < M) (hn : 0 < n) (hi : 0 < i) :
    grid M n i * n < M * i ∧ M * i ≤ (grid M n i + 1) * n := by
  have hp := Nat.mul_pos hm hi
  obtain ⟨hl, hu⟩ := quotient_bounds hn (M * i - 1)
  unfold grid
  omega

theorem grid_step {M n i : ℕ} (hm : 0 < M) (hn : 0 < n) (hi : 0 < i) (k : ℕ) :
    grid M n (i + k * n) = grid M n i + k * M := by
  have hp := Nat.mul_pos hm hi
  have h : M * (i + k * n) - 1 = (M * i - 1) + k * M * n := by
    rw [Nat.mul_add, ← Nat.mul_assoc M k n, Nat.mul_comm M k]
    omega
  unfold grid
  rw [h, quotient_step hn]

/-- Every step preserves the fractional cell and advances the column by one,
up to the constant tail beginning at K. -/
theorem rate_step {M K n i : ℕ} {Q : ℕ → ℕ → ℕ}
    (hm : 0 < M) (hn : 0 < n) (hi : 0 < i) (k : ℕ) :
    rate M K Q n (i + k * n) =
      (Q (grid M n i % M) (min (grid M n i / M + k) K) : ℝ) / 1000000000 := by
  unfold rate
  rw [grid_step hm hn hi k, remainder_step hm, quotient_step hm]

/-- The two orders of an unordered pair contribute the two pieces of the
allocation. The diagonal is included in the same calculation. -/
theorem allocation_of_pair {p : ℕ → ℕ → ℝ}
    (h : ∀ i n : ℕ, 0 < n → n ≤ i →
      (i : ℝ)^2 + (i : ℝ)*n + (n : ℝ)^2 ≤
        p n i * i * Real.sqrt ((i : ℝ)*(i+n)) +
        p i n * n * Real.sqrt ((n : ℝ)*(i+n))) : Allocation p := by
  intro N x hx
  have pair (i n : ℕ) (hi : 0 < i) (hn : 0 < n) :
      (i : ℝ)^2 + (i : ℝ)*n + (n : ℝ)^2 ≤
        p n i * i * Real.sqrt ((i : ℝ)*((i : ℝ)+n)) +
        p i n * n * Real.sqrt ((n : ℝ)*((i : ℝ)+n)) := by
    rcases le_total n i with hni | hin
    · simpa only [Nat.cast_add] using h i n hn hni
    · have hrev : (n : ℝ)^2 + (n : ℝ)*i + (i : ℝ)^2 ≤
          p i n * n * Real.sqrt ((n : ℝ)*((n : ℝ)+i)) +
          p n i * i * Real.sqrt ((i : ℝ)*((n : ℝ)+i)) := by
        simpa only [Nat.cast_add] using h n i hi hin
      rw [add_comm (n : ℝ) (i : ℝ)] at hrev
      linarith only [hrev]
  let F : ℕ → ℕ → ℝ := fun n i => x n * (p n i * (u x i * u x (i + n)))
  calc
    C N x ≤ ∑ i ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (F i n + F n i) := by
      unfold C
      refine sum_le_sum fun i hi => sum_le_sum fun n hn => ?_
      have hk := pair i n (mem_Icc.mp hi).1 (mem_Icc.mp hn).1
      rw [Real.sqrt_mul (Nat.cast_nonneg i), Real.sqrt_mul (Nat.cast_nonneg n)] at hk
      have hm : 0 ≤ ((i : ℝ) + n) * x i * x n * x (i + n) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hx i)) (hx n)) (hx _)
      have hh := mul_le_mul_of_nonneg_right hk hm
      dsimp only [F, u]
      rw [Nat.add_comm n i, Nat.cast_add]
      linarith only [hh]
    _ = 2 * ∑ n ∈ Icc 1 N, x n * weight p x n (Icc 1 N) := by
      have swap : (∑ i ∈ Icc 1 N, ∑ n ∈ Icc 1 N, F n i) =
          ∑ i ∈ Icc 1 N, ∑ n ∈ Icc 1 N, F i n := sum_comm
      simp only [sum_add_distrib]
      rw [swap, ← two_mul]
      simp only [F, weight, mul_sum]

end OldroydBConcentration
end

-- Spine/CheckCells.lean
section
/-!
Right-closed ratio cells. A row is constant from K onwards.
At the boundary i = n, both grid indices are M-1. Beyond K the right
ray is horizontal, so the final check covers arbitrarily large ratios.
-/

namespace OldroydBConcentration

def cellQ (M K : ℕ) (Q : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  Q (j % M) (min (j / M) K)

def coneCheck (M K : ℕ) (Q : ℕ → ℕ → ℕ) (c U V : ℕ → ℕ) (j : ℕ) : Bool :=
  let d := if j = K*M then 1 else j+1
  let e := if j = K*M then 0 else M
  ((List.range M).all (fun r => decide (M*M ≤ j*r ∨ c j ≤ Q r 0))) &&
    natCone j M d e (cellQ M K Q j) (c j) (U j) (V j) (U (j+1)) (V (j+1))

/-- Small independent blocks keep kernel reduction local. -/
def chunk (f : ℕ → Bool) (a l : ℕ) : Bool :=
  (List.range l).all (fun k => f (a+k))

theorem chunk_spec {f : ℕ → Bool} {a l : ℕ} (h : chunk f a l = true)
    (j : ℕ) (ha : a ≤ j) (hl : j < a+l) : f j = true := by
  unfold chunk at h
  have hh : f (a + (j-a)) = true :=
    List.all_eq_true.mp h (j-a) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le ha] at hh

private theorem grid_reciprocal {M i n : ℕ} (hm : 0 < M) (hn : 0 < n) (hni : n ≤ i) :
    M-1 ≤ grid M n i ∧ grid M i n < M ∧ grid M n i * grid M i n < M*M := by
  have hi := hn.trans_le hni
  obtain ⟨hl,hu⟩ := grid_spec hm hn hi
  have hr := (grid_spec hm hi hn).1
  have hmn := Nat.mul_le_mul_left M hni
  have mid : M ≤ grid M n i + 1 := by
    by_contra! h
    exact (not_lt_of_ge (hmn.trans hu)) (Nat.mul_lt_mul_of_pos_right h hn)
  have hlo : grid M i n < M := by
    by_contra! h
    exact (not_le_of_gt hr) (hmn.trans (Nat.mul_le_mul_right i h))
  refine ⟨by omega, hlo, ?_⟩
  have ha := Nat.mul_le_mul_right (grid M i n * i) hl.le
  have hb := Nat.mul_lt_mul_of_pos_left hr (Nat.mul_pos hm hi)
  have hab := lt_of_le_of_lt ha hb
  by_contra! h
  have hx := Nat.mul_le_mul_right (n*i) h
  nlinarith only [hab,hx]

private theorem clip_eq {M K : ℕ} {Q : ℕ → ℕ → ℕ}
    (hm : 0 < M) (tail : ∀ r < M, Q r K = Q 0 K) (g : ℕ) :
    cellQ M K Q (min g (K*M)) = cellQ M K Q g := by
  rcases le_total g (K*M) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hk : K ≤ g / M := (Nat.le_div_iff_mul_le hm).mpr h
    have hk' : K ≤ (K*M) / M := (Nat.le_div_iff_mul_le hm).mpr le_rfl
    unfold cellQ
    rw [min_eq_right hk', min_eq_right hk, tail ((K*M) % M) (Nat.mod_lt _ hm),
      tail (g % M) (Nat.mod_lt _ hm)]

theorem allocation_of_cells {M K : ℕ} {Q : ℕ → ℕ → ℕ} {c U V : ℕ → ℕ}
    (hm : 0 < M) (hk : 0 < K) (tail : ∀ r < M, Q r K = Q 0 K)
    (checks : ∀ j, M-1 ≤ j → j ≤ K*M → coneCheck M K Q c U V j = true) :
    Allocation (rate M K Q) := by
  apply allocation_of_pair
  intro i n hn hni
  have hi := hn.trans_le hni
  let g := grid M n i
  let r := grid M i n
  let j := min g (K*M)
  have hKM : M ≤ K*M := by
    simpa using Nat.mul_le_mul_right M (show 1 ≤ K from hk)
  obtain ⟨hl,hr,hprod⟩ := grid_reciprocal hm hn hni
  have hj : M-1 ≤ j := le_min hl ((Nat.sub_le _ _).trans hKM)
  have htop : j ≤ K*M := min_le_right _ _
  have hgj : j ≤ g := min_le_left _ _
  have hlt : j*r < M*M := lt_of_le_of_lt (Nat.mul_le_mul_right r hgj) hprod
  have hv := checks j hj htop
  simp only [coneCheck, Bool.and_eq_true] at hv
  obtain ⟨hc, hcone⟩ := hv
  have hcr : c j ≤ Q r 0 := by
    have hc' : decide (M*M ≤ j*r ∨ c j ≤ Q r 0) = true :=
      List.all_eq_true.mp hc r (List.mem_range.mpr hr)
    exact (of_decide_eq_true hc').resolve_left (not_le_of_gt hlt)
  have hlo : j*n ≤ M*i := (Nat.mul_le_mul_right n hgj).trans (grid_spec hm hn hi).1.le
  have hhi : (if j = K*M then 0 else M)*i ≤ (if j = K*M then 1 else j+1)*n := by
    by_cases h : j = K*M
    · simp [h]
    · have heq : j = g := by
        rcases le_total g (K*M) with ht | ht
        · exact min_eq_left ht
        · exact (h (min_eq_right ht)).elim
      rw [if_neg h, if_neg h, heq]
      exact (grid_spec hm hn hi).2
  have h := natCone_sound hcone hlo hhi
  have hq : cellQ M K Q j = cellQ M K Q g := clip_eq hm tail g
  rw [hq] at h
  have hsmall : rate M K Q i n = (Q r 0 : ℝ) / 1000000000 := by
    change (Q (r % M) (min (r / M) K) : ℝ) / 1000000000 = _
    rw [Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, min_eq_left (Nat.zero_le K)]
  rw [hsmall]
  refine le_trans h (add_le_add le_rfl ?_)
  have hcast : (c j : ℝ) ≤ (Q r 0 : ℝ) := by exact_mod_cast hcr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcast (by norm_num))
      (Nat.cast_nonneg n)) (Real.sqrt_nonneg _)

end OldroydBConcentration
end

-- Spine/Paths.lean
section
/-!
The endpoint budget is retained during induction. This allows the same
estimate on a singleton, on a restriction of a global path, and on a path
with freshly initialized pivots.
-/

namespace OldroydBConcentration

open Finset

noncomputable section

/-- Local diagonal budgets on a path of m edges. A downward rounding of
the next pivot is permitted. The final pivot is never a denominator. -/
def PathCert (q : ℕ → ℝ) (α L : ℝ) (m : ℕ) : Prop :=
  ∃ b : ℕ → ℝ, b 0 ≤ L ∧ (∀ k < m, 0 < b k) ∧ 0 ≤ b m ∧
    (∀ k < m, (q k - α) ^ 2 ≤ b k * (L - b (k + 1)))

/-- The one-sided division recurrence implies the polynomial certificate. -/
theorem PathCert.of_recurrence {q b : ℕ → ℝ} {α L : ℝ} {m : ℕ}
    (hstart : b 0 ≤ L) (hp : ∀ k < m, 0 < b k) (hend : 0 ≤ b m)
    (hrec : ∀ k < m, b (k + 1) ≤ L - (q k - α) ^ 2 / b k) :
    PathCert q α L m := by
  refine ⟨b, hstart, hp, hend, ?_⟩
  intro k hk
  have hdiv : (q k - α) ^ 2 / b k ≤ L - b (k + 1) := by
    linarith only [hrec k hk]
  rw [mul_comm (b k)]
  exact (div_le_iff₀ (hp k hk)).mp hdiv

/-- A start-specific check through the largest admissible edge count
also covers every shorter run starting at the same vertex. -/
theorem PathCert.truncate {q : ℕ → ℝ} {α L : ℝ} {m M : ℕ}
    (hc : PathCert q α L M) (hm : m ≤ M) : PathCert q α L m := by
  obtain ⟨b, hb, hp, he, hw⟩ := hc
  refine ⟨b, hb, fun k hk => hp k (lt_of_lt_of_le hk hm), ?_,
    fun k hk => hw k (lt_of_lt_of_le hk hm)⟩
  rcases hm.eq_or_lt with h | h
  · exact h.symm ▸ he
  · exact (hp m h).le

/-- The two adjacent diagonal budgets dominate their edge by a square. -/
theorem pivot_young {b d w : ℝ} (hb : 0 < b) (hw : w ^ 2 ≤ b * d)
    (x y : ℝ) : 2 * w * x * y ≤ b * x ^ 2 + d * y ^ 2 := by
  apply (mul_le_mul_iff_right₀ hb).mp
  have h := mul_le_mul_of_nonneg_right hw (sq_nonneg y)
  linarith only [sq_nonneg (b * x - w * y), h]

/-- Every interior vertex receives a total budget equal to L. -/
theorem path_budget (v q b : ℕ → ℝ) (α L : ℝ) (m : ℕ)
    (hstart : b 0 ≤ L)
    (hp : ∀ k < m, 0 < b k)
    (hw : ∀ k < m, (q k - α) ^ 2 ≤ b k * (L - b (k + 1))) :
    2 * ((∑ k ∈ range m, q k * (v k * v (k + 1))) -
        α * ∑ k ∈ range m, v k * v (k + 1)) + b m * v m ^ 2 ≤
      L * ∑ k ∈ range (m + 1), v k ^ 2 := by
  induction m with
  | zero =>
    simpa using mul_le_mul_of_nonneg_right hstart (sq_nonneg (v 0))
  | succ m ih =>
    have hprev := ih (fun k hk => hp k (Nat.lt_succ_of_lt hk))
      (fun k hk => hw k (Nat.lt_succ_of_lt hk))
    have hed := pivot_young (hp m (Nat.lt_succ_self m))
      (hw m (Nat.lt_succ_self m)) (v m) (v (m + 1))
    simp only [sum_range_succ] at hprev ⊢
    linarith only [hprev, hed]

/-- Dropping the nonnegative last budget gives the weighted path estimate. -/
theorem path_bound (v q b : ℕ → ℝ) (α L : ℝ) (m : ℕ)
    (hstart : b 0 ≤ L)
    (hp : ∀ k < m, 0 < b k)
    (hend : 0 ≤ b m)
    (hw : ∀ k < m, (q k - α) ^ 2 ≤ b k * (L - b (k + 1))) :
    2 * ((∑ k ∈ range m, q k * (v k * v (k + 1))) -
        α * ∑ k ∈ range m, v k * v (k + 1)) ≤
      L * ∑ k ∈ range (m + 1), v k ^ 2 := by
  have h := path_budget v q b α L m hstart hp hw
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hend (sq_nonneg _))) h

/-- Sum over all vertices of the progression. The contribution leaving
its final vertex vanishes, so exactly m edges enter the estimate. -/
theorem progression_estimate (n a m : ℕ) (v q : ℕ → ℝ) {α L : ℝ}
    (hn : 0 < n) (hz : v (a + (m + 1) * n) = 0)
    (hc : PathCert (fun k => q (a + k * n)) α L m) :
    let J := (range (m + 1)).image (fun k => a + k * n)
    2 * ((∑ i ∈ J, q i * (v i * v (i + n))) - α * ∑ i ∈ J, v i * v (i + n)) ≤
      L * ∑ i ∈ J, v i ^ 2 := by
  obtain ⟨b, hb, hp, he, hw⟩ := hc
  have hstep (k : ℕ) : a + k * n + n = a + (k + 1) * n := by ring
  dsimp only
  rw [run_sum n a (m + 1) hn (fun i => q i * (v i * v (i + n))),
    run_sum n a (m + 1) hn (fun i => v i * v (i + n)),
    run_sum n a (m + 1) hn (fun i => v i ^ 2)]
  conv_lhs => simp only [hstep, sum_range_succ, hz, mul_zero, add_zero]
  exact path_bound (fun k => v (a + k * n)) (fun k => q (a + k * n))
    b α L m hb hp he hw

/-- Every finite segment of a positive residue class has a pivot sequence. -/
def FullCert (p : ℕ → ℕ → ℝ) (α ε : ℝ) : Prop :=
  ∀ n a m : ℕ, 0 < n → 0 < a →
    PathCert (fun k => p n (a + k * n)) α (2 * (1 - α + ε)) m

/-- Reinitialize the budgets for each short or low progression. -/
def ShortCert (p : ℕ → ℕ → ℝ) (D H : ℕ) (δ : ℝ) : Prop :=
  ∀ n a m : ℕ, 0 < n → 0 < a → (m + 1 < D ∨ a + m * n ≤ H * n) →
    PathCert (fun k => p n (a + k * n)) 0 (2 * (1 - δ)) m

/-- One pivot function on the positive indices suffices for every
restriction to a subpath. There is no need to restart it at each head. -/
theorem fullCert_of_global {p b : ℕ → ℕ → ℝ} {α ε : ℝ}
    (hb : ∀ n i, 0 < n → 0 < i → 0 < b n i ∧ b n i ≤ 2 * (1 - α + ε))
    (hw : ∀ n i, 0 < n → 0 < i →
      (p n i - α) ^ 2 ≤ b n i * (2 * (1 - α + ε) - b n (i + n))) :
    FullCert p α ε := by
  intro n a m hn ha
  have pos (k : ℕ) : 0 < a + k * n := by omega
  refine ⟨fun k => b n (a + k * n), ?_, fun k _ => (hb n _ hn (pos k)).1,
    (hb n _ hn (pos m)).1.le, ?_⟩
  · exact (hb n _ hn (pos 0)).2
  · intro k _
    simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hw n _ hn (pos k)

theorem full_of_cert {p : ℕ → ℕ → ℝ} {α ε : ℝ} (hc : FullCert p α ε) :
    FullBound p α ε := by
  intro N n x hn _ cut J hj
  obtain ⟨a, l, ha, hl, hJ, _, hz⟩ := run_spec N n x hn cut hj
  cases l with
  | zero => omega
  | succ m =>
    have hz' : x (a + (m + 1) * n) = 0 := hz
    have hv : u x (a + (m + 1) * n) = 0 := by
      unfold u
      rw [hz', mul_zero]
    have h : 2 * (weight p x n J - α * corr x n J) ≤
        2 * (1 - α + ε) * energy x J := by
      rw [hJ]
      exact progression_estimate n a m (u x) (p n) hn hv (hc n a m hn ha)
    linarith only [h]

theorem short_of_cert {p : ℕ → ℕ → ℝ} {D H : ℕ} {δ : ℝ} (hc : ShortCert p D H δ) :
    ShortBound p D H δ := by
  intro N n x hn _ cut J hj hshort
  obtain ⟨a, l, ha, hl, hJ, _, hz⟩ := run_spec N n x hn cut hj
  cases l with
  | zero => omega
  | succ m =>
    have hsmall : m + 1 < D ∨ a + m * n ≤ H * n := by
      rcases hshort with hcard | hall
      · left
        have hinj : Function.Injective (fun k : ℕ => a + k * n) := by
          intro i j he
          exact mul_right_cancel₀ hn.ne' (Nat.add_left_cancel he)
        rw [hJ, card_image_of_injective _ hinj, card_range] at hcard
        exact hcard
      · right
        apply hall
        rw [hJ]
        exact mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_succ_self m), rfl⟩
    have hz' : x (a + (m + 1) * n) = 0 := hz
    have hv : u x (a + (m + 1) * n) = 0 := by
      unfold u
      rw [hz', mul_zero]
    have h : 2 * (weight p x n J - 0 * corr x n J) ≤
        2 * (1 - δ) * energy x J := by
      rw [hJ]
      exact progression_estimate n a m (u x) (p n) hn hv (hc n a m hn ha hsmall)
    linarith only [h]

end

end OldroydBConcentration
end

-- Spine/Pivots.lean
section
/-!
Verification of one row at integer scale 10^9. The quotient proposes
a pivot. Its polynomial inequality is checked independently, so no
correctness assumption on the rounding algorithm enters the theorem.
-/

namespace OldroydBConcentration

private def nextPivot (w b L : ℕ) : ℕ :=
  L - (w ^ 2 + b - 1) / b

/-- Check m successive edges from k, with incoming pivot b. -/
private def checkPivots (q : ℕ → ℕ) (a L last : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, b => decide (0 < b ∧ b ≤ L ∧ last ≤ b)
  | m + 1, k, b =>
    let w := q k - a
    let c := nextPivot w b L
    decide (0 < b ∧ b ≤ L ∧ a ≤ q k ∧ w ^ 2 + b * c ≤ b * L) &&
      checkPivots q a L last m (k + 1) c

private def Budget (q : ℕ → ℕ) (a L start m : ℕ) (b : ℕ → ℕ) : Prop :=
  (∀ i ≤ m, 0 < b i ∧ b i ≤ L) ∧
  ∀ i < m, a ≤ q (start + i) ∧
    (q (start + i) - a) ^ 2 + b i * b (i + 1) ≤ b i * L

private def prependPivot (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 => f i

private theorem checkPivots_sound {q : ℕ → ℕ} {a L last m k b : ℕ}
    (h : checkPivots q a L last m k b = true) :
    ∃ f : ℕ → ℕ, f 0 = b ∧ last ≤ f m ∧ Budget q a L k m f := by
  induction m generalizing k b with
  | zero =>
    rw [checkPivots, decide_eq_true_eq] at h
    exact ⟨fun _ => b, rfl, h.2.2, fun _ _ => ⟨h.1, h.2.1⟩, fun i hi => by omega⟩
  | succ m ih =>
    rw [checkPivots] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hL, ha, hw⟩, ht⟩ := h
    obtain ⟨f, hf, he, hv, hs⟩ :=
      ih (k := k + 1) (b := nextPivot (q k - a) b L) ht
    refine ⟨prependPivot b f, rfl, he, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hp, hL⟩
      | succ i => exact hv i (by omega)
    · intro i hi
      cases i with
      | zero =>
        change a ≤ q k ∧ (q k - a) ^ 2 + b * f 0 ≤ b * L
        rw [hf]
        exact ⟨ha, hw⟩
      | succ i =>
        change a ≤ q (k + i.succ) ∧
          (q (k + i.succ) - a) ^ 2 + f i * f (i + 1) ≤ f i * L
        have hi' : k + i.succ = k + 1 + i := by omega
        rw [hi']
        exact hs i (by omega)

private theorem scaled_edge {w a b c L : ℕ} (ha : a ≤ w)
    (h : (w - a) ^ 2 + b * c ≤ b * L) :
    ((w : ℝ) / 1000000000 - (a : ℝ) / 1000000000) ^ 2 ≤
      ((b : ℝ) / 1000000000) * ((L : ℝ) / 1000000000 - (c : ℝ) / 1000000000) := by
  have ht : ((↑(w - a) : ℝ) ^ 2 + (b : ℝ) * c) ≤ (b : ℝ) * L := by
    exact_mod_cast h
  rw [Nat.cast_sub ha] at ht
  rw [← sub_div, ← sub_div, div_pow, div_mul_div_comm, pow_two (1000000000 : ℝ)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [ht]

private theorem budget_cert {q b : ℕ → ℕ} {a L start m : ℕ}
    (h : Budget q a L start m b) :
    PathCert (fun i => (q (start + i) : ℝ) / 1000000000)
      ((a : ℝ) / 1000000000) ((L : ℝ) / 1000000000) m := by
  refine ⟨fun i => (b i : ℝ) / 1000000000, ?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (h.1 0 (Nat.zero_le m)).2
  · intro i hi
    have hp : (0 : ℝ) < b i := by exact_mod_cast (h.1 i hi.le).1
    exact div_pos hp (by norm_num)
  · positivity
  · intro i hi
    exact scaled_edge (h.2 i hi).1 (h.2 i hi).2

/-- At the interface keep the verified terminal pivot. Every subsequent
pivot equals c, and the interface edge uses only c ≤ f K. -/
private theorem extendPivots {q f : ℕ → ℕ} {a c K : ℕ}
    (hc : 0 < c) (ht : ∀ i, K ≤ i → q i = a + c)
    (he : c ≤ f K) (h : Budget q a (2 * c) 0 K f) (start m : ℕ) :
    ∃ g, Budget q a (2 * c) start m g := by
  let b (i : ℕ) := if i ≤ K then f i else c
  have valid (i : ℕ) : 0 < b i ∧ b i ≤ 2 * c := by
    by_cases hi : i ≤ K
    · simpa only [b, if_pos hi] using h.1 i hi
    · simp only [b, if_neg hi]
      omega
  have edge (i : ℕ) : a ≤ q i ∧ (q i - a) ^ 2 + b i * b (i + 1) ≤ b i * (2 * c) := by
    by_cases hi : i + 1 ≤ K
    · have hle : i ≤ K := by omega
      simpa only [b, if_pos hi, if_pos hle, Nat.zero_add] using h.2 i (by omega)
    · have hi' : K ≤ i := by omega
      have low : c ≤ b i := by
        rcases hi'.eq_or_lt with hEq | hlt
        · subst i
          simpa only [b, if_pos (le_refl K)] using he
        · simp only [b, if_neg (not_le.mpr hlt), le_refl]
      have hnext : b (i + 1) = c := if_neg hi
      rw [ht i hi', hnext, Nat.add_sub_cancel_left, pow_two]
      refine ⟨by omega, ?_⟩
      calc
        c * c + b i * c ≤ b i * c + b i * c :=
          Nat.add_le_add (Nat.mul_le_mul_right c low) (le_refl _)
        _ = b i * (2 * c) := by ring
  refine ⟨fun i => b (start + i), fun i _ => valid (start + i), ?_⟩
  intro i _
  simpa only [Nat.add_assoc] using edge (start + i)

/-- The first pass checks the infinite path up to the constant tail.
The second pass checks only the longest required finite path at each
start. The arguments A, E and B are scaled α, ε and δ respectively. -/
def pivots (q : ℕ → ℕ) (K A E D H B : ℕ) : Bool :=
  let c := 1000000000 - A + E
  let L := 2 * (1000000000 - B)
  let r := fun k => q (min k K)
  decide (H ≤ K ∧ A ≤ 1000000000 ∧ B ≤ 1000000000 ∧
    q K = 1000000000 + E ∧ 0 < c) &&
    (checkPivots r A (2 * c) c K 0 (2 * c) &&
      (List.range (K + 1)).all (fun s =>
        checkPivots r 0 L 0 (max (D - 2) (H - 1 - s)) s L))

set_option maxHeartbeats 1500000 in
theorem pivots_sound {q : ℕ → ℕ} {K A E D H B : ℕ}
    (h : pivots q K A E D H B = true) (start m : ℕ) :
    PathCert (fun d => (q (min (start + d) K) : ℝ) / 1000000000)
      ((A : ℝ) / 1000000000) (2 * (1 - (A : ℝ) / 1000000000 + (E : ℝ) / 1000000000)) m ∧
    ((m + 1 < D ∨ start + m < H) →
      PathCert (fun d => (q (min (start + d) K) : ℝ) / 1000000000)
        0 (2 * (1 - (B : ℝ) / 1000000000)) m) := by
  simp only [pivots, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hA, hB, hq, hc⟩, hfull, hshort⟩ := h
  let r (i : ℕ) := q (min i K)
  let c := 1000000000 - A + E
  constructor
  · have ht (i : ℕ) (hi : K ≤ i) : r i = A + c := by
      unfold r c
      rw [min_eq_right hi, hq]
      omega
    obtain ⟨f, _, he, hf⟩ := checkPivots_sound hfull
    obtain ⟨g, hg⟩ := extendPivots hc ht he hf start m
    have hs : ((↑(2 * c) : ℝ) / 1000000000) =
        2 * (1 - (A : ℝ) / 1000000000 + (E : ℝ) / 1000000000) := by
      unfold c
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hA]
      norm_num; ring
    have hpath := budget_cert (q := r) (b := g) (start := start)
      (m := m) (a := A) (L := 2*c) hg
    rw [hs] at hpath
    exact hpath
  · intro hlen
    let s := min start K
    have hs : s ∈ List.range (K + 1) := List.mem_range.mpr (by unfold s; omega)
    have hcheck := (List.all_eq_true.mp hshort) s hs
    obtain ⟨f, _, _, hf⟩ := checkPivots_sound hcheck
    have hm : m ≤ max (D - 2) (H - 1 - s) := by
      unfold s
      omega
    have hcert := (budget_cert (q := r) (a := 0) (L := 2 * (1000000000 - B))
      (b := f) (start := s) hf).truncate hm
    have hrow : (fun d => (r (s + d) : ℝ) / 1000000000) =
        (fun d => (q (min (start + d) K) : ℝ) / 1000000000) := by
      funext d
      have he : min (s + d) K = min (start + d) K := by unfold s; omega
      unfold r
      rw [he]
    have hscale : ((↑(2 * (1000000000 - B)) : ℝ) / 1000000000) =
        2 * (1 - (B : ℝ) / 1000000000) := by
      rw [Nat.cast_mul, Nat.cast_sub hB]
      norm_num; ring
    rw [hrow, hscale] at hcert
    simpa only [Nat.cast_zero, zero_div] using hcert

end OldroydBConcentration
end

-- Spine/CheckPaths.lean
section
/-!
Each arithmetic progression uses a single residue row of the finite grid.
The initial column is the quotient of the initial cell index by M.
-/

namespace OldroydBConcentration

/-- If the last vertex is at most H times the step, its column is strictly
below H. Exact multiples of the step belong to the preceding column. -/
theorem last_column_lt {M n a m H : ℕ} (hm : 0 < M) (hn : 0 < n) (ha : 0 < a)
    (h : a + m * n ≤ H * n) : grid M n a / M + m < H := by
  have hd : M * (grid M n a / M) ≤ grid M n a := by
    have hr := Nat.mod_add_div (grid M n a) M
    omega
  have hcell : M * (grid M n a / M + m) ≤ grid M n (a + m * n) := by
    rw [grid_step hm hn ha m, Nat.mul_add, Nat.mul_comm M m]
    exact Nat.add_le_add hd (le_refl _)
  have hfirst := (grid_spec hm hn (show 0 < a + m * n by omega)).1
  by_contra ht
  have hcol : H ≤ grid M n a / M + m := le_of_not_gt ht
  have hmul := Nat.mul_le_mul_right n ((Nat.mul_le_mul_left M hcol).trans hcell)
  rw [Nat.mul_assoc M H n] at hmul
  exact (not_le_of_gt hfirst) ((Nat.mul_le_mul_left M h).trans hmul)

/-- A finite family of successful pivot checks bounds every maximal run.
The two conclusions share the identical rate table. -/
theorem paths_of_checks {M K A E D H B : ℕ} {Q : ℕ → ℕ → ℕ} (hm : 0 < M)
    (checks : ∀ r < M, pivots (Q r) K A E D H B = true) :
    FullBound (rate M K Q) ((A : ℝ) / 1000000000) ((E : ℝ) / 1000000000) ∧
    ShortBound (rate M K Q) D H ((B : ℝ) / 1000000000) := by
  have hrow (n a : ℕ) (hn : 0 < n) (ha : 0 < a) :
      (fun k => rate M K Q n (a + k * n)) =
      (fun k => (Q (grid M n a % M) (min (grid M n a / M + k) K) : ℝ) /
        1000000000) := by
    funext k
    exact rate_step hm hn ha k
  constructor
  · apply full_of_cert
    intro n a m hn ha
    rw [hrow n a hn ha]
    exact (pivots_sound (checks (grid M n a % M) (Nat.mod_lt _ hm))
      (grid M n a / M) m).1
  · apply short_of_cert
    intro n a m hn ha hsmall
    rw [hrow n a hn ha]
    apply (pivots_sound (checks (grid M n a % M) (Nat.mod_lt _ hm))
      (grid M n a / M) m).2
    rcases hsmall with hlen | hend
    · exact Or.inl hlen
    · exact Or.inr (last_column_lt hm hn ha hend)

end OldroydBConcentration
end

-- Spine/RowP.lean
section
/-!
Certificate P. Integers are packed least-significant field first.
Q contains one row per residue class, in 10-digit fields.
U and V contain the lower square-root witnesses in 13-digit fields.
All witnesses are checked in Lean with kernel reduction.
-/

namespace OldroydBConcentration.RowP

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def rates : ℕ → ℕ
  | 0 => 1003170303100319344110032169181003240740100326491410032894481003314349100333962510033652841003391334100341778410034446401003471914100349961210035277441003556319100358534710036148371003644798100367524110037061761003737612100376956010038020301003835033100386857910039026791003937344100397258510040084111004044834100408186310041195101004157784100419669510042362521004276463100431733710043588801004401099100444399910044875841004531855100457681210046224531004668773100471576410047634141004811707100486062110049101291004960197100501078310050618351005113289100516507010052170871005269229100532136710053733441005424976100547604110055262771005575371100562295310056685791005711719100575174210057878871005819242100584470710058629481005872349100587133310058574821005827585100577797710057040841005600155100545889410052709691005024320100491628310045200151004003810100333034010024477151001282275099972686709976210950994716530099113748709852679320976333636096296503309396975080893953748078833584304252985471939570000
  | 1 => 1003169028100319214710032156051003239407100326356110032880751003312956100333821110033638481003389877100341630410034431381003470387100349806210035261701003554720100358372310036131861003643121100367353710037044441003735852100376777110038002121003833185100386670110039007701003935404100397061210040064051004042794100407979010041174021004155641100419451610042340371004274212100431504810043565541004398736100444159810044851441004529377100457429610046198991004666182100471313610047607501004809007100485788810049073641004957402100500796010050589871005110421100516218610052141931005266331100531847310053704641005422120100547322310055235121005572680100562035610056661041005709398100574961210057859951005817643100584346810058621511005872090100587169410058586421005829725100578132310057089181005606833100546786910052828241005039811100493536810045448851004036214100337268210025033661001356070099982592409977562180994904732099140139709856596150976942937096395992609414852650897684042079829757904721803551924560000
  | 2 => 1003167753100319085410032142931003238075100326221010032867041003311564100333679810033624141003388420100341482510034416361003468862100349651310035245971003553122100358209910036115371003641446100367183510037027141003734094100376598410037983961003831339100386482510038988631003933464100396864010040044011004040757100407771910041152961004153500100419234010042318241004271962100431276210043542311004396375100443919910044827071004526902100457178310046173481004663593100471051010047580881004806310100485515610049046001004954608100500513810050561411005107554100515930310052112991005263433100531557910053675831005419263100547040210055207451005569984100561775410056636221005707067100574747110057840891005816027100584220710058613261005871799100587201510058597541005831806100578459510057136611005613397100547670310052945011005055077100495417310045693941004068144100341439410025581681001428697099992333809978889640995089382099165987009860423770977536570096492507509432084600901241685080760226405051907111912550000
  | 3 => 1003166479100318956210032129811003236745100326086010032853331003310173100333538610033609811003386965100341334710034401361003467339100349496610035230251003551526100358047710036098901003639772100367013410037009861003732337100376419910037965811003829495100386295010038969571003931527100396667110040023991004038721100407564910041131931004151361100419016510042296141004269715100431047810043519091004394016100443680210044802721004524428100456927110046147991004661006100470788610047554271004803614100485242710049018381004951815100500231810050532961005104688100515642110052084061005260535100531268410053647001005416403100546758010055179741005567283100561514610056611321005704727100574531810057821681005814393100584092510058604741005871475100587229710058608171005833827100578779510057183131005619850100548539610053060031005070121100497270210045935451004099607100345548610026121341001500176100001913909980193830995270562099191304509864164750978115051096586162909448701480904637260081630768105344896031900890000
  | 4 => 1003165207100318827110032116711003235416100325951110032839641003308783100333397510033595491003385511100341187110034386371003465817100349342010035214541003549931100357885710036082431003638099100366843410036992581003730582100376241510037947691003827652100386107710038950531003929592100396470310040003981004036688100407358210041110901004149224100418799310042274051004267470100430819610043495901004391659100443440710044778391004521957100456676210046122521004658421100470526410047527691004800921100484969910048990781004949025100499950010050504531005101824100515354010052055131005257638100530978910053618171005413543100546475510055152001005564578100561253210056586341005702378100574315410057802341005812741100583962110058595971005871119100587254010058618331005835790100579092210057228771005626192100549395210053173301005084945100499095910046173451004130609100349596910026652781001570529100011335809981475250995448353099216105709867821550978678875096677068609464732040907880539082446527805627175281888750000
  | 5 => 1003163935100318698110032103621003234087100325816310032825961003307395100333256610033581181003384058100341039610034371391003464296100349187510035198851003548337100357723810036065991003636428100366673610036975331003728829100376063310037929571003825811100385920610038931511003927658100396273710039984001004034656100407151610041089901004147089100418582210042251981004265227100430591610043472731004389304100443201410044754081004519488100456425510046097061004655839100470264410047501131004798229100484697310048963191004946236100499668210050476101005098960100515065910052026201005254740100530689310053589331005410680100546192710055124221005561868100560991210056561301005700019100574097810057782851005811072100583829610058586931005870731100587274510058628011005837695100579397810057273521005632424100550237210053284871005099552100500894710046407971004161159100353585110027176151001639774100020602809982734350995622830099240403509871396550979228515096765329009480203370910980559082853816705930654421875220000
  | 6 => 1003162664100318569110032090541003232760100325681610032812291003306007100333115710033566881003382607100340892210034356421003462776100349033110035183181003546744100357562010036049551003634758100366504010036958091003727077100375885310037911481003823972100385733610038912501003925726100396077310039964031004032626100406945210041068921004144956100418365310042229941004262986100430363810043449571004386951100442962310044729791004517021100456175010046071631004653258100470002710047474591004795539100484424910048935621004943448100499386710050447691005096097100514777910051997281005251842100530399710053560471005407817100545909710055096411005559155100560728610056536181005697652100573879110057763221005809386100583695010058577641005870311100587291110058637231005839543100579696410057317411005638549100551065610053394751005113945100502667010046639081004191262100357514310027691581001707933100029717609983971620995794070099264210709874892070979764426096851043609495140970913945686083585738406136880171864760000
  | 7 => 1003161395100318440310032077481003231434100325547010032798631003304621100332975010033552601003381157100340745010034341471003461257100348878910035167521003545154100357400410036033131003633090100366334510036940871003725326100375707410037893401003822134100385546810038893521003923796100395881110039944081004030598100406739010041047961004142825100418148710042207911004260747100430136210043426441004384600100442723510044705531004514557100455924710046046231004650680100469741110047448061004792851100484152710048908071004940662100499105210050419301005093236100514490010051968371005248945100530110110053531611005404951100545626510055068581005556437100560465510056511001005695276100573659310057743451005807683100583558310058568091005869861100587304010058645991005841334100579988010057360431005644567100551880810053502951005128127100504413210046866821004220925100361385310028199211001775024100038683309985187490995962145099287539409878310300980287046096934307109509568910916783674084274575606322791351854690000
  | 8 => 1003160126100318311610032064421003230109100325412610032784991003303236100332834410033538321003379708100340597810034326531003459740100348724810035151871003543564100357238910036016731003631423100366165110036923661003723578100375529710037875341003820298100385360210038874551003921867100395685110039924151004028571100406533010041027011004140696100417932210042185911004258510100429908810043403331004382251100442484810044681281004512094100455674610046020841004648103100469479710047421561004790165100483880610048880541004937878100498824010050390911005090375100514202210051939461005246047100529820510053502741005402084100545343110055040711005553715100560201910056485741005692890100573438410057723551005805963100583419610058558291005869380100587313210058654291005843069100580272710057402611005650480100552682910053609511005142101100506133710047091241004250156100365199110028699161001841066100047502609986382410996127126099310401409881653410980796796097015210109523509920919501723084923705806552949961841920000
  | 9 => 1003158859100318183010032051371003228785100325278210032771351003301852100332694010033524061003378260100340450810034311611003458224100348570910035136231003541976100357077610036000341003629758100365995910036906471003721830100375352110037857291003818464100385173710038855591003919941100395489210039904241004026547100406327210041006091004138568100417715910042163921004256275100429681710043380241004379905100442246410044657061004509633100455424810045995471004645529100469218510047395081004787481100483608810048853031004935096100498542910050362541005087516100513914410051910561005243150100529530810053473871005399216100545059410055012801005550988100559937710056460411005690497100573216410057703521005804227100583278810058548241005868868100587318710058662141005844749100580550610057443941005656289100553471910053714451005155870100507828710047312381004278959100368956710029191571001906079100056178309987556810996289083099332808409884923450981294077097093838909524499900922106522085536175606718304071831920000
  | 10 => 1003157592100318054610032038331003227462100325144010032757731003300469100332553610033509811003376813100340304010034296691003456710100348417110035120611003540389100356916410035983961003628094100365826910036889291003720085100375174710037839261003816631100384987510038836661003918016100395293510039884341004024525100406121610040985191004136443100417499910042141961004254042100429454710043357171004377560100442008210044632861004507175100455175110045970131004642956100468957610047368611004784799100483337110048825531004932315100498261910050334191005084658100513626810051881661005240253100529241110053444981005396347100544775610054984871005548258100559673010056435021005688094100572993410057683351005802474100583136010058537951005868326100587320910058669541005846375100580821810057484451005661995100554248210053817771005169435100509498710047530301004307343100372658810029676551001970079100064713209988711110996448083099354771409888122430981779279097170275709537755140924604295086114740106911554461819850000
  | 11 => 1003156327100317926210032025311003226140100325009810032744121003299087100332413310033495581003375368100340157210034281791003455197100348263410035105001003538804100356755410035967601003626432100365658010036872121003718341100374997510037821241003814800100384801310038817741003916093100395098010039864471004022504100405916110040964301004134320100417284010042120011004251811100429227910043334131004375218100441770210044608671004504719100454925610045944801004640386100468696810047342171004782119100483065710048798051004929536100497981110050305841005081801100513339210051852771005237356100528951410053416091005393476100544491510054956911005545524100559407810056409561005685683100572769310057663051005800706100582991210058527411005867755100587320910058676511005847946100581086410057524131005667599100555011810053919511005182801100511143910047745041004335313100376306310030154231002033086100073109909989845710996604190099376301209891252270982252774097244599309550577660925073797086430648507088431901808840000
  | 12 => 1003155062100317797910032012291003224820100324875810032730511003297707100332273210033481351003373924100340010610034266901003453685100348109910035089411003537219100356594510035951251003624771100365489210036854981003716598100374820410037803251003812971100384615410038798841003914171100394902710039844611004020485100405710910040943431004132198100417068310042098081004249582100429001410043311101004372878100441532310044584511004502264100454676410045919501004637818100468436310047315751004779441100482794410048770591004926758100497700410050277511005078945100513051710051823881005234460100528661610053387191005390603100544207210054928921005542785100559142010056384031005683264100572544110057642621005798921100582844510058516631005867154100587318710058683041005849464100581344410057563011005673103100555762910054019691005195969100512764810047956641004362875100379900110030624731002095116100081371009990961010996757468099397408409894314860982714920097316884909562985870927417493086955704507202071841800310000
  | 13 => 1003153799100317669710031999281003223500100324741910032716921003296327100332133210033467141003372481100339864110034252031003452174100347956510035073821003535637100356433710035934921003623112100365320610036837851003714857100374643410037785261003811143100384429610038779951003912251100394707510039824771004018468100405505810040922591004130079100416852910042076181004247355100428775010043288091004370540100441294810044560371004499812100454427410045894211004635252100468175910047289351004776765100482523310048743151004923982100497419910050249201005076090100512764410051795001005231563100528371910053358291005387730100543922810054900911005540043100558875810056358441005680837100572317910057622071005797120100582695910058505621005866524100587313410058689131005850929100581595810057601081005678508100556501710054118321005208942100514361610048165151004390035100383441110031088171002156186100089499009992057410996907981099418103209897311980983166064097387204209574997200929668832087453330307353757821789170000
  | 14 => 1003152536100317541610031986291003222182100324608110032703341003294949100331993310033452941003371039100339717710034237161003450665100347803210035058261003534056100356273110035918601003621454100365152210036820731003713118100374466710037767301003809317100384244010038761091003910334100394512510039804951004016453100405301010040901761004127961100416637610042054291004245131100428548810043265101004368204100441057410044536261004497362100454178610045868951004632688100467915810047262971004774091100482252410048715731004921208100497139610050220901005073237100512477110051766131005228667100528082110053329381005384855100543638110054872861005537297100558609010056332781005678401100572090710057601381005795304100582545310058494371005865865100587304610058694801005852342100581840910057638371005683814100557228210054215421005221722100515934710048370611004416800100386930010031544661002216314100097496409993135270997055786099438395309900245400983606536097455626009586628200931832606087925429907493713881778270000
  | 15 => 1003151275100317413610031973311003220864100324474410032689781003293572100331853510033438751003369598100339571510034222311003449157100347650010035042701003532476100356112610035902301003619798100364983910036803631003711380100374290110037749351003807493100384058610038742241003908417100394317710039785151004014440100405096310040880951004125845100416422510042032431004242908100428322910043242141004365870100440820210044512161004494915100453930010045843711004630126100467655910047236601004771419100481981710048688321004918436100496859410050192611005070384100512189910051737261005225772100527792310053300461005381979100543353210054844791005534547100558341810056307061005675957100571862510057580581005793472100582392810058482881005865178100587292310058700051005853703100582079610057674871005689024100557942710054311011005234313100517484410048573071004443174100390367710031994321002275514100105365609994194970997200944099458294509903116780984036656097522215909597894510933913296088373742207576655811770590000
  | 16 => 1003150014100317285810031960331003219548100324340810032676221003292196100331713910033424571003368159100339425310034207471003447650100347497010035027161003530897100355952210035886011003618143100364815710036786541003709644100374113610037731421003805670100383873310038723401003906503100394123110039765361004012428100404891810040860161004123732100416207610042010581004240687100428097210043219191004363538100440583210044488081004492469100453681610045818491004627566100467396110047210261004768749100481711210048660931004915665100496579310050164341005067533100511902810051708401005222876100527502510053271531005379102100543068210054816691005531794100558074010056281281005673506100571633310057559641005791626100582238410058471171005864462100587276510058704891005855013100582312110057710601005694138100558645410054405121005246716100519011110048772561004469164100393754910032437261002333805100113109009995236870997343511099477810009905927780984456734097587037009608811020935915096088799858107698604721760040000
  | 17 => 1003148755100317158010031947371003218232100324207310032662671003290821100331574310033410401003366721100339279310034192651003446145100347344110035011631003529320100355792010035869731003616489100364647710036769471003707909100373937310037713501003803849100383688210038704591003904590100393928710039745601004010419100404687510040839391004121620100415992910041988761004238468100427871610043196271004361208100440346510044464031004490025100453433410045793291004625009100467136610047183941004766080100481440810048633561004912896100496299510050136081005064683100511615810051679551005219981100527212710053242611005376224100542783010054788561005529037100557805810056255441005671046100571403110057538591005789764100582082210058459231005863719100587257410058709311005856272100582538310057745561005699158100559336210054497751005258934100520514910048969131004494776100397092410032873581002391200100120728909996261320997483544099496950809908679960984867064097650149309619391820937841939089205235407811874901749630000
  | _ => 0

def Q (r k : ℕ) : ℕ :=
  if k < 100 then rates r / 10000000000^k % 10000000000 else 1004620000

private def packU : ℕ → ℕ
  | 0 => 47148700936004613025037800451109742740044090815370004306971093400420475920830041024382993004000000000000389743505390037947331922003691882988300358887168890034856850115003382306905000327871926210031749015732003070830506500296647939480028618176042002756809750400265141471670025455844122002439262183500233238075790022248595461002116601048800200748598990018973665961001786057109900167332005300015588457268001442220510100132287565550012000000000001072380529400093808315190007937253933000632455532000043588989430000000000000
  | 1 => 87538562930008653323061100855277732660084522186436008351646544200825106053780081504601097008049844718900794921379760078485667481007747902942000764722171770075465223778007445804187500734506637130072443081105007143528539800704272674460069419017567006841052550500674017803910066392770690006538348415300643739077570063364027649006235382907200613432962920060332412515005932115979900583095189480057297469403005628498911700552720544210054258639865005324471804700522302594280051215232109005019960159200491833305090048166378315
  | 2 => 127683201714012668070097601256781603930124675579004012367295581401226702898010121667579905012066482503101196620240510118659175793011765627905001166533325710115650335062011464728518301136441815490112641022722011163780721601106345334870109631199938010862780491201076243466870106620823482010561723344201046135746440103609845092010260604270701016021653310100598210719009959417653600985900603500097585859631009658157174100955771939320094572723340009356815697600925634917230091558724324009055385138100895488693390088543774484
  | 3 => 167758755360016675730868501657558445420164754362612016375286257001627513440800161749806800016074825037901597466744560158745078663015774346262201567418259430155740168229015473848907101537367880500152735064736015173331868701507315494510149729756561014872793954001477260978970146724231127014572233871301447204201210143718474804014271650219901417145017270140712472794013971041478701387083270750137706209010013670405992501357018791320134699665923013369741957101326951393230131692824405013069047402101296880873480128685663537
  | 4 => 207805197240020680425527502058033041520204802343736020380137389102028003944760201799405350020079840636801997973973800198796378236019779534878201967943088600195793258310019479219696801937911246670192790041236019178894650101907878402830189786722401018878559267001877844509000186783296897018578213046401847809513990183779759494018277855454001817773363210180776104615017977485919801787735998400177772326305017677103835101757697357330174768418199017376708549001727657373430171764373488017076299364901697615975410168760184877
  | 5 => 247836639744024683597792802458353107260244834638072024383395989802428332761380241832586720024083189157502398311906320238830483816023782977105402368290522710235828327390023482759633302338268590210232826115373023182536530702308246087400229823845586022882307575902278222991710226821515734022582072535502248199279420223819123401022281831163502218174925470220816666037021981583200402188149903450217814140955021681328372502158124185490214811545313021381066390602128097742110211808876112021080796948802098070542180208806130178
  | 6 => 287859340650028685885030702858583565330284857859291028385735854402828568542560281856346389028085583490402798553197630278854800926027785427835402768537520060275853221840027485268781602738521498910272851608021027185106216402708505122750269849958310026884940022202678488379660266848271495026584770076102648471257150263846546310026284596249502618453742190260844781431025984418407902588435821100257842975471025684236410602558417479610254841126979025384050110202528398702730251839234433025083859352102498379474770248837296239
  | 7 => 327876501140032687612332503258757431900324875360715032387497587803228745886560321874199028032087380697003198734124610318873015477031787261599503168722139910315871809441031487140232103138709926060312870580272031187016529303108697476430309869327297030886890422903078684784120306868049819030586761842303048671841960303866747111030286630713803018658642500300865418418029986496961102988645178000297864062954029686360504402958631440370294862679903029386221260902928617421240291861268413029086079144402898603111840288859827598
  | 8 => 367889929190036688962918003658893275290364889024225036388871925303628884126000361888104253036088779419603598874824160358887168898035788685362803568865365910355886217771035488589715503538855747270352885250471035188492437103508845964130349884266579034888393485503478836012230346883265667034588292817003448825887160343882247288034288190386703418815584380340881210981033988086147903388805099140337880156268033687980052203358794426570334879082655033387872049503328783561600331877989628033087762088103298772498970328876876657
  | 9 => 407900723215040690047923204059002340470404899987651040389974003404028994911880401899241104040089898977103998987371820398898483326039789822819403968979717760395897714062039489745504303938971947090392896933049039189667005403908964057130389896140016038889587295303878956045120386895334683038589506345603848947908190383894516762038289424127203818939643400380893685954037989340610203788931247720377892841953037689255763403758922718010374891984443037389169554803728914051030371891113096037089081951403698905243440368890227574
  | 10 => 447909589091044690938678804459091835780444908979455044390877441204429085684420441908361541044090815370004399079449150438907735179043790752448404369073128250435907100194043490688658604339066719920432906456408043190623982504309060222360429905803636042890558401504279053633690426905141688042590491896604249046951960423904470370042290424448004219040175200420903789481041990356035604189033301370417903098815041690286638404159026328360414902398161041390216235204129019254010411901687299041090144803804099012076090408900966005
  | 11 => 487917001138048691683068004859166595200484916487655048391631507904829161417880481915967778048091579304404799156175820478915441388047791526445504769150867810475914908360047491472918804739145492590472914368570047191418711404709140048880469913821886046891363810404679134535360466913268177046591308202204649128950670463912707306046291251873304619123293440460912139132045991194809404589117562230457911563514045691136996104559111755590454910980302045391078418504529105872020451910389347045091019061404499099909980448909790492
  | 12 => 527923289882052692314430005259229981660524922851474052392270422205229225564070521922408026052092225907505199221095510518921959450051792180877005169216575070515921505657051492135321805139212001850512921046555051192089232605109207374920509920582051050892042599905079202693330506920112049050591995414205049197956110503919636450050291947665605019193162250500919155153049991899343704989188310730497918668057049691850438404959183400520494918175055049391800939004929178430520491917676039049091750834504899173399660488917170899
  | 13 => 567928692707056692856692805659284407060564928314036056392818691705629280593460561927931322056092780284005599276739000558927544499055792741463305569272843010555927153501055492702222905539268904820552926758260055192662555805509264923740549926358706054892622455105479260899060546925954769054592581913605449256830060543925546375054292540924105419252716010540925133451053992499479005389248556150537924715922053692457570805359244349710534924293708053392415191605329240095920531923866732053092372333505299235793960528923434912
  | 14 => 607933384508060693327475106059331646310604933054147060393294329706029328320790601932720492060093260853405999324962020598932383495059793227041105969321569490595932043105059493192887905939318142680592931699270059193158388405909314681070589931351938058893123537405879311184140586931001055058593088329505849307651330583930646566058293052759305819304082100580930288416057993016820905789300475870577929926548057692980508805759296832070574929560902057392943817105729293150110571929191421057092906739805699289429390568928818043
  | 15 => 647937496985064693740037106459373034590644937206245064393710873006429370109110641936912788064093681435806399367156210638936616574063793651721706369364175480635936317566063493621726906339361166550632936015723063193591447206309358129000629935711005062893560878606279355062420626935403371062593530017006249351966400623935092778062293498858206219348840510620934779183061993467397706189345684310617934462544061693435631306159342497370614934142815061393403554406129339279230611933819951061093371162506099336029430608933493905
  | 16 => 687941131202068694104550506859409595580684940873360068394078691006829407002070681940613250068094052603706799404385670678940350840067794026285506769401746090675940086102067493999733306739399083000672939819003067193972944006709396396100669939549511066893945914406679393685050666939277595066593918641206649390949550663939003222066293891121206619388189250660938726358065993863351006589385403810657938446969065693835327206559382592890654938165020065393807046206529379756140651937880476065093778504506499376893210648937593301
  | 17 => 727944366006072694428947407259442127320724944135778072394405861207229439812320721943903637072094382582807199437478020718943669559071794359109807169435124190715943433519071494335439907139432750570712943195493071194311570507109430356920709942955454070894287499007079427942990706942713379070594263223007049425508500703942469240070294238739707019423053210700942223011069994214046506989420576840697941974665069694189140806959418079120694941724175069394164019706929415559770691941471513069094138680406899413018510688941216650
  | 18 => 767947263814076694719505307659471261120764947056991076394698768907629469182050761946848539076094677869007599467086570758946638440075794656803707569464974480755946426673075494635571007539462845580752946213218075194614168807509460699670749945998055074894592595107479458536550746945781164074594570848007449456356000743945562524074294548925207419454157820740945342113073994526824607389451941780737945119910073694504544007359449707680734944895893073394482081407329447455290731944670040073094459434307299445184390728944442327
  | 19 => 807949874682080694981256508059497502940804949687868080394962528708029495625500801949499656080094943660607999493733980798949310031079794924650607969491828210795949118976079494905497107939489908040792948926476079194886198507909487973310789948732513078894866753107879486023840786948537072078594847159307849484059470783948340134078294827415307819482080030780948141684077994807519407789480085340777947941703077694787469907759478075230774947740173077394767264907729476049510771947537077077094746902707699474008000768947332396
  | 20 => 847952239221084695218282908459521263050844952069646084395201285308429519559260841951898863084095184166508399517843300838951726859083795166925008369516115040835951553620083495149559708339514374350832951379133083195132069108309512621080829951203384082895114451908279510855110826951026361082595096706708249509076300823950848048082295078832208219507284500820950668432081995060826808189505479570817950487499081695042689208159503661370814950305233081395024417908129501829750811950121620081095006011408099499984560808949936646
  | 21 => 887954390720088695433929808859542877590884954236104088395418433308829541324440881954080437088095402831208799539760690878953923707087795387122508769538186240875953765903087495371306108739536600980872953607014087195355380808709535004800869953447030086895339345608679533397590866953285938086595323199308649531779230863953123728086295306940708619530149600860952960387085995290568708589528508590857952795904085695274082008559526856080854952630266085395257479508529525191940851952463462085095240759908499523516050848952295479
  | 22 => 927956356732092695630965009259562624650924956215179092395616779109229561203000921956072706092095602500809199559772070918955929302091795588129209169558331780915955784959091495573663409139556882030912955639667091195559102409109555422740909955493417090895544445209079553953800906955346199090595529691009049552475120903955198004090295514838709019550986600900955048823089995499887408989549488150897954898644089695484836108959547979660894954747459089395469683808929546461040891954595256089095454429508899544932180888954442027
  | 23 => 967958160252096695811698309659580736240964958030175096395798663609629579430060961957899286096095785547509599578115720958957767578095795772349309569576793150955957635044095495759068109539575462250952957501675095195745703209509574122950949957367464094895732253809479572775180946957232402094595718719109449571418850943957096482094295705098309419570053880940956959695093995691390609389568680180937956822033093695677595009359567297690934956683488093395663710909329565906300931956544051093095649737209299564505930928956403713
  | 24 => 1007959820627100695978072610059597407451004959700684100395966054410029596203231001959580023100095953964109999594991790998959458636099795941801209969593773060995959336519099495929564909939592546980992959213663099195917254609909591313460989959090063098895904869709879590072460986958965712098595892409309849588823900983958840602098295879872909819587567710980958714727097995867259709789586303820977958588080097695854569109759585032160974958460653097395841800309729583752650971958332440097095828952609699582465240968958203432
  | 25 => 1047961354249104696131733610459612803541044961243300104396120617510429611689791041961131712104096109437310399610569631038961019480103796098192510369609442981035960906598103496086882510339608309791032960793060103196075506710309607170011029960678861102896064064610279606023571026960563994102596052555610249604870431023960448454102296040979110219603710511020960332236101996029334410189602543761017960215332101696017621110159601370131014960097737101396005838410129600189541011959979445101095993985910099599001941008959860450
  | 26 => 1087962775098108696274085110859627065411084962672168108396263773210829626032321081962568668108096253404010799624993481078962464592107796242977210769623948861075962359936107496232492110739622898401072962254694107196221948310709621842061069962148863106896211345310679620779781066962042436106596200682710649619711521063961935409106296189959910619618637221060961827777105996179176410589617556831057961719534105696168331610559616470301054961610675105396157425210529615377591051961501196105096146456410499614278621048961391091
  | 27 => 1127964095173112696406331311259640313971124963999423112396396739311229639353061121963903162112096387096111199638387011118963806385111796377401011169637415781115963709087111496367653811139636439301112963611264111196357854011109635457561109963512913110896348001111079634470501106963414029110596338094811049633478081103963314607110296328134711019632480251100963214644109996318120110989631476981097963114134109696308050910959630468221094963013073109396297926310929629453921091962911458109096287746110899628434031088962809282
  | 28 => 1167965324827116696529511311659652653481164965235532116396520566511629651757461161965145776116096511575411599650856811158965055556115796502537811569649951481155964964867115496493453211539649041451152964873706115196484321311509648126681149964782069114896475141711479647207121146964689953114596465914011449646282741143964597354114296456637911419645353511140964504268113996447313011389644419381137964410691113696437938911359643480321134964316619113396428515111329642536281131964222049113096419041411299641587231128964126976
  | 29 => 1207966473044120696644526612059664174421204966389572120396636165612029663336931201966305684120096627762811999662495251198966221375119796619317911969661649351195966136644119496610830611939660799201192966051486119196602300511909659944761189965965899118896593727411879659086011186965879880118596585111011849658222911183965793424118296576450811819657355431180965706530117996567746611789656483541177965619192117696558998111759655607201174965531409117396550204811729654726371171965443176117096541366511699653841031168965354490
  | 30 => 1247967547654124696752162912459674955631244967469454124396744330312429674171111241967390876124096736459912399673382791238967311917123796728551212369672590651235967232575123496720604212339671794661232967152847123196712618412309670994791229967072729122896704593712279670191011226966992221122596696529712249669383291223966911317122296688426112219668571611220966830016121996680282712189667755931217966748314121696672099112159666936221214966666209121396663875012129666112461211966583697121096655610312099665284621208966500776
  | 31 => 1287968555516128696853108312859685066121284968482103128396845755612829684329701281968408347128096838368412799683589831278968334244127796830946612769682846491275968259793127496823489812739682099641272968184991127196815997812709681349271269968109835126896808470512679680595341266968034324126596800907412649679837841263967958454126296793308412619679076741260967882223125996785673212589678312011257967805629125696778001612559677543631254967728668125396770293312529676771561251967651339125096762548012499675995801248967573638
  | 32 => 1327969502661132696947967913259694566611324969433609132396941052213229693874001321969364244132096934105213199693178251318969294562131796927126513169692479321315969224564131496920116013139691777201312969154245131196913073413109691071871309969083604130896905998513079690363301306969012639130596898891213049689651481303968941347130296891751113019688936371300968869727129996884578012989688217961297968797775129696877371812959687496231294968725491129396870132112929686771141291968652870129096862858812899686042691288968579911
  | 33 => 1367970394416136697037275813659703510691364970329347136397030759413629702858091361970263992136097024214313599702202621358970198348135797017640313569701544241355970132414135497011037113539700882951352970066187135197004404613509700218731349969999666134896997742713479699551541346969932849134596991051013449698881381343969865733134296984329513419698208231340969798317133996977577813389697532051337969730599133696970795913359696852841334969662576133396963983413329696170581331969594247133096957140213299695485231328969525609
  | 34 => 1407971235501140697121505714059711945841404971174081140397115354914029711329881401971112398140097109177813999710711291398971050451139797102974213969710090041395970988237139497096743913939709466121392970925755139197090486813909708839511389970863003138897084202613879708210181386970799981138597077891213849707578141383970736684138297071552513819706943341380970673113137997065186113789706305791377970609265137697058792113759705665451374970545139137397052370113729705022321371970480732137097045920013699704376371368970416042
  | 35 => 1447972030116144697201078614459719914291444971972046144397195263614429719331981441971913734144097189424314399718747251438971855179143797183560714369718160071435971796380143497177672514339717570441432971737334143197171759714309716978331429971678041142897165822114279716383731426971618498142597159859514249715786631423971558704142297153871714219715187021420971498658141997147858614189714584861417971438358141697141820114159713980161414971377802141397135755914129713372881411971316989141097129666014099712763031408971255916
  | 36 => 1487972782009148697276370414859727453751484972727022148397270864314829726902401481972671812148097265335914799726348821478972616379147797259785114769725792981475972560720147497254211714739725234881472972504835147197248615514709724674511469972448721146897242996514679724111841466972392378146597237354514649723546871463972335804146297231689414619722979591460972278997145997226001014589722409971457972221957145697220289214559721838001454972164682145397214553714529721263671451972107170145097208794614499720686961448972049419
  | 37 => 1527973494534152697347717615259734597951524973442391152397342496515229734075151521973390043152097337254715199733550291518973337488151797331992315169733023351515973284725151497326709015139732494331512973231752151197321404815109731963201509973178569150897316079515079731429961506973125175150597310732915049730894601503973071567150297305365015019730357101500973017745149997299975614989729817441497972963707149697294564714959729275621494972909453149397289132014929728731621491972854980149097283677414899728185441488972800288
  | 38 => 1567974170705156697415422215659741377171564974121191156397410464415629740880761561974071487156097405487715599740382451558974021592155797400491715569739882221555973971504155497395476515539739380051552973921223155197390441915509738875941549973870747154897385387815479738369881546973820075154597380314115449737861851543973769207154297375220715419737351841540973718140153997370107415389736839851537973666874153697364974115359736325861534973615408153397359820815329735809851531973563740153097354647215299735291821528973511869
  | 39 => 1607974813235160697479756216059747818691604974766156160397475042416029747346731601974718901160097470311015999746872991598974671469159797465561815969746397481595974623858159497460794815939745920181592974576068159197456009815909745441081589974528097158897451206715879744960161586974479946158597446385415849744477431583974431611158297441545915819743992871580974383094157997436688015789743506461577974334392157697431811615759743018201574974285504157397426916715729742528081571974236430157097422003015699742036091568974187168
  | 40 => 1647975424574164697540965216459753947121644975379754164397536477816429753497841641975334772164097531974116399753046921638975289624163797527453816369752594341635975244311163497522917016339752140101632975198831163197518363416309751684191629975153184162897513793116279751226601626975107369162597509206016249750767311623975061384162297504601816219750306331620975015230161997499980716189749843651617974968904161697495342316159749379241614974922405161397490686816129748913111611974875734161097486013916099748445231608974828889
  | 41 => 1687976006938168697599271516859759784761684975964220168397594994716829759356561681975921349168097590702516799758926841678975878325167797586395016769758495571675975835147167497582072116739758062761672975791815167197577733616709757628401669975748326166897573379616679757192471666975704681166597569009816649756754971663975660879166297564624316619756315901660975616919165997560223016589755875231657975572799165697555805716559755432971654975528519165397551372416529754989101651975484079165097546923016499754543621648975439477
  | 42 => 1727976562341172697654876917259765351821724976521579172397650796017229764943261721976480675172097646700917199764533271718976439629171797642591517169764121851715976398439171497638467717139763708981712976357104171197634329417109763294681709976315625170897630176617079762878911706976274000170597626009217049762461681703976232228170297621827117019762042981700976190309169997617630316989761622811697976148242169697613418616959761201141694976106026169397609192116929760777991691976063660169097604950516899760353331688976021144
  | 43 => 1767977092611176697707964717659770666681764977053675176397704066617629770276431761977014606176097700155317599769884851758976975403175797696230617569769491941755976936067175497692292517539769097681752976896596175197688340917509768702071749976856989174897684375717479768305101746976817247174597680396917449767906761743976777368174297676404417419767507051740976737351173997672398217389767105971737976697197173697668378117359766703501734976656903173397664344117329766299631731976616470173097660296117299765894361728976575896
  | 44 => 1807977599418180697758702218059775746111804977562187180397754974918029775372971801977524832180097751235217999774998591798977487352179797747483117969774622961795977449747179497743718417939774246071792977412016179197739941117909773867911789977374158178897736151117879773488491786977336174178597732348417849773107801783977298061178297728532917819772725821780977259821177997724704517789772342551777977221451177697720863217759771957991774977182951177397717008917729771572131771977144322177097713141617699771184961768977105561
  | 45 => 10000000001808977611801
  | _ => 0

private def U (j : ℕ) : ℕ :=
  packU (j / 40) / 10000000000000^(j % 40) % 10000000000000

private def packV : ℕ → ℕ
  | 0 => 32031234756003174901573200314642654450031176914536003088689042200305941170810030298514815003000000000000296984848090029393876913002908607914400287749891390028460498941002814249455800278208554860027495454169002716615541400268328157290026495282598002615339366100258069758010025455844122002509980079600247386337530024372115213002400000000000236220236220023237900077002284731931700224499443200022045407685002163330765200212132034350020784609690002034698994900198997487420019442222095001897366596100184932420080018000000000
  | 1 => 41785164831004156921938100413521462560041133927602004091454509000406939798980040472212689004024922359400400249921920039799497484003957271787400393446311450039115214431003888444419000386522961800038418745424003818376618400379473319220037709415269003746998799000372290209370036986484017003674234614100364965751810036249137920003600000000000357491258630035496478698003524202037300349857113690034727510708003446737587900342052627520033941125496003367491648000334065861760033136083051003286335345000325883414730032310988842
  | 2 => 49658836071004947726750700492950301750049112116631004892851929000487442304270048559242168004837354648900481871352120048000000000004781213235100476235235990047434164902004724404724400470531614240046861498055004666904755800464758001540046281745861004608687448700458911756220045694638635004549725266400452990066110045099889135004489988864100446989932770044497190922004429446918000440908153700043886216514004368065933500434741302380043266615305004305810028300428485705710042638011210004242640687100422137418380042000000000
  | 3 => 56444663166005628498911700561248608010055964274318005580322571300556417109720055479726026005531726674300551543289320054990908339005482700064700546626014740054497706373005433231082800541664102550054000000000005383307533400536656314590053497663500005332916650300531601354400052990565197005282045058400526497863240052478567053005230678732200521344415900051961524227005178802950400516139516020051439284598005126402247100510881590970050911688245005073460357500505568986390050378566871005019960159200500199960010049839743177
  | 4 => 62497999967006235382907200622093240590062064482596006191930232100617737808450061627915752006148170459500613351449000061188234163006104096984800608933493900060745370193006059702963000604483250380060299253726006014981296700600000000000059849812029005969924622600595482997230059396969619005924525297400590931468100058940648113005878775382600586344608570058480766068005832666628500581721582880058017238817005786190456500577061521850057549978279005739337940900572363520850057078892771005692099788300567626637850056603886792
  | 5 => 68014704292006788225099300677495387430067616566017006748333127500673498329610067216069507006708203932400669477408130066813172353006667833231200665432190380066407830863006627216610300661362230550066000000000006586349520000657267069000065589633327006545227268700653146231710065176682947006503845016600648999229580064761099434006462197768500644825557800064342831768006420280367700640624695120063921827257006378087487600636396103060063498031465006335613624500632139225170063071388124006292853089000627853486090062641839053
  | 6 => 73116345641007299315036300728697468080072746133917007262231062100724982758410072374028490007224956747200721248916810072000000000007187489130400717495644580071624018317007149825172600713722635200071246052522007111961754600709929573970070866070866007073895673500706116137750070484040746007035623639700702281994640070099928673006997142273800698426803600069713700231006958448102800694550214160069325320049006919537556800690651865990068934751758006880406964700686731388530068541957952006841052550500682788400600068146900149
  | 7 => 77884529914007776888838000776530746330077537087899007742092740300773045923600077188081981007707139547100769545320300076837490849007672027111500766028720080076485292703007636753236800762495901620076131465242007601315675500758946638440075775985641007565712127700755380698720075418830539007529940238800751797845160075059976019007493997598000748197834800074699397587007457881736700744580418750074337070160007421590126100740945342110073972968035007385120175000737292343640073607064878007348469228300733621155630073239333694
  | 8 => 82377181306008226785520400821583836250082048765987008193900170200818290901810081719030831008160882305200814984662430081387959797008127730310400811664955500081055536516008094442537900808331615110080721744282008061017305500804984471890080386566041008027452896100801623352950080049984384007993747556600798248081730079711981533007959899496800794858477960079372539331007925906888100791454357490079031639233007891767862700788035532190078689262291007857480512200784601809830078345389143007823042886200781152993970078000000000
  | 9 => 86637174469008653323061100864291617450086324967419008622064717900861162005660086011627120008590692637900858020978760085697141142008559205570600854868410920085381496824008527602242100851704173990085064681272008495881355100848528137420084746681350008464041587700845340168210084427483676008432081593500842140130850084107074613008400000000000838927887240083785440262008367795408500835703296630083462566459008335466393600832466215530083138438763008303011501800829216497660082813042451008270429251200825953993870082486362509
  | 10 => 90697298746009059801322300904986187730090399115039009029950165900901997782700090099944506009000000000000898999443820089799777282008969949832600895991071380089498603341008939798655400892972563960089196412483008909545442900889943818450088893194340008879189152100886904729940088588938361008848728722200883855191750088283633817008818163074000880795095350087977269791008787491109500877724330290087669835177008756711711500874642784220087361318671008725823743300871550342780087051708771008694826047700868446889560086740993768
  | 11 => 94583296622009448809448800943927963350094297401873009420191080800941063228480094010637695009391485505400938189746260093722996110009362691920500935307436080093434469014009333809511600932416216070093145048177009304837451500929516003080092854725243009275774900200926606712680092563491723009246621004400923688259100092271338995009217374897400920760555190091978258300009188035698600917823512440091684240739009158602513400914877040910091389277270009129074432800911921049210091093358704009099450532800908955444450090796475702
  | 12 => 98315817649009822423326200981325634020098040807830009794896630300978570385810097765024420009767292357600975807358030097488460855009739609848400973036484410097211110476009711848433700970257697720096932966528009684007434900967470929790096654022161009656086163600964676111440096374270425009628083921500961873172510096093704268009600000000000959062041780095812316536009571833680100956242647030095530099968009543584232300953414914920095247047198009515250916200950578771060094963150748009486832980500947734139930094678403028
  | 13 => 101911726508010182337649001017349497460101646446076010155786527801014692071510101380471492010129165809601012027667600101113797278010102474944201009356230470100846417883010075713374201006677704130100578327685010048880534601003992031840100309520983010021975853001001299156090100039992003009994998749300998599018620099769734889009967948635500995891560360099498743710009940824915400993176721430099227012451009913626985100990454441150098954535014009886354231900987724657980098681305220009859006035000984987309560098407316801
  | 14 => 105385008421010529957264801052140675000105128492807010504284840001049571341070104871349757010478549517901046995701990104613574644010452750834101044413711130104355162785010426888318101041825321250104096109437010400961494001039230484540103836409799010374969879401036629152590103576059009010348912986301034021276370103315052146010322790320401031406806260103053384223010296601381001028785691960102791050194010270345661101026157882580102528044943010244022647301023523326550102264363294010217631819501020881971630102000000000
  | 15 => 108747413762010866462165701085817664250108498847920010841586599701083328205110108249711316010816653826301080833012070108000000000010791663449101078332045330107749709976010766615066901075825264620107498837203010741508273901073312629190107247377590010716342659601070794097850106995327000010691117808701068269628880106742681247010665833300701065739180090106489436095010640488710501063202708800106235587257010615083607701060660171770105981130395010589617556801058111525310105726061120010564090116901055556725140105470374987
  | 16 => 112008928215011192854863701118481112930111767616061011168706281301116064514260111525781772011144505372601113642671590111283421945011120251795701111215550640111040533139011095945205301108783116750110797111875011071585252301106345334870110553154636011047171583701103902169570110308657865011022703842501101453585040110063617967010998181667801098999545040109818031306010973604694901096540012940109571894206010948972554501094074951720109325202949010924284873601091604323910109077953776010899541274701089128091640108830142883
  | 17 => 115178122922011509995655901150217370760114943464364011486513831401147867588180114708325765011462983904701145512985520114472704170011439405578901143153532990114236596587011415778554201140789200500114000000000011392102527601138419957660113762911355011368377192801136045773720113525327570011344602240701133666617660113287245530011320777358401131282458090113048662088011296902230201128893263330112809574061011272976536801126499001330112569978235011248999955501124099639710112329871361011224972160301121695145750112089250153
  | 18 => 118262420066011818629362101181101181100118033893437011795761950801178812962260117804923496011772850122201176520293060117575507653011749893616501174223147440117345643293011726892171401171921499070117115327775011703845521801169615321370116884558432011680753400301167304587500116653332571011657615536601164989270330116421647471011634431657701162669342500116189500386011611201488201160344776340115956888540011587924749401158015543930115723809131011564601160401155681617050115490259329011541230437001153342967200115256236273
  | 19 => 121268297588012119405926001211197754290121045446010012097107092101208966500770120822183393012074767078401206731121660120598507453012052385655901204491593990120374415886012029962593401202247894570120149906367012007497657701200000000000119924976547011984990613201197747886660119699624059011962441222401195491530710119473846510011939849245201193230908080119247641486011917214439601190965994470119021006549011894536560901188696765360118793939239011871815362401186423195990118566437072011849050594801184145261350118338497539
  | 20 => 124201449266012412896519301240564387680123983869918012391125856801238386046430123765908068012369316876801236203866680123547561691012347469376301234017828070123328828746012325583150501231827910050123109707172012303657992601229634091910122890194889012281693694201227436352720122670289801012259690045001225234671390122449989791012237646832601223029026630122229292724012215563842901220819396960122008196445012193440859701218605760690121786698781012171277665001216388095960121564797536012149074038701214166380690121342490496
  | 21 => 127066911507012699606293101269251748070126854247071012678327965401267122724910126641225515012657013865801264990118530126427845034012635663813101262853910790126214103807012614277624901260714083360126000000000012592855117001258570617800125785531759012571396103801256423495480125570697218012549900398001254272697620125355494494012528367810601252118205280125139921687012506798151401249959999350124923976881012485191228001247798060580124707658144012463546846701245632369520124490963527012441864811901243462906560124273891063
  | 22 => 129869164931012979984591601297304898620129661096709012959166639801295221988690129452694062012938315191701293135723730129243955371012917430084901291046087480129034879005012896511156101288953063530128825463321012875558240301286856635370128615706661012854571171301284756786320128405607354012833549781701282653499580128195163715012812493902401280546758220127984374046012791403363101278436545150127773236634012770277992201276322843170127561749752012749117616501274205634890127349911660012727922061301272084902820127137720602
  | 23 => 132612216631013254433220601324764129940132408458944013234047000001322724461100132204387219013213629327301320681642180132000000000013193180056301318635658550131795295818013172699040001316586495440131590273196013152186130001314534138010131384930642013131641176901312478571250131179266654013111064030001310419780070130973279717013090454537501308357749240130766968306013069812546401306292463420130560330881013049137902501304223907150130353365894013028430450301302152064850130146071780013007690033201300076920800129938446966
  | 24 => 135299667405013523313203501351665639120135099962990013503332921901349666625500134899962935013483323032501347664646710134699665923013463283403301345659689520134499070628013443213901401343651740590134298175713013423114392701341640786490134096979831013402984742201339626813700133895481626013382824813901337609808570133693679730013362634470701335589757370133491572767013342413574701333566646250133289159349013322161986701331540461270133086438076013301879566401329511188360132883407542013281566172701327478813390132680066324
  | 25 => 137934767190013786950351601378042089340137738883398013767352686701376081392940137542720636013747727084801374117898870137346277707013728073426301372151595120137149553407013708391590501370182469600136952546526013688681455801368210510110136755255840013668942899801366235704400136557680120013649175799201364258040100136359818128013629380029901362277504760136161668614013609555466601360294085850135963230323013589701983401358307770720135764501987013569819453401356318546650135565482332013549907748701354326400830135366170072
  | 26 => 140520461143014045639892801403923074810140328186762014026403673001401998573460140135648569014007141035901400071426740139942845476013987851872201398141623720139749776386013968536072101396209153380139556440195013949193525001394274004630139362835792013929824119401392336166300139168962056013910427743201390395627150138974817862013891004283301388452375840138780402074013871553626001386506400990138585713549013852075656701384557691100138390751136013832570260001382606234610138195513675013813037319801380652019880138000000000
  | 27 => 143059428210014299650345301429335509940142870570797014280756282401427445270400142681463407014261837188801425552524460142492105044014242892964501423657262120142302494707014223923509301421759473320142112631387014204928722101419859147940141922514070014185908501001417956275770141732141732014166862743701416050846540141541513345014147791347001414142849920141350627872014128694207101412232275510141159484272014109571219501410319112820140968081493014090422278901408403351310140776418479014071247279401406484980360140584494166
  | 28 => 145554113648014549226783501454303957220145368497275014530657245901452446212420145182643590014512063946901450586088440144996551683014493446795001448723576110144810220633014474805698101446858666210144623649518014456140563701444991349450144436837406014437451298601443121616490144249783362014418737808801441249457930144062486442014400000000001439374864300143874945699014381237777001437497826080143687160177014362451044301435618333680143499128917014343639705401433736377440143310850949014324803663501431851947650143122325302
  | 29 => 148006756602014794593607101478850905260147824219937014776332427201477024035010147641457592014758048651401475194902370147458468729014739742195801473363498930147275252503014721412975601471529816210147091808065014703060905801469693845660146908134560014684685900601467855578720146724231127014666287873801466015006740146540096901014647866738801464172121020146355731011014629422408201462326912830146171132580014610954794201460479373350145986300727014592463808401458629493730145801234562014573949361701456777265060145615933194
  | 30 => 150419413640015035956903301502997005980150239808306015017989212901501199520380150059988004015000000000001499399879950149879951961014981989187001497598076920149699699398014963956696001495794103470149519229532014945902448401493987951750149338541575014927826365501492179613850149157634735014909728367701490369081800148976508215014891608375101488556347600148795161211014873466307401486741403200148613592918014855302083701484924240490148431802522014837115622601483104851310148249789207014818906842201481283227470148067552151
  | 31 => 152793978938015273506473601526761277990152617168103015255818562101524991803250152440152190015238110119001523220272970152262930485015220381072701521446679970152085502267015202631351101519671017020151907866814015184860881801517893276880151730023396015167069591701516113452210151551971283015149257407501514331535690151373709738015131424255501512547519910151195238020015113570061301510761397440151016555383015095694750401508973160790150837661079015077798247701507182802440150658554353015059880477601505390314830150479234447
  | 32 => 155132201686015507417579901550161281930154958058841015489996772101548418548060154783720074015472556349801546673850550154609184720015455096246801544927182750154434452114015437616396301543178537950154259521586015420116731001541427909430154084392460015402597183501539675290440153909064060015385057685901537920674150153733535703015367498169801536164053730153557806704015349918566501534405422300153381876373015332318807001532644772930153205744017015314698821701530882098660153029408938015297058540701529117392480152852870434
  | 33 => 157435701160015737852458301573213272250157264109064015720687007801571496102440157092329539015703502793901569777054230156920361967015686299754801568056121440156748205731015669077828601566333297860156575860208015651836952801564608577240156403324772015634577064901562881953310156230598795015617298101701561153419750156057681643015600000000001559422970200155884572681015582682695801557690598280155711271268015565346125201555956297580155537776761015547990223801554220061630155364088514015530614926601552481883950155190205876
  | 34 => 159705979850015964961634701595932329390159536829603015948040632001594239630670159367499823015931101656801592545132790159197989937015914144651801590848830020159028299368015897169559301589150716570158858427538015880176321401587450786630158688373865015863164879601585749034360158518137763015846135175401584045453890158347718644015829087149901582340039300158177115917015812020743701580632784670158006328987015794935897301578923684030157835357255015777832550701577212731370157664200121015760710643801575499920660157492856980
  | 35 => 161944434915016188885075801618332475110161777625152016172198366301616663230230161610643213016155494421401614992260040161443488564016138773187501613319559160161276160668016122034611001611645122220161108658985016105278637701609968943790160940982972016088505213301608291018440160773132083016071714283101606611340670160605105771016054905792301604929905010160436903485016038079685501603246705900160268524670016021235907301601561737800160099968769016004374402001599874995110159931235223015987495113301598186472220159762323468
  | 36 => 164152368243016409753197401640426773730163987804424016393291310701638780034040163823075297016376812876701637131637950163658180363016360317845301635481580450163493119121016343806166201633829856500163327891065016327277789001632176461040163162495690016310732662801630521389000162996932486016294170736801628864635250162831200941016277591959501627206194670162665300540016260996279401625546062090162499230767016244383644801623884232320162332991101016227754003501622220700150162166581020016211107303301620555460320162000000000
  | 37 => 166330995307016627687752601662227421260166168589089016611441839801660602300370166006023987016595180023101658975587520165843299533016578902255501657347278030165680415257016562608490201655717367180165517370689016546298679701654085850250165354165354016529972776701652452722470165190798775016513630733401650817979060165027270473016497272501801649181615220164863579968016480898033701647543626120164699726775016464507280801645904006920164535710409016448100194201644262752720164371530381016431676725101642619858640164207186200
  | 38 => 168481452985016842802617101683745824040168321121669016826764394801682141492260168160637486016810710871301680535628890168000000000016794642002701678928229550167839208768016778557744901677319289810167678263349016762458053601675708805250167517163299016746342884301674096771390167355908171016730212192301672483183770167194497517016714065932601670868037870167032930884016697904060001669251329180166871207822016681726529301667633053160166709327873016665533294701666013205220166547290581016649324310601664391780800166385095486
  | 39 => 170604806497017055204484201704992668600170446472536017039366185301703408347980170287991355017023513150901701822552440170129362545017007645339601700235277830169970585690016991762710201698646520020169811660377016975865220901697056274840169652586187016959952830101695464538110169493362701016944025495701693871305610169333989500016928083175501692276573140169174466158016912125827301690680336430169014792252016896153408301689082591230168854967353016880165875901687483333250168694991034016864163187001685882558180168534862862
  | 40 => 172702055575017264993483901725977983630172545646134017249347813701724412943580172389094782017233687939601722846481840172232401132017218013822701721278594530172075564796017202325424101719709277750171918585382017186622704801718138527590171761462499017170905625501716566340110171604195752017155174146501714992711350171446784746017139428228501713417637350171289229083017123667831301711841114120171131528363017107892915201710263137640170973682185017092103439801708683703900170815690145017076299364901707102808850170657551839
  | 41 => 174774139963017472263734201746711195360174619586530017456803831101745164748660174464896182017441330224401743616930400174310068556017425842877701742067736910174155103284017410341754201740517164520174000000000017394826817101738965209540173844758333017379298029501737411868260173689377913017363755354101735857136970173533858367017348198753701734301011930173378199321017332628190701732743489380173222400399017317043627501731184565550173066461222017301445026301729624236640172910381411017285832349001728062498860172754160586
  | 42 => 176821944339017677103835101767201177000176669182372017661823235401765672676340176516288200017646529403801764142851350176363261480017631222305801762611698580176210101867017615901907001761079214570176056809013017600568172601759545395830175903382571017585221067701758010238870175749822190017569860557201756473740190175596127519017554486605901754935896260175442298206017539099178601753396703540175288333895017523698239801751856158470175134234231017508283753601750314257490174979998857017492855684501748770997010174825627412
  | 43 => 178846302729017879597310901787456293170178695271342017864489917101785945127930178544112196017849369736701784432682950178392824967017834236737201782918954970178241409330017819090885901781403940710178089864955017803932149901779887636900177938191516017788760496401778370040230177786388680017773575892301776851147390177634456117017758378304301775330955060177482393492017743167699101773809459890177330200473017727944043201772286658520177177876722017712707302901770762547600177025421903017697457444501769237123730176872835675
  | 44 => 180848002477018079823007901807484439760180698644156018064883060701805990033190180549162279018049930747701804494389010180399556540018034966038201802997504150180249826629018019988901201801499375520180099972237018004999305701800000000000179949993053017989997220601798499374470179799888765017974982614701796997495820179649659058017959955456501795494360890179499303619017944915714401793989966520179348822131017929863356901792484309550179198214276017914798352201790977386790179047479736017899720668201789469195040178896618190
  | 45 => 180897761180
  | _ => 0

private def V (j : ℕ) : ℕ :=
  packV (j / 40) / 10000000000000^(j % 40) % 10000000000000

private def lower (j : ℕ) : ℕ := Q (min 17 (323 / j)) 0

private def test := coneCheck 18 100 Q lower U V

private theorem cell17 : chunk test 17 40 = true := by decide +kernel
private theorem cell57 : chunk test 57 40 = true := by decide +kernel
private theorem cell97 : chunk test 97 40 = true := by decide +kernel
private theorem cell137 : chunk test 137 40 = true := by decide +kernel
private theorem cell177 : chunk test 177 40 = true := by decide +kernel
private theorem cell217 : chunk test 217 40 = true := by decide +kernel
private theorem cell257 : chunk test 257 40 = true := by decide +kernel
private theorem cell297 : chunk test 297 40 = true := by decide +kernel
private theorem cell337 : chunk test 337 40 = true := by decide +kernel
private theorem cell377 : chunk test 377 40 = true := by decide +kernel
private theorem cell417 : chunk test 417 40 = true := by decide +kernel
private theorem cell457 : chunk test 457 40 = true := by decide +kernel
private theorem cell497 : chunk test 497 40 = true := by decide +kernel
private theorem cell537 : chunk test 537 40 = true := by decide +kernel
private theorem cell577 : chunk test 577 40 = true := by decide +kernel
private theorem cell617 : chunk test 617 40 = true := by decide +kernel
private theorem cell657 : chunk test 657 40 = true := by decide +kernel
private theorem cell697 : chunk test 697 40 = true := by decide +kernel
private theorem cell737 : chunk test 737 40 = true := by decide +kernel
private theorem cell777 : chunk test 777 40 = true := by decide +kernel
private theorem cell817 : chunk test 817 40 = true := by decide +kernel
private theorem cell857 : chunk test 857 40 = true := by decide +kernel
private theorem cell897 : chunk test 897 40 = true := by decide +kernel
private theorem cell937 : chunk test 937 40 = true := by decide +kernel
private theorem cell977 : chunk test 977 40 = true := by decide +kernel
private theorem cell1017 : chunk test 1017 40 = true := by decide +kernel
private theorem cell1057 : chunk test 1057 40 = true := by decide +kernel
private theorem cell1097 : chunk test 1097 40 = true := by decide +kernel
private theorem cell1137 : chunk test 1137 40 = true := by decide +kernel
private theorem cell1177 : chunk test 1177 40 = true := by decide +kernel
private theorem cell1217 : chunk test 1217 40 = true := by decide +kernel
private theorem cell1257 : chunk test 1257 40 = true := by decide +kernel
private theorem cell1297 : chunk test 1297 40 = true := by decide +kernel
private theorem cell1337 : chunk test 1337 40 = true := by decide +kernel
private theorem cell1377 : chunk test 1377 40 = true := by decide +kernel
private theorem cell1417 : chunk test 1417 40 = true := by decide +kernel
private theorem cell1457 : chunk test 1457 40 = true := by decide +kernel
private theorem cell1497 : chunk test 1497 40 = true := by decide +kernel
private theorem cell1537 : chunk test 1537 40 = true := by decide +kernel
private theorem cell1577 : chunk test 1577 40 = true := by decide +kernel
private theorem cell1617 : chunk test 1617 40 = true := by decide +kernel
private theorem cell1657 : chunk test 1657 40 = true := by decide +kernel
private theorem cell1697 : chunk test 1697 40 = true := by decide +kernel
private theorem cell1737 : chunk test 1737 40 = true := by decide +kernel
private theorem cell1777 : chunk test 1777 24 = true := by decide +kernel

private theorem cells (j : ℕ) (lo : 18 - 1 ≤ j) (hi : j ≤ 100 * 18) : test j = true := by
  by_cases h897 : j < 897
  · by_cases h457 : j < 457
    · by_cases h217 : j < 217
      · by_cases h97 : j < 97
        · by_cases h57 : j < 57
          · exact chunk_spec cell17 j (by omega) (by omega)
          · exact chunk_spec cell57 j (by omega) (by omega)
        · by_cases h137 : j < 137
          · exact chunk_spec cell97 j (by omega) (by omega)
          · by_cases h177 : j < 177
            · exact chunk_spec cell137 j (by omega) (by omega)
            · exact chunk_spec cell177 j (by omega) (by omega)
      · by_cases h337 : j < 337
        · by_cases h257 : j < 257
          · exact chunk_spec cell217 j (by omega) (by omega)
          · by_cases h297 : j < 297
            · exact chunk_spec cell257 j (by omega) (by omega)
            · exact chunk_spec cell297 j (by omega) (by omega)
        · by_cases h377 : j < 377
          · exact chunk_spec cell337 j (by omega) (by omega)
          · by_cases h417 : j < 417
            · exact chunk_spec cell377 j (by omega) (by omega)
            · exact chunk_spec cell417 j (by omega) (by omega)
    · by_cases h657 : j < 657
      · by_cases h537 : j < 537
        · by_cases h497 : j < 497
          · exact chunk_spec cell457 j (by omega) (by omega)
          · exact chunk_spec cell497 j (by omega) (by omega)
        · by_cases h577 : j < 577
          · exact chunk_spec cell537 j (by omega) (by omega)
          · by_cases h617 : j < 617
            · exact chunk_spec cell577 j (by omega) (by omega)
            · exact chunk_spec cell617 j (by omega) (by omega)
      · by_cases h777 : j < 777
        · by_cases h697 : j < 697
          · exact chunk_spec cell657 j (by omega) (by omega)
          · by_cases h737 : j < 737
            · exact chunk_spec cell697 j (by omega) (by omega)
            · exact chunk_spec cell737 j (by omega) (by omega)
        · by_cases h817 : j < 817
          · exact chunk_spec cell777 j (by omega) (by omega)
          · by_cases h857 : j < 857
            · exact chunk_spec cell817 j (by omega) (by omega)
            · exact chunk_spec cell857 j (by omega) (by omega)
  · by_cases h1337 : j < 1337
    · by_cases h1097 : j < 1097
      · by_cases h977 : j < 977
        · by_cases h937 : j < 937
          · exact chunk_spec cell897 j (by omega) (by omega)
          · exact chunk_spec cell937 j (by omega) (by omega)
        · by_cases h1017 : j < 1017
          · exact chunk_spec cell977 j (by omega) (by omega)
          · by_cases h1057 : j < 1057
            · exact chunk_spec cell1017 j (by omega) (by omega)
            · exact chunk_spec cell1057 j (by omega) (by omega)
      · by_cases h1217 : j < 1217
        · by_cases h1137 : j < 1137
          · exact chunk_spec cell1097 j (by omega) (by omega)
          · by_cases h1177 : j < 1177
            · exact chunk_spec cell1137 j (by omega) (by omega)
            · exact chunk_spec cell1177 j (by omega) (by omega)
        · by_cases h1257 : j < 1257
          · exact chunk_spec cell1217 j (by omega) (by omega)
          · by_cases h1297 : j < 1297
            · exact chunk_spec cell1257 j (by omega) (by omega)
            · exact chunk_spec cell1297 j (by omega) (by omega)
    · by_cases h1577 : j < 1577
      · by_cases h1457 : j < 1457
        · by_cases h1377 : j < 1377
          · exact chunk_spec cell1337 j (by omega) (by omega)
          · by_cases h1417 : j < 1417
            · exact chunk_spec cell1377 j (by omega) (by omega)
            · exact chunk_spec cell1417 j (by omega) (by omega)
        · by_cases h1497 : j < 1497
          · exact chunk_spec cell1457 j (by omega) (by omega)
          · by_cases h1537 : j < 1537
            · exact chunk_spec cell1497 j (by omega) (by omega)
            · exact chunk_spec cell1537 j (by omega) (by omega)
      · by_cases h1697 : j < 1697
        · by_cases h1617 : j < 1617
          · exact chunk_spec cell1577 j (by omega) (by omega)
          · by_cases h1657 : j < 1657
            · exact chunk_spec cell1617 j (by omega) (by omega)
            · exact chunk_spec cell1657 j (by omega) (by omega)
        · by_cases h1737 : j < 1737
          · exact chunk_spec cell1697 j (by omega) (by omega)
          · by_cases h1777 : j < 1777
            · exact chunk_spec cell1737 j (by omega) (by omega)
            · exact chunk_spec cell1777 j (by omega) (by omega)

theorem allocation : Allocation (rate 18 100 Q) := by
  exact allocation_of_cells (c := lower) (U := U) (V := V) (by decide) (by decide)
    (by intro r _; simp [Q]) cells

private theorem pivot0 : pivots (Q 0) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot1 : pivots (Q 1) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot2 : pivots (Q 2) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot3 : pivots (Q 3) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot4 : pivots (Q 4) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot5 : pivots (Q 5) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot6 : pivots (Q 6) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot7 : pivots (Q 7) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot8 : pivots (Q 8) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot9 : pivots (Q 9) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot10 : pivots (Q 10) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot11 : pivots (Q 11) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot12 : pivots (Q 12) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot13 : pivots (Q 13) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot14 : pivots (Q 14) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot15 : pivots (Q 15) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot16 : pivots (Q 16) 100 0 4620000 29 34 165000 = true := by decide +kernel
private theorem pivot17 : pivots (Q 17) 100 0 4620000 29 34 165000 = true := by decide +kernel

private theorem checkRows : ∀ r < 18, pivots (Q r) 100 0 4620000 29 34 165000 = true := by
  intro r hr
  interval_cases r
  · exact pivot0
  · exact pivot1
  · exact pivot2
  · exact pivot3
  · exact pivot4
  · exact pivot5
  · exact pivot6
  · exact pivot7
  · exact pivot8
  · exact pivot9
  · exact pivot10
  · exact pivot11
  · exact pivot12
  · exact pivot13
  · exact pivot14
  · exact pivot15
  · exact pivot16
  · exact pivot17

theorem bounds : FullBound (rate 18 100 Q) 0 (462/100000) ∧
    ShortBound (rate 18 100 Q) 29 34 (165/1000000) := by
  have hh := paths_of_checks (M := 18) (Q := Q) (by decide) checkRows
  rw [show ((0 : ℕ) : ℝ) / 1000000000 = 0 by norm_num,
      show ((4620000 : ℕ) : ℝ) / 1000000000 = (462/100000) by norm_num,
      show ((165000 : ℕ) : ℝ) / 1000000000 = (165/1000000) by norm_num] at hh
  exact hh

end OldroydBConcentration.RowP
end

-- Spine/Specialization.lean
section
namespace OldroydBConcentration
open Finset

theorem mass_total (N : ℕ) (x : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, x n * ∑ J ∈ runs N n x, energy x J) = A N x * E3 N x := by
  unfold A
  rw [sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have h : (∑ J ∈ runs N n x, energy x J) = E3 N x := by
    rw [← energy_eq N x]
    exact sum_runs N n x (fun i => (u x i)^2) (mem_Icc.mp hn).1
      (fun i hi => by simp [u, hi])
  rw [h]

end OldroydBConcentration
end

-- Spine/Universal.lean
section
/-!
When the coefficient of correlation is zero, the path estimates distinguish
runs only by their lengths and final indices. No division by mass or energy
is needed for either the concentration or the universal estimate.
-/

noncomputable section
namespace OldroydBConcentration
open Finset
open scoped Classical

/-- Shift-weighted energy on runs of at least D vertices reaching beyond Hn. -/
def longMass (N : ℕ) (x : ℕ → ℝ) (D H : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, x n * ∑ J ∈ runs N n x,
    if D ≤ J.card ∧ (∃ i ∈ J, H*n < i) then energy x J else 0

theorem longMass_le (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (D H : ℕ) :
    longMass N x D H ≤ A N x * E3 N x := by
  rw [← mass_total N x]
  unfold longMass
  refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (hx n)
  refine sum_le_sum fun J _ => ?_
  split
  · exact le_rfl
  · unfold energy
    exact sum_nonneg fun _ _ => sq_nonneg _

private theorem zero_shift_bound {p : ℕ → ℕ → ℝ} {D H : ℕ} {e d : ℝ}
    (hf : FullBound p 0 e) (hs : ShortBound p D H d)
    (N n : ℕ) (x : ℕ → ℝ) (hn : 0 < n) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) :
    weight p x n (Icc 1 N) ≤
      (1 - d) * (∑ J ∈ runs N n x, energy x J) +
      (e + d) * (∑ J ∈ runs N n x,
        if D ≤ J.card ∧ (∃ i ∈ J, H*n < i) then energy x J else 0) := by
  have hw : (∑ J ∈ runs N n x, weight p x n J) = weight p x n (Icc 1 N) :=
    sum_runs N n x (fun i => p n i * (u x i * u x (i + n))) hn
      (fun i hi => by simp [u, hi])
  rw [← hw, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun J hj => ?_
  by_cases hg : D ≤ J.card ∧ (∃ i ∈ J, H*n < i)
  · rw [if_pos hg]
    linarith only [hf N n x hn hx cut J hj]
  · rw [if_neg hg, mul_zero, add_zero]
    apply hs N n x hn hx cut J hj
    rcases lt_or_ge J.card D with hshort | hlong
    · exact Or.inl hshort
    · exact Or.inr fun i hi => le_of_not_gt fun hfar => hg ⟨hlong, i, hi, hfar⟩

/-- Both size tests are imposed on the same run. -/
theorem concentration_zero {p : ℕ → ℕ → ℝ} {D H : ℕ} {e d : ℝ}
    (hp : Allocation p) (hf : FullBound p 0 e) (hs : ShortBound p D H d)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ 2 * (1 - d) * A N x * E3 N x + 2 * (e + d) * longMass N x D H := by
  calc
    C N x ≤ 2 * ∑ n ∈ Icc 1 N, x n * weight p x n (Icc 1 N) := hp N x hx
    _ ≤ 2 * ((1 - d) * (∑ n ∈ Icc 1 N, x n * ∑ J ∈ runs N n x, energy x J) +
        (e + d) * longMass N x D H) := by
      unfold longMass
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun n hn => ?_
      have h := zero_shift_bound hf hs N n x (mem_Icc.mp hn).1 hx cut
      exact (mul_le_mul_of_nonneg_left h (hx n)).trans (le_of_eq (by ring))
    _ = _ := by
      rw [mass_total N x]
      ring

/-- Discard the run restrictions using nonnegativity of the excess coefficient. -/
theorem universal_bound {p : ℕ → ℕ → ℝ} {D H : ℕ} {e d : ℝ}
    (he : 0 ≤ e) (hd : 0 ≤ d)
    (hp : Allocation p) (hf : FullBound p 0 e) (hs : ShortBound p D H d)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ 2 * (1 + e) * A N x * E3 N x := by
  have h := concentration_zero hp hf hs N x hx cut
  have hm := mul_le_mul_of_nonneg_left (longMass_le N x hx D H) (add_nonneg he hd)
  linarith only [h, hm]

end OldroydBConcentration
end
end

-- main.lean
section
namespace OldroydBConcentration
open Finset

/-- The third estimate only tests run length and final index. -/
theorem concentration_P (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (199967/100000) * A N x * E3 N x +
      (957/100000) * longMass N x 29 34 := by
  have h := concentration_zero RowP.allocation RowP.bounds.1 RowP.bounds.2 N x hx cut
  linarith only [h]

/-- Every finite nonnegative input, including the zero sequence. -/
theorem universal (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (200924/100000) * A N x * E3 N x := by
  linarith only [concentration_P N x hx cut, longMass_le N x hx 29 34]

end OldroydBConcentration
end

/-! Arithmetic progressions forced by positive mass on long runs. -/

namespace OldroydBConcentration
open Finset
open scoped Classical

private theorem longMass_witness {N D H : ℕ} {x : ℕ → ℝ}
    (hm : longMass N x D H ≠ 0) :
    ∃ n ∈ Icc 1 N, x n ≠ 0 ∧
      ∃ J ∈ runs N n x, D ≤ J.card ∧ ∃ i ∈ J, H*n < i := by
  by_contra h
  apply hm
  unfold longMass
  apply sum_eq_zero
  intro n hn
  by_cases hn' : x n = 0
  · rw [hn', zero_mul]
  refine mul_eq_zero.mpr (Or.inr ?_)
  apply sum_eq_zero
  intro J hJ
  exact if_neg (fun hp => h ⟨n, hn, hn', J, hJ, hp⟩)

/-- The last D terms of a contributing run form a positive progression
whose step is active and whose last index exceeds H times the step. -/
theorem longMass_progression {N D H : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0)
    (hD : 0 < D) (hm : 0 < longMass N x D H) :
    ∃ n a : ℕ, 0 < n ∧ n ≤ N ∧ 0 < x n ∧ 0 < a ∧
      (∀ k < D, 0 < x (a+k*n)) ∧ H*n < a+(D-1)*n ∧ a+(D-1)*n ≤ N := by
  obtain ⟨n, hn, hxn, J, hJ, hsize, i, hi, hfar⟩ := longMass_witness hm.ne'
  obtain ⟨hnpos, hnle⟩ := mem_Icc.mp hn
  obtain ⟨b, l, hb, _, hform, hactive, _⟩ := run_spec N n x hnpos cut hJ
  rw [hform] at hsize hi
  have hlen : D ≤ l := by
    simpa only [card_range] using hsize.trans card_image_le
  obtain ⟨k, hk, hki⟩ := mem_image.mp hi
  have hklt := mem_range.mp hk
  change b + k*n = i at hki
  let a := b + (l-D)*n
  have hstep (j : ℕ) : a+j*n = b+(l-D+j)*n := by
    dsimp [a]
    rw [Nat.add_mul, Nat.add_assoc]
  have htail (j : ℕ) (hj : j < D) : 0 < x (a+j*n) := by
    rw [hstep]
    exact lt_of_le_of_ne (hx _) (hactive (l-D+j) (by omega)).symm
  refine ⟨n, a, hnpos, hnle, lt_of_le_of_ne (hx n) hxn.symm,
    by dsimp [a]; omega, htail, ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_right n (show k ≤ l-D+(D-1) by omega)
    rw [hstep]
    omega
  · by_contra! h
    exact (htail (D-1) (by omega)).ne' (cut _ h)

/-- More than 1/29 of the mass-energy product must lie on qualifying runs. -/
theorem necessary_P (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (bad : 2 * A N x * E3 N x < C N x) :
    (1/29) * A N x * E3 N x < longMass N x 29 34 := by
  linarith only [concentration_P N x hx cut, bad]

theorem sharp_of_small_P (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (small : longMass N x 29 34 ≤ (1/29) * A N x * E3 N x) :
    C N x ≤ 2 * A N x * E3 N x :=
  le_of_not_gt fun bad => (not_le_of_gt (necessary_P N x hx cut bad)) small

/-- An active step and 29 positive terms, all strictly beyond six steps.
The hypothesis is weaker than a strict violation of the conjecture. -/
theorem progression_of_excess (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0)
    (excess : (199967/100000) * A N x * E3 N x < C N x) :
    ∃ n a : ℕ, 0 < n ∧ n ≤ N ∧ 0 < x n ∧ 6*n < a ∧
      (∀ k < 29, 0 < x (a+k*n)) ∧ 34*n < a+28*n ∧ a+28*n ≤ N := by
  have hp : 0 < longMass N x 29 34 := by
    linarith only [excess, concentration_P N x hx cut]
  obtain ⟨n, a, hn, hnN, hxn, _, hpos, hfar, hlast⟩ :=
    longMass_progression hx cut (by decide : 0 < 29) hp
  exact ⟨n, a, hn, hnN, hxn, by omega, hpos, hfar, hlast⟩

end OldroydBConcentration
