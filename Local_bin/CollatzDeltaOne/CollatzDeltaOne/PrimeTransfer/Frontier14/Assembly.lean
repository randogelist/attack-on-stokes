import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixPredict
import CollatzDeltaOne.PrimeTransfer.Prices.SourceProof

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open CollatzAP

/-- Credit is measured at the sources. The suffix has not been applied. -/
def credit (S : Finset ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ y ∈ S, (3^531 * W y) * (y:ℝ)⁻¹

/-- The suffix witness need only give the two properties used in the
mass and height calculations. Other properties can be used in visits. -/
structure Plan (u l : ℕ) where
  S : Finset ℕ
  E : Finset ℕ
  band : Band S (2^14233)
  ceiling : ∀ y ∈ S, y < 2^14274
  pool : Pool
  suffix : ℕ → ℕ
  ends : ∀ x : ℕ, 0 < x → ¬ 3 ∣ x → x % 3^2091 ∉ E →
    orbit l (suffix x) = x ∧ Inverse.odds l (suffix x) = 531

namespace Plan
variable {u l : ℕ} (a : Plan u l)

def book := (a.pool.select a.S a.E u).choose

theorem selected : a.book.Safe a.E ∧ a.book.mass = a.pool.best a.E u ∧
    ∀ y ∈ a.S, ∀ i ∈ a.book.codes y, Limits u (a.book.code y i) :=
  (a.pool.select a.S a.E u).choose_spec

def target (y i : ℕ) := a.suffix (a.book.stop y i)
def row (y : ℕ) := (a.book.codes y).image (a.target y)
def receivers := a.S.biUnion a.row
def value := credit a.S (a.pool.best a.E u) / 2^l

theorem member {t : ℕ} (ht : t ∈ a.receivers) :
    ∃ y ∈ a.S, ∃ i ∈ a.book.codes y, a.target y i = t := by
  obtain ⟨y,hy,hr⟩ := mem_biUnion.mp ht
  obtain ⟨i,hi,e⟩ := mem_image.mp hr
  exact ⟨y,hy,i,hi,e⟩

theorem trace {y i : ℕ} (hy : y ∈ a.S) (hi : i ∈ a.book.codes y) :
    orbit l (a.target y i) = a.book.stop y i ∧ Inverse.odds l (a.target y i) = 531 := by
  obtain ⟨hp,hu,ho⟩ := a.selected.1 y hy i hi
  exact a.ends _ hp hu ho

theorem heights (t : ℕ) (ht : t ∈ a.receivers) :
    2^(31452+(l+14233)) ≤ t ∧ t < 2^((u+31508)+(l+14274)) := by
  obtain ⟨y,hy,i,hi,rfl⟩ := a.member ht
  obtain ⟨he,hm⟩ := a.trace hy hi
  exact a.book.window hy hi (a.band.high y hy) (a.ceiling y hy) (a.selected.2.2 y hy i hi) he hm

theorem identify {y z i j k : ℕ} (hy : y ∈ a.S) (hi : i ∈ a.book.codes y)
    (hz : z ∈ a.S) (hj : j ∈ a.book.codes z)
    (he : orbit k (a.target y i) = a.target z j) : y = z ∧ i = j :=
  a.book.unique a.band.terminal hy hi hz hj (a.trace hy hi).1 (a.trace hz hj).1 he

theorem separate (t : ℕ) (ht : t ∈ a.receivers) (s : ℕ) (hs : s ∈ a.receivers)
    (k : ℕ) (he : orbit k t = s) : t = s := by
  obtain ⟨y,hy,i,hi,rfl⟩ := a.member ht
  obtain ⟨z,hz,j,hj,rfl⟩ := a.member hs
  obtain ⟨ey,ei⟩ := a.identify hy hi hz hj he
  rw [ey,ei]

theorem disjoint : Set.PairwiseDisjoint (↑a.S : Set ℕ) a.row := by
  intro y hy z hz hne
  apply Finset.disjoint_left.mpr
  intro t ht hs
  obtain ⟨i,hi,he⟩ := mem_image.mp ht
  obtain ⟨j,hj,hf⟩ := mem_image.mp hs
  exact hne (a.identify (k := 0) hy hi hz hj (he.trans hf.symm)).1

theorem per_word {y i : ℕ} (hy : y ∈ a.S) (hi : i ∈ a.book.codes y) :
    (3^531 * weight (a.book.code y i)) * (y:ℝ)⁻¹ ≤ 2^l * (a.target y i:ℝ)⁻¹ := by
  have hp : (0:ℝ) < y := Nat.cast_pos.mpr ((Nat.two_pow_pos _).trans_le (a.band.high y hy))
  have hr : a.target y i ∈ a.receivers :=
    mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨i,hi,rfl⟩⟩
  have ht : (0:ℝ) < a.target y i :=
    Nat.cast_pos.mpr ((Nat.two_pow_pos _).trans_le (a.heights _ hr).1)
  obtain ⟨he,hm⟩ := a.trace hy hi
  obtain ⟨o,ho,_,ha⟩ := a.book.combined hy hi he hm
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hp ht]
  exact (le_add_of_nonneg_right ho).trans_eq ha

theorem mass : a.value ≤ Prices.reciprocal a.receivers := by
  rw [value, ← a.selected.2.1, div_le_iff₀ (by positivity), mul_comm (Prices.reciprocal _)]
  unfold credit Prices.reciprocal receivers
  rw [sum_biUnion a.disjoint, mul_sum]
  apply sum_le_sum
  intro y hy
  have hinj : Set.InjOn (a.target y) (↑(a.book.codes y) : Set ℕ) :=
    fun _ hi _ hj he => (a.identify (k := 0) hy hi hy hj he).2
  unfold row Book.mass
  rw [sum_image hinj, mul_sum, sum_mul, mul_sum]
  exact sum_le_sum fun i hi => a.per_word hy hi

/-- The prefilter is an exact replacement on this band. A certificate
can bound the score on smaller feasible subfamilies via Pool.lower. -/
theorem screened : a.value =
    credit a.S (fun y => optimum (a.pool.prefilter a.E u y) (a.pool.word y)) / 2^l := by
  unfold value credit
  congr 1
  apply sum_congr rfl
  intro y hy
  have hh : 2^6882 ≤ y :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 6882 ≤ 14233)).trans
      (a.band.high y hy)
  rw [a.pool.best_prefilter a.E u hh]

/-- Supply local estimates on winning or feasible pools without evaluating
the maximum on the entire input set. -/
theorem lower {W : ℕ → ℝ} (h : ∀ y ∈ a.S, W y ≤ a.pool.best a.E u y) :
    credit a.S W / 2^l ≤ a.value := by
  unfold value credit
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h y hy) (by positivity)) (by positivity)

end Plan

/-- Share the existing accelerated-clock proof when building a ridge. -/
theorem of_clocks {S : Finset ℕ} {U : ℕ → ℕ} (ha : Prices.SourceProof.Acceleration U)
    (high : ∀ y ∈ S, 2^14233 ≤ y) (ho : ∀ y ∈ S, Odd y)
    (hc : ∀ y ∈ S, (∃ j ≤ 135040, U^[j] y = 1) ∧ ∀ j : ℕ, 0 < j → U^[j] y < 2^14233) :
    Band S (2^14233) ∧ ∀ y ∈ S, hit y := by
  have h (y : ℕ) (hy : y ∈ S) :=
    Prices.SourceProof.terminal_clocks ha (ho y hy) (hc y hy)
  refine ⟨⟨high,?_,fun y hy => (h y hy).2⟩,fun y hy => (h y hy).1⟩
  intro y hy
  obtain ⟨k,hk⟩ := ho y hy
  omega

/-- On the explicit sample, the existing endpoint covers the high band
and all of the first 746 steps. Only the later odd returns are needed. -/
theorem sample_band
    (late : ∀ y ∈ Prices.SourceProof.sampleSet, ∀ k : ℕ, 746 < k →
      orbit k y % 2 = 1 → orbit k y < 2^14233) :
    Band Prices.SourceProof.sampleSet (2^14233) ∧
      ∀ y ∈ Prices.SourceProof.sampleSet, y < 2^14274 := by
  refine ⟨⟨fun y hy => (Prices.SourceProof.sample_high y hy).1,
    fun y hy => (Prices.SourceProof.sample_high y hy).2,?_⟩,?_⟩
  · intro y hy k hk ho
    rcases le_or_gt k 746 with h | h
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
      exact (Prices.SourceProof.sample_prefix n (mem_range.mp hn) k hk h ho).2
    · exact late y hy k h ho
  · intro y hy
    exact (Prices.SourceProof.sample_size y hy).2.trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by decide : 14234 < 14274))

end CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
end
