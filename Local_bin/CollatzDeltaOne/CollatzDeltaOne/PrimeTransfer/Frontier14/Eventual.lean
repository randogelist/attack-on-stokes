import CollatzDeltaOne.PrimeTransfer.Frontier14.Pieces
import CollatzDeltaOne.PrimeTransfer.Frontier14.Assembly
import CollatzDeltaOne.PrimeTransfer.Frontier14.Arithmetic
import CollatzDeltaOne.PrimeTransfer.Prices.Starts
import CollatzDeltaOne.Spine.Crossing

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Eventual
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open CollatzAP

abbrev Plan := Prefix.Plan 287 16961

/-- Only the envelope comparison and its new numerical threshold
are needed from the price computation. The convex estimate is imported. -/
theorem yield_of_layers {ι : Type*} (I : Finset ι) (w u v b : ι → ℝ)
    {s X H : ℝ} (hs : 0 < s) (hX : X = s*H)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hv : ∀ i ∈ I, 0 < v i) (hb : ∀ i ∈ I, 1 ≤ b i * (v i)^32)
    (hH : ∑ i ∈ I, w i * v i ≤ H) (hU : X ≤ ∑ i ∈ I, w i * u i)
    (hy : sourceYield ≤ X*s^32) (a : Plan) (bid : ℕ → ℝ)
    (h : ∑ i ∈ I, w i * (b i * (u i)^33) ≤ ∑ y ∈ a.S, Prices.sourceMass y * bid y) :
    sourceYield ≤ ∑ y ∈ a.S, Prices.sourceMass y * bid y :=
  (hy.trans (Prices.layers I w u v b hs hX hw hu hv hb hH hU)).trans h

/-- Any lower price certificate for the optimum suffices. -/
theorem funded (a : Plan) (bid : ℕ → ℝ)
    (hy : sourceYield ≤ ∑ y ∈ a.S, Prices.sourceMass y * bid y)
    (hb : ∀ y ∈ a.S, bid y ≤ priceCap * a.pool.best a.E 287 y) :
    sourceYield * 3^531 / routeCost ≤ a.value := by
  have ha : sourceYield * 3^531 ≤ (2^753 * priceCap) * Prefix.credit a.S (a.pool.best a.E 287) := by
    refine (mul_le_mul_of_nonneg_right hy (by positivity : (0:ℝ) ≤ 3^531)).trans ?_
    unfold Prefix.credit
    rw [sum_mul, mul_sum]
    apply sum_le_sum
    intro y h
    calc
      _ ≤ Prices.sourceMass y * (priceCap * a.pool.best a.E 287 y) * 3^531 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb y h)
          (by unfold Prices.sourceMass; positivity)) (by positivity)
      _ = _ := by rw [Prices.sourceMass, div_eq_mul_inv]; ac_rfl
  rw [Prefix.Plan.value, div_le_div_iff₀ cost_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 2^16961)).trans_eq
    (by rw [routeCost, pow_add]; ac_rfl)

def reaches (x t : ℕ) : Prop := ∃ k, orbit k x = t

/-- The witness sets may depend on the receiver and on the window. -/
def Visits (a : Plan) : Prop :=
  ∀ t ∈ a.receivers, 2^62646 ≤ t → t < 2^63030 →
    ∀ᶠ j : ℕ in atTop, ∃ U : Finset ℕ,
      visitRate * (t:ℝ)⁻¹ / (3*2^65) ≤ Prices.reciprocal U ∧
        ∀ x ∈ U, reaches x t ∧ x % 2 = 1 ∧
          2*(Prices.left j + 1) < x ∧ x ≤ 2*(Prices.right j + 1)

/-- This can also be supplied as a sum of the actual affine weights. -/
theorem local_credit {t : ℕ} (ht : 0 < t) (U : Finset ℕ) (w : ℕ → ℝ)
    (hv : visitRate ≤ (3 * 2^65) * ∑ x ∈ U, w x)
    (hc : ∀ x ∈ U, 0 < x ∧ w x * x ≤ (t:ℝ)) :
    visitRate * (t:ℝ)⁻¹ / (3*2^65) ≤ Prices.reciprocal U := by
  have hm : visitRate / (3*2^65) ≤ ∑ x ∈ U, w x :=
    (div_le_iff₀ (by positivity)).mpr (hv.trans_eq (mul_comm _ _))
  rw [show visitRate * (t:ℝ)⁻¹ / (3*2^65) = visitRate / (3*2^65) * (t:ℝ)⁻¹ by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (t:ℝ)⁻¹)).trans ?_
  rw [sum_mul]
  unfold Prices.reciprocal
  apply sum_le_sum
  intro x hx
  obtain ⟨hp,hw⟩ := hc x hx
  rw [← div_eq_mul_inv, ← one_div (x:ℝ),
    div_le_div_iff₀ (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hp), one_mul]
  exact hw

private theorem pull {x t : ℕ} (he : reaches x t) (hh : hit t) : hit x := by
  obtain ⟨k,rfl⟩ := he
  induction k with
  | zero => exact hh
  | succ k ih => exact ih ((hit_step _).mp hh)

theorem window (a : Plan) (hs : ∀ y ∈ a.S, hit y) (hv : Visits a) :
    ∀ᶠ j in atTop, visitRate * Prices.reciprocal a.receivers / (3*2^65) ≤ Prices.window j := by
  classical
  have hh (t : ℕ) (ht : t ∈ a.receivers) : hit t := by
    obtain ⟨y,hy,i,hi,rfl⟩ := a.member ht
    exact pull ⟨16961,(a.trace hy hi).1⟩ (pull ⟨a.book.depth y i, a.book.lands y hy i hi⟩ (hs y hy))
  have hall : ∀ᶠ j : ℕ in atTop, ∀ t ∈ a.receivers, ∃ U : Finset ℕ,
      visitRate * (t:ℝ)⁻¹ / (3*2^65) ≤ Prices.reciprocal U ∧
        ∀ x ∈ U, reaches x t ∧ x % 2 = 1 ∧
          2*(Prices.left j + 1) < x ∧ x ≤ 2*(Prices.right j + 1) := by
    rw [eventually_all_finset]
    intro t ht
    exact hv t ht (a.heights t ht).1 (a.heights t ht).2
  filter_upwards [hall] with j hj
  choose! U hm hu using hj
  have hd := disjoint_pieces a.separate U (fun t ht x hx => (hu t ht x hx).1)
  refine le_trans ?_ (Prices.starts_le_window j (a.receivers.biUnion U) ?_)
  · unfold Prices.reciprocal
    rw [sum_biUnion hd, mul_sum, sum_div]
    exact sum_le_sum hm
  · intro x hx
    obtain ⟨t,ht,hu'⟩ := mem_biUnion.mp hx
    have h := hu t ht x hu'
    exact ⟨pull h.1 (hh t ht),h.2⟩

/-- Source prices and visit sets are independent inputs. Their common
receivers, disjointness and ordinary success follow from the plan. -/
theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) (a : Plan)
    (hs : ∀ y ∈ a.S, hit y)
    (hm : sourceYield * 3^531 / routeCost ≤ a.value) (hv : Visits a) :
    floor14 < δ := by
  have hδ : 0 ≤ δ := ge_of_tendsto hd (Eventually.of_forall fun n => by unfold share; positivity)
  have hw := Prices.of_window hd hδ (window a hs hv)
  have hmid := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hm.trans a.mass) visit_pos.le) (by positivity : (0:ℝ) ≤ 3*2^65)
  have hlt := (normalized.trans_le hmid).trans_le hw
  by_contra! hle
  exact hlt.not_ge (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hle (by norm_num)) (by norm_num [Prices.width]))

end CollatzDeltaOne.PrimeTransfer.Frontier14.Eventual
end
