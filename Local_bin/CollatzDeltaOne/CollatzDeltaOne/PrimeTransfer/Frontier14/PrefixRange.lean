import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixBook
import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixHeight

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open CollatzAP

/-- Only per-word stage limits are relevant. -/
structure Limits (u : ℕ) (w : List ℕ) : Prop where
  count : marks w ≤ 6881
  lo : 1 ≤ 2^u * 3^20410 * weight w
  hi : 3^20410 * weight w ≤ 2^55

variable {S : Finset ℕ}

/-- Cut only once on the combined path. The existing spine supplies
both the exponent and the slope at the cut. The remaining estimate
controls the translation needed for the receiver height. -/
theorem Book.combined (p : Book S) {y i l t : ℕ}
    (hy : y ∈ S) (hi : i ∈ p.codes y)
    (ht : orbit l t = p.stop y i) (hm : Inverse.odds l t = 531) :
    ∃ o : ℝ, 0 ≤ o ∧ o ≤ 2^l * (2^(marks (p.code y i)+531)-1) ∧
      (3^531 * weight (p.code y i))*(t:ℝ) + o = 2^l * (y:ℝ) := by
  let n := p.depth y i
  have he : orbit (n+l) t = y := by
    rw [orbit_add, ht]
    exact p.lands y hy i hi
  have hw : weight (invWord t (n+l)) = weight (p.code y i) * (3^531 / 2^l) := by
    rw [weight_eq, Inverse.factor_cut, ht, Book.code, weight_eq, Inverse.factor l t, hm]
  have hc : marks (invWord t (n+l)) = marks (p.code y i) + 531 := by
    rw [mark_count, Inverse.odds_cut, ht, hm, Book.code, mark_count]
  have hb := offset_le (invWord_binary t (n+l))
  rw [hc] at hb
  refine ⟨2^l * offset (invWord t (n+l)), mul_nonneg (by positivity) (offset_nonneg _),
    mul_le_mul_of_nonneg_left hb (by positivity), ?_⟩
  have ha := affine t (n+l)
  rw [he, hw] at ha
  rw [ha, mul_add]
  have scale : (2:ℝ)^l * (3^531 / 2^l) = 3^531 := by
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^l ≠ 0)]
  apply congrArg (fun z : ℝ => z + 2^l * offset (invWord t (n+l)))
  calc
    _ = (2^l * (3^531 / 2^l)) * weight (p.code y i) * (t:ℝ) := by rw [scale]
    _ = _ := by ac_rfl

theorem Book.window (p : Book S) {y i t l u : ℕ}
    (hy : y ∈ S) (hi : i ∈ p.codes y) (hs : 2^14233 ≤ y) (hu : y < 2^14274)
    (hw : Limits u (p.code y i)) (ht : orbit l t = p.stop y i) (hm : Inverse.odds l t = 531) :
    2^(31452+(l+14233)) ≤ t ∧ t < 2^((u+31508)+(l+14274)) := by
  obtain ⟨o,ho,hb,ha⟩ := p.combined hy hi ht hm
  exact height hs hu hw.count hw.lo hw.hi ho hb ha

end CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
end
