import KTheta6N.Spine.KThetaAnalyticCore

/-! ## Real meaning of elementary enclosure operations -/

/- Append after the definitions of KTheta.Analytic. -/
namespace KTheta.Analytic.BoxSound

/-- A valid box contains x after multiplication by the positive grid scale. -/
def Encloses (b : Box) (x : ℝ) : Prop :=
  b.ok = true ∧ (b.lo : ℝ) ≤ x * (scale : ℝ) ∧ x * (scale : ℝ) ≤ (b.hi : ℝ)

theorem grid_pos : 0 < (scale : ℝ) := by norm_num [scale]

theorem whole_encloses (a : Int) : Encloses (whole a) (a : ℝ) := by
  simp [Encloses, whole, Int.cast_mul]

theorem add_encloses {a b : Box} {x y : ℝ} (hx : Encloses a x) (hy : Encloses b y) :
    Encloses (a + b) (x + y) := by
  rcases hx with ⟨ha, hxl, hxu⟩
  rcases hy with ⟨hb, hyl, hyu⟩
  refine ⟨?_, ?_, ?_⟩
  · change (a.ok && b.ok) = true
    simp [ha, hb]
  · change ((a.lo + b.lo : Int) : ℝ) ≤ (x + y) * (scale : ℝ)
    simpa only [Int.cast_add, add_mul] using
      (add_le_add hxl hyl : (a.lo : ℝ) + (b.lo : ℝ) ≤
        x * (scale : ℝ) + y * (scale : ℝ))
  · change (x + y) * (scale : ℝ) ≤ ((a.hi + b.hi : Int) : ℝ)
    simpa only [Int.cast_add, add_mul] using
      (add_le_add hxu hyu : x * (scale : ℝ) + y * (scale : ℝ) ≤
        (a.hi : ℝ) + (b.hi : ℝ))

theorem neg_encloses {a : Box} {x : ℝ} (hx : Encloses a x) :
    Encloses (-a) (-x) := by
  rcases hx with ⟨ha, hxl, hxu⟩
  refine ⟨ha, ?_, ?_⟩
  · change ((-a.hi : Int) : ℝ) ≤ -x * (scale : ℝ)
    simpa only [Int.cast_neg, neg_mul] using neg_le_neg hxu
  · change -x * (scale : ℝ) ≤ ((-a.lo : Int) : ℝ)
    simpa only [Int.cast_neg, neg_mul] using neg_le_neg hxl

theorem sub_encloses {a b : Box} {x y : ℝ} (hx : Encloses a x) (hy : Encloses b y) :
    Encloses (a - b) (x - y) := by
  change Encloses (a + (-b)) (x - y)
  rw [sub_eq_add_neg]
  exact add_encloses hx (neg_encloses hy)

/-- Both strict analytic gates in the checker have denominator 100. -/
theorem hundredths_cap {b : Box} {x : ℝ} (numerator : Int)
    (hx : Encloses b x) (cap : 100 * b.hi < numerator * scale) :
    x < (numerator : ℝ) / 100 := by
  have hxu : x * (scale : ℝ) ≤ (b.hi : ℝ) := hx.2.2
  have hcap : (100 : ℝ) * (b.hi : ℝ) < (numerator : ℝ) * (scale : ℝ) := by
    exact_mod_cast cap
  norm_num [scale] at hxu hcap ⊢
  linarith

theorem tangent_cap {b : Box} {x : ℝ} (hx : Encloses b x)
    (h : 100 * b.hi < -157 * scale) : x < (-157 : ℝ) / 100 := by
  simpa using hundredths_cap (-157) hx h

theorem energy_cap {b : Box} {x : ℝ} (hx : Encloses b x)
    (h : 100 * b.hi < -61 * scale) : x < (-61 : ℝ) / 100 := by
  simpa using hundredths_cap (-61) hx h

/-- The executable energy gate supplies the integer inequality needed by
the real cap, for every raw mass vector. -/
theorem energy_of_gate {masses : List Int} {energy : ℝ}
    (hx : Encloses (energyBoundAt masses) energy)
    (hg : energyGateAt masses = true) : energy < (-61 : ℝ) / 100 := by
  apply energy_cap hx
  simp [energyGateAt] at hg
  simpa only [neg_mul] using hg.2

end KTheta.Analytic.BoxSound
