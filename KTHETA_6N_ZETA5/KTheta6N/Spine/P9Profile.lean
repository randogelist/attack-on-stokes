import KTheta6N.Spine.P8HighCore
import KTheta6N.Spine.KThetaStage3High

/-!
Candidate bridge from the audited half-open integer prime windows to their
real endpoint inequalities.  This does not yet prove the equality with the
integer affine profile or the final high-prime comparison.
-/

namespace KTheta.Phase9.Profile

noncomputable section

/-- A strip's real affine weight on its exact half-open real interval. -/
def realStripWeight (s : KTheta.High.Strip) (n p : ℕ) : ℝ :=
  if (n : ℝ) * (s.left : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ (n : ℝ) * (s.right : ℝ) then
    (s.slope : ℝ) * (p : ℝ) + (s.intercept : ℝ) * (n : ℝ) else 0

/-- For nonnegative endpoints the floor-window test is exactly the real
half-open interval test. -/
theorem mem_floor_window_iff (x y : ℝ) (p : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ ↔ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  rw [Finset.mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff hy]

theorem stripWeight_eq_realStripWeight (s : KTheta.High.Strip) (n p : ℕ)
    (hl : 0 ≤ (s.left : ℝ)) (hr : 0 ≤ (s.right : ℝ)) :
    KTheta.Stage3.High.stripWeight s n p = realStripWeight s n p := by
  have hl' : 0 ≤ (n : ℝ) * (s.left : ℝ) := mul_nonneg (by positivity) hl
  have hr' : 0 ≤ (n : ℝ) * (s.right : ℝ) := mul_nonneg (by positivity) hr
  unfold KTheta.Stage3.High.stripWeight KTheta.Stage3.High.stripWindow realStripWeight
  simp only [mem_floor_window_iff _ _ _ hl' hr']

/-- The entire audited seven-strip profile has an equivalent expression
using real inequalities, including all boundary points. -/
theorem profileWeight_eq_real_strips (n p : ℕ) :
    KTheta.Stage3.High.profileWeight n p =
      (KTheta.High.pieces.map fun s => realStripWeight s n p).sum := by
  simp (disch := norm_num) [KTheta.Stage3.High.profileWeight, KTheta.High.pieces,
    stripWeight_eq_realStripWeight]

/-- The seven affine branches as a real-valued function. -/
def realAffine (n p : ℝ) : ℝ :=
  if 2*p ≤ 7*n then 15*p-62*n
  else if p ≤ 4*n then 5*p-27*n
  else if 2*p ≤ 9*n then 2*p-27*n
  else if p ≤ 6*n then 10*p-63*n
  else if p ≤ 7*n then 8*p-51*n
  else if p ≤ 8*n then 3*p-16*n
  else p-12*n

/-- The integer and real versions select the same affine branch. -/
theorem affine_cast (n p : ℕ) :
    (KTheta.Phase8.HighCore.affine (n : ℤ) (p : ℤ) : ℝ) = realAffine n p := by
  have h1 : (2*(p : ℤ) ≤ 7*(n : ℤ)) ↔ 2*(p : ℝ) ≤ 7*(n : ℝ) := by
    constructor <;> intro h <;> exact_mod_cast h
  have h2 : (p : ℤ) ≤ 4*(n : ℤ) ↔ (p : ℝ) ≤ 4*(n : ℝ) := by
    constructor <;> intro h <;> exact_mod_cast h
  have h3 : (2*(p : ℤ) ≤ 9*(n : ℤ)) ↔ 2*(p : ℝ) ≤ 9*(n : ℝ) := by
    constructor <;> intro h <;> exact_mod_cast h
  have h4 : (p : ℤ) ≤ 6*(n : ℤ) ↔ (p : ℝ) ≤ 6*(n : ℝ) := by
    constructor <;> intro h <;> exact_mod_cast h
  have h5 : (p : ℤ) ≤ 7*(n : ℤ) ↔ (p : ℝ) ≤ 7*(n : ℝ) := by
    constructor <;> intro h <;> exact_mod_cast h
  have h6 : (p : ℤ) ≤ 8*(n : ℤ) ↔ (p : ℝ) ≤ 8*(n : ℝ) := by
    constructor <;> intro h <;> exact_mod_cast h
  unfold KTheta.Phase8.HighCore.affine realAffine
  simp only [h1, h2, h3, h4, h5, h6]
  split_ifs <;> push_cast <;> ring

set_option maxHeartbeats 2000000 in
/-- Exact seven-strip evaluation on the high-prime window. -/
theorem profileWeight_eq_realAffine (n p : ℕ)
    (hlow : 3*(n : ℝ) < (p : ℝ))
    (hhigh : (p : ℝ) ≤ 12*(n : ℝ)) :
    KTheta.Stage3.High.profileWeight n p = realAffine n p := by
  rw [profileWeight_eq_real_strips]
  by_cases h1 : 2*(p : ℝ) ≤ 7*(n : ℝ)
  · have hstrip : (n : ℝ) * 3 < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) * (7/2) := by
      constructor <;> linarith
    simp (disch := (first | constructor <;> linarith | intro h; rcases h with ⟨a,b⟩; linarith | linarith))
      [KTheta.High.pieces, realStripWeight, realAffine, h1, hstrip] <;> ring
  · by_cases h2 : (p : ℝ) ≤ 4*(n : ℝ)
    · have hstrip : (n : ℝ) * (7/2) < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) * 4 := by
        constructor <;> linarith
      simp (disch := (first | constructor <;> linarith | intro h; rcases h with ⟨a,b⟩; linarith | linarith))
        [KTheta.High.pieces, realStripWeight, realAffine, h1, h2, hstrip] <;> ring
    · by_cases h3 : 2*(p : ℝ) ≤ 9*(n : ℝ)
      · have hstrip : (n : ℝ) * 4 < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) * (9/2) := by
          constructor <;> linarith
        simp (disch := (first | constructor <;> linarith | intro h; rcases h with ⟨a,b⟩; linarith | linarith))
          [KTheta.High.pieces, realStripWeight, realAffine, h1, h2, h3, hstrip] <;> ring
      · by_cases h4 : (p : ℝ) ≤ 6*(n : ℝ)
        · have hstrip : (n : ℝ) * (9/2) < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) * 6 := by
            constructor <;> linarith
          simp (disch := (first | constructor <;> linarith | intro h; rcases h with ⟨a,b⟩; linarith | linarith))
            [KTheta.High.pieces, realStripWeight, realAffine, h1, h2, h3, h4, hstrip] <;> ring
        · by_cases h5 : (p : ℝ) ≤ 7*(n : ℝ)
          · have hstrip : (n : ℝ) * 6 < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) * 7 := by
              constructor <;> linarith
            simp (disch := (first | constructor <;> linarith | intro h; rcases h with ⟨a,b⟩; linarith | linarith))
              [KTheta.High.pieces, realStripWeight, realAffine, h1, h2, h3, h4, h5, hstrip] <;> ring
          · by_cases h6 : (p : ℝ) ≤ 8*(n : ℝ)
            · have hstrip : (n : ℝ) * 7 < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) * 8 := by
                constructor <;> linarith
              simp (disch := (first | constructor <;> linarith | intro h; rcases h with ⟨a,b⟩; linarith | linarith))
                [KTheta.High.pieces, realStripWeight, realAffine, h1, h2, h3, h4, h5, h6, hstrip] <;> ring
            · have hstrip : (n : ℝ) * 8 < (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ) * 12 := by
                constructor <;> linarith
              simp (disch := (first | constructor <;> linarith | intro h; rcases h with ⟨a,b⟩; linarith | linarith))
                [KTheta.High.pieces, realStripWeight, realAffine, h1, h2, h3, h4, h5, h6, hstrip] <;> ring

end
end KTheta.Phase9.Profile
