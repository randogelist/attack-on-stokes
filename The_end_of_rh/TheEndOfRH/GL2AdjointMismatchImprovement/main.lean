import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Local
import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Probability
import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Scalar
import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Tail
import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Summation

/-! GL₂ adjoint mismatch improvement. The modeled application has inequivalent
adjoints. Here s expresses equality of the normalized fourth lifts.
All inputs are parameters. There is no assumption of a density bound. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement
open Filter Places
open scoped Topology

theorem BX02 {ι : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {x y : ι → ℝ} {s : Prop}
    (A : PairingData x y M s) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    GramAt (intervalMean M a b) x y s :=
  A.gram.interval ha hab

theorem BX06 :
    bound ≤ Probability.rho ∧ Probability.rho < 272159131095802 / 1000000000000000 :=
  Probability.BX06

variable {V : Type*} (R : Places V) {x y : V × ℕ → ℝ} {s : Prop}

/-- For d = false count all first powers. For d = true restrict the numerator
to degree-one places. In both cases the denominator counts all finite places.
The equal-lift branch also specifies both strict directional limits. -/
theorem GL2_ABSOLUTE_MISMATCH_NATURAL
    (H : TraceLaws x y s) (A : PairingData x y R.mean s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (F : R.CountInputs a b) (d : Bool) :
    Conclusion atTop s (R.proportion d a b (disc x y))
      (R.proportion d a b (lead x y)) (R.proportion d a b (lead y x)) := by
  have G := BX02 A ha hab
  have P := R.interval_positive hab
  exact compare H G P (transport_id P G.unitMass (R.count_error ha hab F G.unitMass d))

/-- The arithmetic tail estimate suffices even for a = 0. -/
theorem BX07 (H : TraceLaws x y s) (A : PairingData x y R.mean s)
    (F : R.PowerBound) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (d : Bool) :
    Conclusion atTop s (R.proportion d a b (disc x y))
      (R.proportion d a b (lead x y)) (R.proportion d a b (lead y x)) :=
  GL2_ABSOLUTE_MISMATCH_NATURAL R H A ha hab
    (R.counts_of_tail A.gram ha hab (F.tail ha hab)) d

theorem BX07_splitting (H : TraceLaws x y s) (A : PairingData x y R.mean s)
    {k : ℕ} (S : R.Splitting k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (d : Bool) :
    Conclusion atTop s (R.proportion d a b (disc x y))
      (R.proportion d a b (lead x y)) (R.proportion d a b (lead y x)) :=
  BX07 R H A S.powerBound ha hab d

theorem BX07_window (H : TraceLaws x y s) (A : PairingData x y R.mean s)
    (B : R.SummationInputs atTop R.harmonicWeight) :
    Conclusion atTop s (weighted R.harmonicWeight (disc x y))
      (weighted R.harmonicWeight (lead x y)) (weighted R.harmonicWeight (lead y x)) :=
  compare H A.gram R.positive (B.transfer A.gram.unitMass)

theorem BX07_dirichlet (H : TraceLaws x y s) (A : PairingData x y R.mean s)
    (B : R.SummationInputs (𝓝[>] (1:ℝ)) R.dirichletWeight) :
    Conclusion (𝓝[>] (1:ℝ)) s (weighted R.dirichletWeight (disc x y))
      (weighted R.dirichletWeight (lead x y)) (weighted R.dirichletWeight (lead y x)) :=
  compare H A.gram R.positive (B.transfer A.gram.unitMass)

/-- Local Satake specialization with finite splitting over rational primes.
At n = 0 the rows are the squared absolute Hecke eigenvalues. -/
theorem GL2_ABSOLUTE_MISMATCH_SATAKE (P Q : V → SatakePair)
    (matchFourth : s → ∀ v (n : ℕ), 0 < n → (P v).fourthAt n = (Q v).fourthAt n)
    (A : PairingData (satakeRows P) (satakeRows Q) R.mean s)
    {k : ℕ} (S : R.Splitting k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (d : Bool) :
    Conclusion atTop s (R.proportion d a b (disc (satakeRows P) (satakeRows Q)))
      (R.proportion d a b (lead (satakeRows P) (satakeRows Q)))
      (R.proportion d a b (lead (satakeRows Q) (satakeRows P))) :=
  BX07_splitting R (satakeTraceLaws P Q matchFourth) A S ha hab d

end GL2Improvement
end
