import PCD.Q3Defs

namespace PCD

noncomputable section

/-- Continuous-transition Bethe bond activity, used only for q=1 or q=2. -/
def vB12 (d q : Nat) : ℝ :=
  (q : ℝ) / (2 * ((d - 1 : Nat) : ℝ))

/-- The tree transmission coordinate on the q=1,2 branch. -/
def tB12 (d : Nat) : ℝ :=
  1 / (2 * (d : ℝ) - 1)

/-- The ratio tB12(d)/tB12(2), in simplified rational form. -/
def tRatio12 (d : Nat) : ℝ :=
  3 / (2 * (d : ℝ) - 1)

/-- For q=1,2 this equals log(sqrt(q)/(q/2)), the planar odds correction.
This specialized definition has no claimed meaning for other q. -/
def deltaPlanar12 (q : Nat) : ℝ :=
  Real.log 2 / (q : ℝ)

/-- The same dimension multiplicity and fourth-power transport as the q=3 model. -/
def deltaSquare12 (d q : Nat) : ℝ :=
  ((d - 1 : Nat) : ℝ) * deltaPlanar12 q * (tRatio12 d) ^ 4

/-- Square-loop corrected activity for q=1,2. -/
def vSquare12 (d q : Nat) : ℝ :=
  vB12 d q * Real.exp (deltaSquare12 d q)

/-- The q=1,2 model in FK p-coordinates; an analytic model, not an identification
with an infinite-lattice physical threshold. -/
def pSquare12 (d q : Nat) : ℝ :=
  vSquare12 d q / (1 + vSquare12 d q)

end
end PCD
