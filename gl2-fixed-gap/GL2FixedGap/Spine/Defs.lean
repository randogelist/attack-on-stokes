import GL2RankinSelbergProducts.main

/-! The two signals are computed from the squared absolute traces.
Only the bounded indicators will be restricted to first powers. -/
set_option autoImplicit false
noncomputable section
namespace GL2FixedGap
open GL2Improvement

def totalHit (t x y : ℝ) : ℝ :=
  if t < |Real.sqrt x - Real.sqrt y| then 1 else 0

def dirHit (t x y : ℝ) : ℝ :=
  if t < Real.sqrt x - Real.sqrt y then 1 else 0

def negDisc (A B C D : ℝ) : ℝ :=
  4*B^3*D + 4*A*C^3 + 27*A^2*D^2 - 18*A*B*C*D - B^2*C^2

/-- Raw moments common to both branches. The final mixed moment depends
on fourth-lift agreement and is deliberately separate. -/
structure Raw {ι : Type*} (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ) (x y : ι → ℝ) : Prop where
  mass : Moment M (fun _ => 1) 1
  x1 : Moment M x 1
  x2 : Moment M (fun i => x i ^ 2) 2
  x3 : Moment M (fun i => x i ^ 3) 5
  x4 : Moment M (fun i => x i ^ 4) 14
  y1 : Moment M y 1
  y2 : Moment M (fun i => y i ^ 2) 2
  y3 : Moment M (fun i => y i ^ 3) 5
  y4 : Moment M (fun i => y i ^ 4) 14
  xy : Moment M (fun i => x i * y i) 1
  x2y : Moment M (fun i => x i ^ 2 * y i) 2
  xy2 : Moment M (fun i => x i * y i ^ 2) 2

end GL2FixedGap
end
