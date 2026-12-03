import SemiNativeGRH

example (j : ℕ) (hj : 3 ≤ j) :
    NativeGRHCyclotomic.ProductLower j.factorial ((1 / 2 : ℝ) + 1 / (2 * (j : ℝ))) :=
  SemiNativeGRH.factorialProductLower j hj

#print axioms SemiNativeGRH.factorialProductLower
