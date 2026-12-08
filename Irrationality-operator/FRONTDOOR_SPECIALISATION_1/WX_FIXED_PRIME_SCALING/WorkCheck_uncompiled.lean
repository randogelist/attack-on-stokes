import FRONTDOOR_SPECIALISATION_1.WX_FIXED_PRIME_SCALING.«main-endpoints».Endpoint_uncompiled

/-!
WX03 standalone public interface work check.

Only the public facade is imported. These examples exercise the exact dependent
record, its four proof projections and the quantitative rank readout.
The examples require the actual WX01 and WX02 inputs. They do not prove
that these input types are inhabited.

Prepared source. Run only on an explicitly assigned native E worker.
-/

noncomputable section
open Filter
open scoped Topology

namespace NumberTheory.FrontdoorSpecialisation1

#check wxFixedPrimeScaling_of_kreinRank
#check wxFixedPrimeScaling_rank_lower

section
variable (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
variable (W2 : WX_KREIN_PADIC_INTERSECTION P W1)
variable (p : PrimeIndex P) (n : ℕ)

example : WX_FIXED_PRIME_SCALING P W1 W2 :=
  (wxFixedPrimeScaling_of_kreinRank P W1 W2)

example : (wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation p n =
    Classical.choose (W2.rank_lower p) + n + 2 := rfl

example : 0 < (wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation p n :=
  (wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation_pos p n

example : Tendsto ((wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation p) atTop atTop :=
  (wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation_tendsto p

example : 0 < W2.dimension p ((wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation p n) :=
  (wxFixedPrimeScaling_of_kreinRank P W1 W2).dimension_pos p n

example : Tendsto (fun j => W2.dimension p ((wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation p j)) atTop atTop :=
  (wxFixedPrimeScaling_of_kreinRank P W1 W2).dimension_tendsto p

example : W2.kappa p * ((7 * (wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation p n : ℕ) : ℝ) ≤
    (W2.dimension p ((wxFixedPrimeScaling_of_kreinRank P W1 W2).truncation p n) : ℝ) :=
  wxFixedPrimeScaling_rank_lower P W1 W2 p n

end
section
variable (P : PrimeFamily)
variable (W2 : WX_KREIN_PADIC_INTERSECTION P (WX01.constructed P))
variable (p : PrimeIndex P) (n : ℕ)

#check wxFixedPrimeScaling_of_constructedResidue
#check wxFixedPrimeScaling_constructed_rank_loss
#check wxFixedPrimeScaling_constructed_linear_lower
#check wxFixedPrimeScaling_constructed_degree_bound

example : WX_FIXED_PRIME_SCALING P (WX01.constructed P) W2 :=
  wxFixedPrimeScaling_of_constructedResidue P W2

example : (wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n =
    2 * p.val + n + 2 := rfl

example :
    (wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n - p.val ≤
      W2.dimension p ((wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n) :=
  wxFixedPrimeScaling_constructed_rank_loss P W2 p n

example : p.val + n + 2 ≤
    W2.dimension p ((wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n) :=
  wxFixedPrimeScaling_constructed_linear_lower P W2 p n

example : 7 * (wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n ≤
    14 * W2.dimension p
      ((wxFixedPrimeScaling_of_constructedResidue P W2).truncation p n) :=
  wxFixedPrimeScaling_constructed_degree_bound P W2 p n

end

end NumberTheory.FrontdoorSpecialisation1
