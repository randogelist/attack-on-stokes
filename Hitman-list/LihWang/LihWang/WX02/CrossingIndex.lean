import LihWang.WX02.QuarterIndex
import LihWang.WX02.Spine.Crossings

namespace LihWang.WX02
variable {n : ℕ}

theorem main_few_zeros {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hA : DS A) (hm : RayMidpoints A) (hz : ¬ ThreeDriftZeros A)
    (α : ℝ) (hl : 1/2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  public_of_halfChord (ray_criterion hn hA hm (fun _ z => (hz z).elim)) α hl hu

theorem main_crossings (s : SmallReplay.Certificates)
    (T : SixReplay.TableIdentities) (hc : ResidualCrossings)
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (hA : DS A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  main_tables s.inputs T (comparisonInputs_iff_crossings.mpr hc) A hn hA α hl hu

#check crossings_of_negative
#check FourCrossings.three
#check comparisonInputs_iff_crossings
#check main_few_zeros
#check main_crossings

end LihWang.WX02
