import FRONTIER_PRIME.Euler.IdealFrames
import FRONTIER_PRIME.Euler.TraceIntegrable
import FRONTIER_PRIME.Euler.DualClass

/-! Only the unscaled lengths and the trace-dual lattice chart are needed.
All logarithmic scales and analytic interchanges are consequences. -/
namespace FrontierPrime.Expanded
open NumberField MeasureTheory TheEndOfRH
open NumberField.Units.dirichletUnitTheorem
attribute [local instance] kFieldNumberField
set_option autoImplicit false
noncomputable section

namespace IdealOrbit

variable (K : Type) [Field K] [NumberField K]

theorem square_dilation (z : PlaceVector K) (a : ℝ) :
    minkowskiSquare (placeVector (fun _ : InfinitePlace K => a) + z) =
      Real.exp (2*a) * minkowskiSquare z := by
  simp only [minkowskiSquare, placeVector, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    mul_add, Real.exp_add, ← Finset.mul_sum]
  ring

abbrev ClassFrames := ClassGroup (𝓞 K) → logSpace K → LatticeFrame (Coord K)

def baseLengths (δ : ℝ) (A : ClassFrames K) : Prop :=
  ∀ y C (n : NZ (Coord K)), minkowskiSquare (archChart K (0,y) + latticeLog K C δ n) =
    ‖A C y (fun i => (n.val i : ℝ))‖^2

theorem lengths_of_base (δ : ℝ) (A : ClassFrames K) (hv : baseLengths K δ A) :
    frameLengths K δ A := by
  intro t y C n
  have he : archChart K (t,y) = archChart K (t,0) + archChart K (0,y) := by
    rw [← map_add]
    simp
  rw [he, add_assoc, archChart_real, square_dilation, hv y C n, scaleFrame_apply,
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, card_coord K, mul_pow, two_mul,
    Real.exp_add, sq (Real.exp _)]

def pairedFrames (A : ClassFrames K) : Prop :=
  ∀ C y, ∃ B : LatticeFrame (Coord K), LatticePair (A C y) B 1 ∧
    ∃ p : Equiv.Perm (Coord K → ℤ), ∀ z : Coord K → ℤ,
      ‖B (fun i => (z i : ℝ))‖ =
      ‖A (dualClass K C) (dualShift K C - y) (fun i => (p z i : ℝ))‖

def Geometry (δ : ℝ) : Prop := ∃ A : ClassFrames K, baseLengths K δ A ∧ pairedFrames K A

theorem frame_data (δ : ℝ) (A : ClassFrames K) (hv : baseLengths K δ A)
    (hd : pairedFrames K A) :
    IdealFrameData K δ A (classPointEquiv K) (dualClass K) (dualShift K) := by
  have hl := lengths_of_base K δ A hv
  refine ⟨hl, lengths_integrable K δ A hl, lengths_periodic K δ A hl, ?_⟩
  intro C y
  obtain ⟨B,hB,p,hp⟩ := hd C y
  refine ⟨B,hB,?_⟩
  intro t
  let M := A (dualClass K C) (dualShift K C - y)
  let f (z : Coord K → ℤ) := Real.exp (-Real.pi *
    ‖scaleFrame M t (fun i => (z i : ℝ))‖^2)
  refine Eq.trans ?_ (p.tsum_eq f)
  unfold latticeTheta
  refine tsum_congr fun z => ?_
  unfold f M
  rw [scaleFrame_apply, scaleFrame_apply, norm_smul, norm_smul, hp]

end IdealOrbit

open IdealOrbit

theorem E09_of_geometry {m n : ℕ}
    (h : Geometry (KField m n) (logDiscK m n))
    (F : DedekindContinuation (KField m n)) : E09_HadamardProduct F := by
  let K := KField m n
  letI : Nonempty (Coord (KField m n)) := Fintype.card_pos_iff.mp
    (by rw [card_coord]; exact Module.finrank_pos)
  obtain ⟨A,hv,hd⟩ := h
  exact E09_of_ideal_frames A (classPointEquiv K) (dualClass K) (dualShift K)
    (frame_data K _ _ hv hd) F

end
end FrontierPrime.Expanded
