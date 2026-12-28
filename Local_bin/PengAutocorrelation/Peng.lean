import Young
import StripPack
import TargetArea
import SourceArea

/-!
Peng's cubic convolution problem. The geometric proof and the integer
transport certificate are closed here. The interval enclosures for the
ratio certificate are the remaining hypothesis.
-/
noncomputable section
namespace Peng.Ramps
open Finset

theorem correct_strips {g p : ℕ → ℝ} {M N : ℕ}
    (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    (hg1 : ∑ j ∈ range N, g j = 1) (hp1 : ∑ i ∈ range M, p i = 1) :
    Correct N M g p (strips g p) where
  nn := fun k _ j _ i _ n _ => strips_nn g p k j i n
  src := fun k _ j hj => source_eq hg hp hg1 hp1 k j hj
  tgt := fun i hi n _ => target_eq hg hp hg1 hp1 i hi n
  packed := strips_packed hg hp

end Peng.Ramps
namespace Peng.Cert
open Finset Ramps OMA.S_arxiv_2606_27606

theorem designs : TransportDesigns := by
  intro M Z hm hz
  let G := fun i => (Concrete.G i : ℝ)
  let Q : ℝ := 639999998868932
  have hQ : 0 < Q := by unfold Q; norm_num
  have hg (j : ℕ) (hj : j < 3073) : 0 < G j / Q := by
    exact div_pos (by unfold G; exact_mod_cast (Concrete.G_bounds hj).1) hQ
  have hg1 : ∑ j ∈ range 3073, G j / Q = 1 := by
    have hh : ∑ j ∈ range 3073, G j = Q := by
      unfold G Q
      exact_mod_cast Concrete.sumG
    rw [← sum_div,hh,div_self hQ.ne']
  have hc := correct_strips hg (density_pos hm hz) hg1 (density_sum hm hz)
  exact ⟨Entry,entries 3073 M,⟨makeDesign hm hz hg hc⟩⟩

theorem positive_shifts : PositiveYoung :=
  transport_young designs

theorem bound_of_enclosures (cells : AllCells)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  bound_of_cells cells positive_shifts N x hx cut

end Peng.Cert
