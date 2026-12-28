import Grid
import Enclosures
import Application

/-!
The actual subdivision from replay/verify.py. The kernel checks the two
endpoints, the principle used to combine the cells, and the implication
below. The individual enclosures are still premises.
-/
noncomputable section
namespace Peng.Cert
open OMA.S_arxiv_2606_27606

def knot (i : ℕ) : ℝ := ((Grid.atIndex i).1 : ℝ) / ((Grid.atIndex i).2 : ℝ)

def AllCells : Prop := ∀ i : Fin 51632, Cell (knot i.val) (knot (i.val+1))

theorem covered (cells : AllCells) : CompactMargins := by
  have he := piecewise knot 51631 (fun i hi => cells ⟨i, Nat.lt_succ_of_le hi⟩)
  have hlo : knot 0 = 1 := by rw [knot, Grid.first]; norm_num
  have hhi : knot (51631+1) = 640 := by
    change knot 51632 = 640
    rw [knot, Grid.last]
    norm_num
  rw [hlo,hhi] at he
  exact fun r hr hs => he r ⟨hr,hs⟩

theorem bound_of_cells (cells : AllCells) (young : PositiveYoung)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  peng_2002927 (covered cells) young N x hx cut

end Peng.Cert
