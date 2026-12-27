import EmporerAllDimensions.DimensionFractal.Spine.Descent
import EmporerAllDimensions.DimensionFractal.Spine.GridCard
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

/-!
# Occupied half-open squares of the actual excess

The coordinate map uses the floor function, so a point on a subdivision
line belongs to the cell above or to the right of that line. No box is
counted twice. All excess points are strictly inside the outer square.
-/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.DimensionFractal

open Finset

def cellIndex (N : ℕ) (x : ℝ) : ℕ := ⌊(N:ℝ)*x⌋₊
def cellOf (N : ℕ) (p : ℝ × ℝ) := (cellIndex N p.1, cellIndex N p.2)

private theorem index_bound (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    cellIndex N x < N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  apply (Nat.floor_lt (mul_nonneg hn.le hx.le)).mpr
  simpa only [mul_one] using mul_lt_mul_of_pos_left hx' hn

private theorem index_step (N a : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    cellIndex (N*3) (((a:ℝ)+x)/3) = a*N + cellIndex N x := by
  have he : ((N*3 : ℕ):ℝ) * (((a:ℝ)+x)/3) = (N:ℝ)*x + ((a*N : ℕ):ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
    ring
  unfold cellIndex
  rw [he, Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg N) hx), Nat.add_comm]

private theorem index_digit (N a : ℕ) :
    cellIndex (N*3) ((a:ℝ)/3) = a*N := by
  simpa [cellIndex] using index_step N a 0 le_rfl

private theorem index_all (N t : ℕ) (ht : t < N) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ cellIndex N x = t := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : (t:ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt ht
  let x : ℝ := ((t:ℝ) + 1/2) / N
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := by
    apply (div_lt_iff₀ hN).mpr
    linarith
  refine ⟨x,hx,hx',?_⟩
  apply (Nat.floor_eq_iff (mul_nonneg hN.le hx.le)).mpr
  have ht' : (N:ℝ)*x = (t:ℝ) + 1/2 := by
    rw [mul_comm, show x = ((t:ℝ)+1/2)/N from rfl, div_mul_cancel₀ _ hN.ne']
  rw [ht']
  constructor <;> linarith

theorem cell_tile (N : ℕ) (i : Fin 5) {p : ℝ × ℝ} (hp : p ∈ excess) :
    cellOf (N*3) (tile i p) = shiftCell N i (cellOf N p) := by
  obtain ⟨a,_,b,_⟩ := excess_interior hp
  exact Prod.ext (index_step N (dx i).val p.1 a.le) (index_step N (dy i).val p.2 b.le)

def occupied (r : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (3^r)).product (range (3^r))).filter
    (fun g => ∃ p ∈ excess, cellOf (3^r) p = g)

theorem mem_occupied (r : ℕ) (g : ℕ × ℕ) :
    g ∈ occupied r ↔ ∃ p ∈ excess, cellOf (3^r) p = g := by
  classical
  rw [occupied, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨a,b,c,d⟩ := excess_interior hp
  have hn : 0 < (3:ℕ)^r := by positivity
  exact mem_product.mpr ⟨mem_range.mpr (index_bound _ hn _ a b),
    mem_range.mpr (index_bound _ hn _ c d)⟩

theorem occupied_bounds (r : ℕ) (g : ℕ × ℕ) (h : g ∈ occupied r) :
    g.1 < 3^r ∧ g.2 ≤ g.1 := by
  obtain ⟨p,hp,rfl⟩ := (mem_occupied _ _).mp h
  obtain ⟨a,b,_,_⟩ := excess_interior hp
  have ho : p.2 ≤ p.1 := P_order (x:=p.1) (y:=p.2) hp.1.1
  exact ⟨index_bound _ (by positivity) _ a b,
    Nat.floor_mono (mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg _))⟩


private def hPoint (x : ℝ) : ℝ × ℝ := ((1+x)/3,1/3)
private def vPoint (x : ℝ) : ℝ × ℝ := (2/3,(1+x)/3)

private theorem openBars_param (p : ℝ × ℝ) :
    p ∈ openBars ↔ ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (p = hPoint x ∨ p = vPoint x) := by
  constructor
  · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩)
    · refine ⟨3*p.1-1, by linarith, by linarith, Or.inl ?_⟩
      apply Prod.ext <;> simp only [hPoint] <;> linarith
    · refine ⟨3*p.2-1, by linarith, by linarith, Or.inr ?_⟩
      apply Prod.ext <;> simp only [vPoint] <;> linarith
  · rintro ⟨x,a,b,h | h⟩
    · rw [h]
      left
      simp only [hPoint]
      exact ⟨by linarith, by linarith, by norm_num⟩
    · rw [h]
      right
      simp only [vPoint]
      exact ⟨by norm_num, by linarith, by linarith⟩

private theorem cell_h (N : ℕ) {x : ℝ} (hx : 0 < x) :
    cellOf (N*3) (hPoint x) = (N + cellIndex N x, N) := by
  have a := index_step N 1 x hx.le
  have b := index_digit N 1
  rw [Nat.cast_one,one_mul] at a b
  exact Prod.ext a b

private theorem cell_v (N : ℕ) {x : ℝ} (hx : 0 < x) :
    cellOf (N*3) (vPoint x) = (2*N, N + cellIndex N x) := by
  have a := index_step N 1 x hx.le
  have b := index_digit N 2
  rw [Nat.cast_one,one_mul] at a
  rw [Nat.cast_ofNat] at b
  exact Prod.ext b a

private theorem shifted_mem (r : ℕ) (i : Fin 5) {g : ℕ × ℕ} (hg : g ∈ occupied r) :
    shiftCell (3^r) i g ∈ occupied (r+1) := by
  obtain ⟨p,hp,rfl⟩ := (mem_occupied _ _).mp hg
  refine (mem_occupied _ _).mpr ⟨tile i p,tile_excess i hp (excess_interior hp),?_⟩
  rw [pow_succ]
  exact cell_tile _ _ hp


theorem occupied_step (r : ℕ) : occupied (r+1) = nextGrid (3^r) (occupied r) := by
  classical
  ext g
  rw [nextGrid, mem_union, mem_union, mem_biUnion]
  constructor
  · intro hg
    obtain ⟨p,hp,he⟩ := (mem_occupied _ _).mp hg
    rw [pow_succ] at he
    rcases excess_step hp with hb | ⟨i,q,hq,hp'⟩
    · obtain ⟨x,hx,hx',h | h⟩ := (openBars_param p).mp hb
      · rw [h,cell_h _ hx] at he
        exact Or.inl (Or.inr (mem_image.mpr
          ⟨cellIndex (3^r) x,mem_range.mpr (index_bound _ (by positivity) x hx hx'),he⟩))
      · rw [h,cell_v _ hx] at he
        exact Or.inr (mem_image.mpr
          ⟨cellIndex (3^r) x,mem_range.mpr (index_bound _ (by positivity) x hx hx'),he⟩)
    · rw [hp', cell_tile _ _ hq] at he
      exact Or.inl (Or.inl ⟨i,mem_univ _,mem_image.mpr
        ⟨cellOf (3^r) q,(mem_occupied _ _).mpr ⟨q,hq,rfl⟩,he⟩⟩)
  · rintro ((hs | hh) | hv)
    · obtain ⟨i,_,hi⟩ := hs
      obtain ⟨g',hg',rfl⟩ := mem_image.mp hi
      exact shifted_mem r i hg'
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
      obtain ⟨x,hx,hx',he⟩ := index_all (3^r) t (mem_range.mp ht)
      have h := (openBars_param (hPoint x)).mpr ⟨x,hx,hx',Or.inl rfl⟩
      refine (mem_occupied _ _).mpr ⟨hPoint x,(copy_excess [] h).1,?_⟩
      rw [pow_succ,cell_h _ hx,he]
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
      obtain ⟨x,hx,hx',he⟩ := index_all (3^r) t (mem_range.mp ht)
      have h := (openBars_param (vPoint x)).mpr ⟨x,hx,hx',Or.inr rfl⟩
      refine (mem_occupied _ _).mpr ⟨vPoint x,(copy_excess [] h).1,?_⟩
      rw [pow_succ,cell_v _ hx,he]


theorem origin_occupied (r : ℕ) : (0,0) ∈ occupied r := by
  induction r with
  | zero =>
    have h : ((1/2:ℝ),(1/3:ℝ)) ∈ excess := strict_example
    refine (mem_occupied _ _).mpr ⟨_,h,?_⟩
    rw [pow_zero]
    have hx := index_bound 1 (by decide) (1/2) (by norm_num) (by norm_num)
    have hy := index_bound 1 (by decide) (1/3) (by norm_num) (by norm_num)
    exact Prod.ext (show cellIndex 1 (1/2) = 0 by omega) (show cellIndex 1 (1/3) = 0 by omega)
  | succ r ih =>
    have ht := shifted_mem r 0 ih
    change (0 * 3^r + 0, 0 * 3^r + 0) ∈ occupied (r+1) at ht
    simpa only [Nat.zero_mul, Nat.add_zero] using ht

def boxCount (r : ℕ) : ℕ := (occupied r).card

theorem boxCount_zero : boxCount 0 = 1 := by
  have he : occupied 0 = {(0,0)} := by
    apply Finset.ext
    intro g
    rw [mem_singleton]
    constructor
    · intro hg
      obtain ⟨ha,hb⟩ := occupied_bounds 0 g hg
      rw [pow_zero] at ha
      exact Prod.ext (show g.1 = 0 by omega) (show g.2 = 0 by omega)
    · rintro rfl
      exact origin_occupied 0
  rw [boxCount, he, card_singleton]

theorem boxCount_succ (r : ℕ) : boxCount (r+1) + 1 = 5 * boxCount r + 2 * 3^r := by
  unfold boxCount
  rw [occupied_step]
  exact nextGrid_card _ _ (by positivity) (origin_occupied r) (occupied_bounds r)

end EmporerAllDimensions.DimensionFractal

end
