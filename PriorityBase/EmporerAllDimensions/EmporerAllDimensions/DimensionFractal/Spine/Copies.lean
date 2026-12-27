import EmporerAllDimensions.DimensionFractal.Spine.Overlap

/-!
# Finite words in the five joint digits

The maps below use the horizontal and vertical coordinates in that order.
The interiors of the two extra segments have unique parent squares.
-/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.DimensionFractal

def excess : Set (ℝ × ℝ) := overlap \ carpet

def openBars : Set (ℝ × ℝ) :=
  {p | (1 < 3*p.1 ∧ 3*p.1 < 2 ∧ 3*p.2 = 1) ∨
       (3*p.1 = 2 ∧ 1 < 3*p.2 ∧ 3*p.2 < 2)}

def interiorPoint (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1

def dx (i : Fin 5) : Fin 3 := ⟨min i.val 2, by omega⟩
def dy (i : Fin 5) : Fin 3 := ⟨i.val - 2, by omega⟩

theorem digit_allowed (i : Fin 5) : Allowed (dx i) (dy i) := by
  change i.val - 2 = 0 ∨ min i.val 2 = 2
  omega

theorem digit_unique {i j : Fin 5} (hx : dx i = dx j) (hy : dy i = dy j) : i = j := by
  have x : min i.val 2 = min j.val 2 := congrArg Fin.val hx
  have y : i.val - 2 = j.val - 2 := congrArg Fin.val hy
  apply Fin.ext
  omega

theorem digit_exists (a b : Fin 3) (hab : J a.val b.val = 1) :
    ∃ i : Fin 5, dx i = a ∧ dy i = b := by
  have h : b.val = 0 ∨ a.val = 2 := by
    by_contra hn
    rw [J_digit, if_neg hn] at hab
    exact zero_ne_one hab
  refine ⟨⟨a.val + b.val, by omega⟩, Fin.ext ?_, Fin.ext ?_⟩
  · change min (a.val + b.val) 2 = a.val
    omega
  · change a.val + b.val - 2 = b.val
    omega

def tile (i : Fin 5) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((((dx i).val : ℝ) + p.1)/3, (((dy i).val : ℝ) + p.2)/3)

def place : List (Fin 5) → (ℝ × ℝ) → (ℝ × ℝ)
  | [], p => p
  | i :: w, p => tile i (place w p)

theorem tile_eq (p : ℝ × ℝ) (i : Fin 5) (q : ℝ × ℝ) :
    p = tile i q ↔ 3*p.1 = ((dx i).val : ℝ) + q.1 ∧
                    3*p.2 = ((dy i).val : ℝ) + q.2 := by
  constructor
  · rintro rfl
    simp only [tile]
    constructor <;> ring
  · rintro ⟨hx,hy⟩
    apply Prod.ext
    · change p.1 = (((dx i).val : ℝ) + q.1) / 3
      linarith
    · change p.2 = (((dy i).val : ℝ) + q.2) / 3
      linarith

theorem carpet_step (p : ℝ × ℝ) :
    p ∈ carpet ↔ ∃ (i : Fin 5) (q : ℝ × ℝ), q ∈ carpet ∧ p = tile i q := by
  rcases p with ⟨x,y⟩
  rw [self_similar]
  constructor
  · rintro ⟨a,b,u,v,hab,hq,hx,hy⟩
    obtain ⟨i,hi,hj⟩ := digit_exists a b hab
    refine ⟨i,(u,v),hq,(tile_eq _ _ _).mpr ?_⟩
    rw [hi, hj]
    exact ⟨hx,hy⟩
  · rintro ⟨i,⟨u,v⟩,hq,he⟩
    refine ⟨dx i,dy i,u,v,?_,hq,(tile_eq _ _ _).mp he⟩
    rw [J_digit, if_pos (digit_allowed i)]

theorem tile_overlap (i : Fin 5) {p : ℝ × ℝ} (h : p ∈ overlap) :
    tile i p ∈ overlap := by
  apply (overlap_step (tile i p).1 (tile i p).2).2
  right
  refine ⟨dx i,dy i,p.1,p.2,?_,h,(tile_eq _ i p).mp rfl⟩
  rw [J_digit, if_pos (digit_allowed i)]

private theorem digit_bounds (i : Fin 3) : 0 ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ 2 := by
  have hi : i.val ≤ 2 := by omega
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hi⟩

theorem tile_interior (i : Fin 5) {p : ℝ × ℝ} (h : interiorPoint p) :
    interiorPoint (tile i p) := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  obtain ⟨a,b⟩ := digit_bounds (dx i)
  obtain ⟨c,d⟩ := digit_bounds (dy i)
  simp only [interiorPoint, tile]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem coord_forced (i j : Fin 3) (x y : ℝ)
    (hx : 0 < x ∧ x < 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (he : (i.val : ℝ) + x = (j.val : ℝ) + y) : i = j ∧ x = y := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hs : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hs,hx.2,hy.1,he]
  · rw [h] at he
    exact ⟨Fin.ext h, add_left_cancel he⟩
  · have hs : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hs,hx.1,hy.2,he]

theorem tile_forced {i j : Fin 5} {p q : ℝ × ℝ} (hp : interiorPoint p)
    (hq : (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ (0 ≤ q.2 ∧ q.2 ≤ 1))
    (he : tile i p = tile j q) : i = j ∧ p = q := by
  obtain ⟨hx,hx',hy,hy'⟩ := hp
  obtain ⟨a,b⟩ := (tile_eq _ i p).mp rfl
  obtain ⟨c,d⟩ := (tile_eq _ j q).mp he
  obtain ⟨hi,hu⟩ := coord_forced (dx i) (dx j) p.1 q.1 ⟨hx,hx'⟩ hq.1 (a.symm.trans c)
  obtain ⟨hj,hv⟩ := coord_forced (dy i) (dy j) p.2 q.2 ⟨hy,hy'⟩ hq.2 (b.symm.trans d)
  exact ⟨digit_unique hi hj, Prod.ext hu hv⟩

theorem tile_excess (i : Fin 5) {p : ℝ × ℝ} (hp : p ∈ excess)
    (hi : interiorPoint p) : tile i p ∈ excess := by
  refine ⟨tile_overlap i hp.1, ?_⟩
  intro hc
  obtain ⟨j,q,hq,he⟩ := (carpet_step _).mp hc
  have eq := (tile_forced hi (inside (x:=q.1) (y:=q.2) hq) he).2
  exact hp.2 (eq.symm ▸ hq)

theorem copy_excess (w : List (Fin 5)) {p : ℝ × ℝ} (h : p ∈ openBars) :
    place w p ∈ excess ∧ interiorPoint (place w p) := by
  induction w with
  | nil =>
    have hb : bars p.1 p.2 := by
      rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩
      · exact Or.inl ⟨a.le,b.le,c⟩
      · exact Or.inr ⟨a,b.le,c.le⟩
    refine ⟨⟨bars_subset hb, fun hc => no_bar (x:=p.1) (y:=p.2) hc h⟩, ?_⟩
    change interiorPoint p
    rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  | cons i w ih =>
    exact ⟨tile_excess i ih.1 ih.2, tile_interior i ih.2⟩

private theorem top_corner : ((1:ℝ),(1:ℝ)) ∈ carpet := by
  have ht : Trajectory (fun _ => 2) (fun _ => 1) := by
    intro k
    change (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 ∧ (3:ℝ)*1 = ((2:ℕ):ℝ) + 1
    norm_num
  exact ⟨fun _ => 2,fun _ => 2,fun _ => 1,fun _ => 1,rfl,rfl,ht,ht,fun _ => Or.inr rfl⟩

private theorem endpoints {x y : ℝ}
    (h : (3*x = 1 ∧ 3*y = 1) ∨ (3*x = 2 ∧ 3*y = 1) ∨
      (3*x = 2 ∧ 3*y = 2)) : (x,y) ∈ carpet := by
  apply (self_similar x y).mpr
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨0,0,1,1,by decide,top_corner,by norm_num <;> linarith,by norm_num <;> linarith⟩
  · exact ⟨2,1,0,0,by decide,origin_mem,by norm_num <;> linarith,by norm_num <;> linarith⟩
  · exact ⟨2,2,0,0,by decide,origin_mem,by norm_num <;> linarith,by norm_num <;> linarith⟩

theorem excess_step {p : ℝ × ℝ} (h : p ∈ excess) :
    p ∈ openBars ∨ ∃ (i : Fin 5) (q : ℝ × ℝ), q ∈ excess ∧ p = tile i q := by
  rcases p with ⟨x,y⟩
  rcases (overlap_step x y).mp h.1 with hb | ⟨a,b,u,v,ha,hq,hx,hy⟩
  · left
    rcases hb with ⟨a,b,c⟩ | ⟨a,b,c⟩
    · rcases a.eq_or_lt with e | e
      · exact (h.2 (endpoints (Or.inl ⟨e.symm,c⟩))).elim
      rcases b.eq_or_lt with f | f
      · exact (h.2 (endpoints (Or.inr (Or.inl ⟨f,c⟩)))).elim
      exact Or.inl ⟨e,f,c⟩
    · rcases b.eq_or_lt with e | e
      · exact (h.2 (endpoints (Or.inr (Or.inl ⟨a,e.symm⟩)))).elim
      rcases c.eq_or_lt with f | f
      · exact (h.2 (endpoints (Or.inr (Or.inr ⟨a,f⟩)))).elim
      exact Or.inr ⟨a,e,f⟩
  · obtain ⟨i,hi,hj⟩ := digit_exists a b ha
    right
    refine ⟨i,(u,v),⟨hq, fun hc => h.2 ((self_similar x y).mpr ⟨a,b,u,v,ha,hc,hx,hy⟩)⟩,
      (tile_eq _ _ _).mpr ?_⟩
    rw [hi,hj]
    exact ⟨hx,hy⟩

end EmporerAllDimensions.DimensionFractal

end
