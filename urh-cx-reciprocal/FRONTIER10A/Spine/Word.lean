import FRONTIER10A.Spine.Receiver

/-! C06. Two checked column solves give the determinant and exact
positivity test for changing one signed sample. Everything is rational. -/
set_option autoImplicit false
namespace URHConditional.FRONTIER10A.C06
open S01Core Matrix

abbrev Vec (m : ℕ) := Fin m → ℚ
abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℚ
variable {m : ℕ}

def lin (s : ℚ) (x : Vec m) (t : ℚ) (y : Vec m) : Vec m :=
  fun i => s * x i - t * y i

def ev (a x : Vec m) : ℚ := ∑ i, a i * x i
def pair (G : Mat m) (x y : Vec m) : ℚ :=
  ∑ i, ∑ j, x i * G i j * y j
def StrictQ (G : Mat m) : Prop := ∀ x : Vec m, x ≠ 0 → 0 < pair G x x
def update (G : Mat m) (a b : Vec m) (t : ℚ) : Mat m :=
  Matrix.of fun i j => G i j + t * (a i * b j + b i * a j)
def disc (A B c t : ℚ) : ℚ := (1 + c*t)^2 - A*B*t^2
def safe (A B c t : ℚ) : Bool := decide (0 < 1 + c*t ∧ 0 < disc A B c t)

structure Solves (G : Mat m) (a b u v : Vec m) : Prop where
  symm : ∀ i j, G i j = G j i
  left : ∀ i, (∑ j, G i j * u j) = a i
  right : ∀ i, (∑ j, G i j * v j) = b i

theorem ev_lin (a x y : Vec m) (s t : ℚ) :
    ev a (lin s x t y) = s * ev a x - t * ev a y := by
  unfold ev lin
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_lin (G : Mat m) (x y z : Vec m) (s t : ℚ) :
    pair G x (lin s y t z) = s * pair G x y - t * pair G x z := by
  unfold pair lin
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pair_symm {G : Mat m} (hs : ∀ i j, G i j = G j i) (x y : Vec m) :
    pair G x y = pair G y x := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

theorem solved {G : Mat m} {u a : Vec m} (h : ∀ i, (∑ j, G i j * u j) = a i)
    (x : Vec m) : pair G x u = ev a x := by
  unfold pair ev
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [h i, mul_comm]

theorem changed (G : Mat m) (a b x : Vec m) (t : ℚ) :
    pair (update G a b t) x x = pair G x x + 2*t*ev a x*ev b x := by
  have sq (p q : Vec m) :
      (∑ i, ∑ j, t * (p i*x i) * (q j*x j)) = t * ev p x * ev q x := by
    unfold ev
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have entry (i j : Fin m) :
      x i * update G a b t i j * x j = x i * G i j * x j +
      t * (a i*x i) * (b j*x j) + t * (b i*x i) * (a j*x j) := by
    simp only [update, Matrix.of_apply]
    ring
  unfold pair
  simp_rw [entry, Finset.sum_add_distrib]
  rw [sq a b, sq b a]
  ring

variable {G : Mat m} {a b u v : Vec m}

theorem cross (h : Solves G a b u v) : ev b u = ev a v := by
  rw [← solved h.right u, ← solved h.left v, pair_symm h.symm u v]

def columns (u v : Vec m) : Matrix (Fin m) (Fin 2) ℚ :=
  Matrix.of fun i j => if j = 0 then u i else v i
def rows (a b : Vec m) (t : ℚ) : Matrix (Fin 2) (Fin m) ℚ :=
  Matrix.of fun i j => if i = 0 then t * b j else t * a j

theorem determinant (h : Solves G a b u v) (t : ℚ) :
    (update G a b t).det = G.det * disc (ev a u) (ev b v) (ev a v) t := by
  have hu (i : Fin m) : (G * columns u v) i 0 = a i := by
    simpa [Matrix.mul_apply, columns] using h.left i
  have hv (i : Fin m) : (G * columns u v) i 1 = b i := by
    simpa [Matrix.mul_apply, columns] using h.right i
  have fac : update G a b t = G * (1 + columns u v * rows a b t) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hu, hv]
    simp [update, rows] <;> ring
  have e00 : (rows a b t * columns u v) 0 0 = t * ev b u := by
    simp [Matrix.mul_apply, rows, columns, ev, Finset.mul_sum, mul_assoc]
  have e01 : (rows a b t * columns u v) 0 1 = t * ev b v := by
    simp [Matrix.mul_apply, rows, columns, ev, Finset.mul_sum, mul_assoc]
  have e10 : (rows a b t * columns u v) 1 0 = t * ev a u := by
    simp [Matrix.mul_apply, rows, columns, ev, Finset.mul_sum, mul_assoc]
  have e11 : (rows a b t * columns u v) 1 1 = t * ev a v := by
    simp [Matrix.mul_apply, rows, columns, ev, Finset.mul_sum, mul_assoc]
  rw [fac, Matrix.det_mul, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  refine congrArg (fun z : ℚ => G.det * z) ?_
  simp only [Matrix.add_apply, e00, e01, e10, e11, cross h]
  simp [disc] <;> ring

/-- Completing a square avoids square roots and real eigenvectors. -/
theorem main (h : Solves G a b u v) (hp : StrictQ G) (hu : u ≠ 0) (t : ℚ) :
    StrictQ (update G a b t) ↔
      0 < 1 + ev a v * t ∧ 0 < disc (ev a u) (ev b v) (ev a v) t := by
  let A := ev a u
  let B := ev b v
  let c := ev a v
  let w := lin (1+c*t) u (A*t) v
  have ha : 0 < A := by
    change 0 < ev a u
    rw [← solved h.left u]
    exact hp u hu
  have hcx : ev b u = c := cross h
  have hw (x : Vec m) : pair G x w = (1+c*t) * ev a x - (A*t) * ev b x := by
    unfold w
    rw [pair_lin, solved h.left, solved h.right]
  have aw : ev a w = A := by
    unfold w
    rw [ev_lin]
    unfold A c
    ring
  have bw : ev b w = (1+c*t)*c - A*t*B := by
    unfold w B
    rw [ev_lin, hcx]
  have hw0 : w ≠ 0 := by
    intro he
    rw [he] at aw
    have hz : ev a 0 = 0 := by simp [ev]
    exact ha.ne' (aw.symm.trans hz)
  change StrictQ (update G a b t) ↔ 0 < 1 + c*t ∧ 0 < disc A B c t
  constructor
  · intro hnew
    have h₁ := hnew u hu
    rw [changed, solved h.left, hcx] at h₁
    have h₂ := hnew w hw0
    rw [changed, hw w, aw, bw] at h₂
    have he : 0 < A * disc A B c t := by
      refine lt_of_lt_of_eq h₂ ?_
      unfold disc
      ring
    refine ⟨?_, pos_of_mul_pos_right he ha.le⟩
    have he' : 0 < A * (1+c*t) := by
      change 0 < A + 2*t*A*c at h₁
      have hsum := add_pos ha h₁
      have fact : A + (A + 2*t*A*c) = 2 * (A * (1+c*t)) := by ring
      rw [fact] at hsum
      exact pos_of_mul_pos_right hsum (by norm_num)
    exact pos_of_mul_pos_right he' ha.le
  · rintro ⟨_,hd⟩ x hx
    by_cases hz : ev a x = 0
    · rw [changed, hz]
      simpa using hp x hx
    let y := lin A x (ev a x) w
    have hn : 0 ≤ pair G y y := by
      by_cases hy : y = 0
      · rw [hy]
        simp [pair]
      · exact (hp y hy).le
    have completion :
        A^2 * pair (update G a b t) x x =
          pair G y y + A * disc A B c t * (ev a x)^2 := by
      have expand (z : Vec m) :
          pair G z y = A * pair G z x - ev a x * pair G z w :=
        pair_lin G z x w A (ev a x)
      rw [changed, expand y, pair_symm h.symm y x, pair_symm h.symm y w,
        expand x, expand w, pair_symm h.symm w x, hw x, hw w, aw, bw]
      unfold disc
      ring
    have hpos := add_pos_of_nonneg_of_pos hn (mul_pos (mul_pos ha hd) (sq_pos_of_ne_zero hz))
    rw [← completion] at hpos
    exact pos_of_mul_pos_right hpos (sq_nonneg _)

theorem safe_iff (h : Solves G a b u v) (hp : StrictQ G) (hu : u ≠ 0) (t : ℚ) :
    safe (ev a u) (ev b v) (ev a v) t = true ↔ StrictQ (update G a b t) := by
  rw [main h hp hu t]
  simp [safe]

def original (c : Code) (m : ℕ) : Mat m :=
  Matrix.of fun i j => grid c m i.val j.val
def axisVec (k : Fin m) : Vec m := fun i => if i = k then 1 else 0
def cauchyCol (k : Fin m) : Vec m := fun i => 1 / (11 + (i.val : ℚ) + k.val)
def changeWord (c : Code) (k : Fin m) (d : ℤ) (i : Fin m) : ℚ :=
  sample c m i.val + (if i = k then (d : ℚ) / (m : ℚ)^4 else 0)

theorem one_word (c : Code) (k : Fin m) (d : ℤ) (i j : Fin m) :
    update (original c m) (axisVec k) (cauchyCol k) ((d : ℚ)/(m : ℚ)^4) i j =
      (changeWord c k d i + changeWord c k d j) / (11 + (i.val : ℚ) + j.val) +
        if i.val = j.val then ((m : ℚ)⁻¹)^2 else 0 := by
  have sym (x y : Fin m) : 11 + (x.val : ℚ) + y.val = 11 + (y.val : ℚ) + x.val := by ring
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst i; subst j
    simp [update, original, grid, axisVec, cauchyCol, changeWord] <;> ring
  · subst i
    simp [update, original, grid, axisVec, cauchyCol, changeWord, hj, sym j k] <;> ring
  · subst j
    simp [update, original, grid, axisVec, cauchyCol, changeWord, hi] <;> ring
  · simp [update, original, grid, axisVec, cauchyCol, changeWord, hi,hj]

theorem signed_word_test (c : Code) (k : Fin m) (d : ℤ) (hp : Pass c m)
    (h : Solves (original c m) (axisVec k) (cauchyCol k) u v) :
    safe (ev (axisVec k) u) (ev (cauchyCol k) v) (ev (axisVec k) v)
        ((d : ℚ)/(m : ℚ)^4) = true ↔
      StrictQ (update (original c m) (axisVec k) (cauchyCol k) ((d : ℚ)/(m : ℚ)^4)) := by
  have hu : u ≠ 0 := by
    intro hz
    have he := h.left k
    simp [hz, axisVec] at he
  exact safe_iff h ((pass_iff_strict c m).mp hp).2 hu _

end URHConditional.FRONTIER10A.C06
