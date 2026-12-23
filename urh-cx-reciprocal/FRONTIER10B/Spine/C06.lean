import Mathlib

/-! A rank-two update by two certified rational solves. The proof uses a
single completed square and also handles linearly dependent columns. -/
set_option autoImplicit false
namespace FRONTIER10B.C06

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
variable {n : ℕ}

def lin (a x : Vec n) : ℚ := ∑ i, a i * x i
def form (G : Mat n) (x y : Vec n) : ℚ := ∑ i, x i * ∑ j, G i j * y j
def Strict (G : Mat n) : Prop := ∀ x : Vec n, x ≠ 0 → 0 < form G x x
def Sym (G : Mat n) : Prop := ∀ i j, G i j = G j i
def Solve (G : Mat n) (u a : Vec n) : Prop := ∀ i, ∑ j, G i j * u j = a i
def update (G : Mat n) (a b : Vec n) (t : ℚ) : Mat n :=
  fun i j => G i j + t * (a i * b j + b i * a j)
def disc (A B c t : ℚ) : ℚ := (1 + c*t)^2 - A*B*t^2

variable {G : Mat n} {u v a b : Vec n}

theorem symm_form (hs : Sym G) (x y : Vec n) : form G x y = form G y x := by
  simp only [form, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hs i j]
  ring

theorem solved (hu : Solve G u a) (x : Vec n) : form G x u = lin a x := by
  unfold form lin
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu i, mul_comm]

theorem cross (hs : Sym G) (hu : Solve G u a) (hv : Solve G v b) :
    lin b u = lin a v := by rw [← solved hv, ← solved hu, symm_form hs]

theorem change_form (G : Mat n) (a b x : Vec n) (t : ℚ) :
    form (update G a b t) x x = form G x x + 2*t*lin a x*lin b x := by
  have row (i : Fin n) : (∑ j, update G a b t i j * x j) =
      (∑ j, G i j * x j) + t * (a i * lin b x + b i * lin a x) := by
    unfold update lin
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_assoc]
  calc
    _ = ∑ i, (x i * (∑ j, G i j * x j) +
          (t * lin b x) * (a i * x i) + (t * lin a x) * (b i * x i)) := by
      unfold form
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [row]
      ring
    _ = form G x x + (t * lin b x) * lin a x + (t * lin a x) * lin b x := by
      simp only [form, Finset.sum_add_distrib]
      rw [← Finset.mul_sum _ _ (t * lin b x), ← Finset.mul_sum _ _ (t * lin a x)]
      <;> rfl
    _ = _ := by ring

private theorem lin_pair (a x y : Vec n) (p q : ℚ) :
    lin a (p • x + q • y) = p * lin a x + q * lin a y := by
  simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem right_pair (G : Mat n) (x y z : Vec n) (p q : ℚ) :
    form G x (p • y + q • z) = p * form G x y + q * form G x z := by
  simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem expand (hs : Sym G) (x y : Vec n) (q : ℚ) :
    form G (x + q • y) (x + q • y) =
      form G x x + 2*q*form G x y + q^2 * form G y y := by
  have hr (z : Vec n) : form G z (x + q • y) = form G z x + q * form G z y := by
    simpa using right_pair G z x y 1 q
  rw [hr, symm_form hs _ x, symm_form hs (x + q • y) y, hr, hr, symm_form hs y x]
  ring

/-- Rational test for both signs of t. The first solved column is nonzero
for a coordinate vector on the right hand side. -/
theorem strict_iff (hs : Sym G) (hg : Strict G) (hu : Solve G u a)
    (hv : Solve G v b) (hu0 : u ≠ 0) (t : ℚ) :
    Strict (update G a b t) ↔
      0 < 1 + lin a v*t ∧ (lin a u)*(lin b v)*t^2 < (1 + lin a v*t)^2 := by
  let A := lin a u
  let B := lin b v
  let c := lin a v
  let D := disc A B c t
  let w := (1+c*t) • u + (-(t*A)) • v
  have hA : 0 < A := by simpa only [solved hu] using hg u hu0
  have hw : lin a w = A := by
    unfold w
    rw [lin_pair]
    dsimp [A, c]
    ring
  have hw0 : w ≠ 0 := by
    intro he
    have hz : lin a w = 0 := by simp [he, lin]
    exact hA.ne' (hw.symm.trans hz)
  have hw' : lin b w = (1+c*t)*c - t*A*B := by
    unfold w
    rw [lin_pair, cross hs hu hv]
    dsimp [B, c]
    ring
  have hxw (x : Vec n) : form G x w = (1+c*t)*lin a x - t*A*lin b x := by
    unfold w
    rw [right_pair, solved hu, solved hv]
    ring
  have hww : form G w w = 2*A*(1+c*t)-A*D := by
    rw [hxw, hw, hw']
    unfold D disc
    ring
  change Strict (update G a b t) ↔ 0 < 1 + c*t ∧ A*B*t^2 < (1+c*t)^2
  constructor
  · intro hup
    have htest : form (update G a b t) w w = A * D := by
      rw [change_form, hww, hw, hw']
      unfold D disc
      ring
    have hd : 0 < A*D := by rw [← htest]; exact hup w hw0
    have hc : 0 < 2*A*(1+c*t) := by linarith only [hd, hww, hg w hw0]
    exact ⟨pos_of_mul_pos_right hc (by positivity),
      sub_pos.mp (show 0 < disc A B c t from pos_of_mul_pos_right hd hA.le)⟩
  · rintro ⟨_, hD⟩ x hx
    by_cases hz : lin a x = 0
    · simpa only [change_form, hz, mul_zero, zero_mul, add_zero] using hg x hx
    have hp : 0 < (lin a x)^2 * D := mul_pos (sq_pos_of_ne_zero hz) (sub_pos.mpr hD)
    let y := x + (-(lin a x / A)) • w
    have hy : 0 ≤ form G y y := by
      by_cases he : y = 0
      · simp [he, form]
      · exact (hg y he).le
    have heq : A * form (update G a b t) x x =
        A * form G y y + (lin a x)^2 * D := by
      unfold y
      rw [change_form, expand hs, hxw, hww]
      field_simp [hA.ne']
      <;> ring
    refine pos_of_mul_pos_right ?_ hA.le
    rw [heq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hA.le hy) hp

/-- The polynomial version also holds when G is singular. -/
theorem determinant (hs : Sym G) (hu : Solve G u a) (hv : Solve G v b) (t : ℚ) :
    (update G a b t).det = G.det * disc (lin a u) (lin b v) (lin a v) t := by
  let U : Matrix (Fin n) (Fin 2) ℚ := fun i k => if k = 0 then u i else v i
  let V : Matrix (Fin 2) (Fin n) ℚ := fun k j => t * (if k = 0 then b j else a j)
  have fac : update G a b t = G * (1 + U * V) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
    ext i j
    have hu' : (G * U) i 0 = a i := by
      rw [Matrix.mul_apply]
      simpa [U] using hu i
    have hv' : (G * U) i 1 = b i := by
      rw [Matrix.mul_apply]
      simpa [U] using hv i
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hu', hv']
    simp [update, V]
    <;> ring
  have red : (1 + V * U).det = disc (lin a u) (lin b v) (lin a v) t := by
    have h (x z : Vec n) : (∑ i, t*x i*z i) = t*lin x z := by
      simp only [lin, Finset.mul_sum, mul_assoc]
    have h00 : (V * U) 0 0 = t * lin b u := by
      rw [Matrix.mul_apply]
      simpa [U, V] using h b u
    have h01 : (V * U) 0 1 = t * lin b v := by
      rw [Matrix.mul_apply]
      simpa [U, V] using h b v
    have h10 : (V * U) 1 0 = t * lin a u := by
      rw [Matrix.mul_apply]
      simpa [U, V] using h a u
    have h11 : (V * U) 1 1 = t * lin a v := by
      rw [Matrix.mul_apply]
      simpa [U, V] using h a v
    rw [Matrix.det_fin_two]
    simp [Matrix.add_apply, h00, h01, h10, h11, cross hs hu hv, disc]
    <;> ring
  rw [fac, Matrix.det_mul, Matrix.det_one_add_mul_comm, red]

theorem determinant_ratio (hs : Sym G) (hu : Solve G u a) (hv : Solve G v b)
    (hd : G.det ≠ 0) (t : ℚ) :
    (update G a b t).det / G.det = disc (lin a u) (lin b v) (lin a v) t := by
  rw [determinant hs hu hv, mul_comm, mul_div_cancel_right₀ _ hd]

def coord (k : Fin n) : Vec n := fun i => if i = k then 1 else 0
def column (k : Fin n) : Vec n := fun i => 1 / (11 + (i.val : ℚ) + (k.val : ℚ))
def grid (s : Vec n) : Mat n := fun i j =>
  (s i + s j) / (11 + (i.val : ℚ) + (j.val : ℚ)) +
  (if i = j then 1 / (n : ℚ)^2 else 0)

theorem grid_sym (s : Vec n) : Sym (grid s) := by
  intro i j
  have h : 11 + (i.val : ℚ) + (j.val : ℚ) = 11 + (j.val : ℚ) + (i.val : ℚ) := by ring
  by_cases e : i = j
  · subst j; rfl
  · simp [grid, e, Ne.symm e, h, add_comm (s i) (s j)]

theorem grid_update (s : Vec n) (k : Fin n) (t : ℚ) :
    grid (s + t • coord k) = update (grid s) (coord k) (column k) t := by
  ext i j
  have h (r : Fin n) : 11 + (k.val : ℚ) + (r.val : ℚ) =
      11 + (r.val : ℚ) + (k.val : ℚ) := by ring
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [grid, update, coord, column, hi, hj, h, div_eq_mul_inv] <;> ring

/-- A signed integer correction to the k-th word changes its sample by δ/n⁴. -/
theorem word_iff (s : Vec n) (k : Fin n) (δ : ℤ)
    (hg : Strict (grid s)) (hu : Solve (grid s) u (coord k))
    (hv : Solve (grid s) v (column k)) :
    let t := (δ : ℚ)/(n : ℚ)^4
    Strict (grid (s + t • coord k)) ↔
      0 < 1 + lin (coord k) v*t ∧
        lin (coord k) u * lin (column k) v * t^2 < (1 + lin (coord k) v*t)^2 := by
  have hu0 : u ≠ 0 := by
    intro he
    have h := hu k
    simp [he, coord] at h
  dsimp only
  rw [grid_update]
  exact strict_iff (grid_sym s) hg hu hv hu0 _

end FRONTIER10B.C06
