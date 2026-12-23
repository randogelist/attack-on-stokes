import Mathlib

set_option autoImplicit false

namespace FRONTIER10B.C05

open Finset

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Mat (n p : ℕ) := Fin n → Fin p → ℚ

variable {m l : ℕ}

def form (A : Mat m l) (x : Vec m) (y : Vec l) : ℚ :=
  ∑ i, ∑ j, x i * A i j * y j
def mulV (A : Mat m l) (x : Vec l) : Vec m := fun i => ∑ j, A i j * x j
def flip (A : Mat m l) : Mat l m := fun j i => A i j
def Sym (A : Mat m m) : Prop := ∀ i j, A i j = A j i
def PSD (A : Mat m m) : Prop := ∀ x, 0 ≤ form A x x

theorem flip_form (A : Mat m l) (x : Vec m) (y : Vec l) :
    form (flip A) y x = form A x y := by
  unfold form flip
  rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro j _
  ring

theorem symmetric (A : Mat m m) (ha : Sym A) (x y : Vec m) :
    form A y x = form A x y := by
  have he : flip A = A := by funext i j; exact ha j i
  have hf := flip_form A x y
  rw [he] at hf
  exact hf

theorem subLeft (A : Mat m l) (x w : Vec m) (y : Vec l) :
    form A (x-w) y = form A x y - form A w y := by
  simp only [form, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem subRight (A : Mat m l) (x : Vec m) (y w : Vec l) :
    form A x (y-w) = form A x y - form A x w := by
  simp only [form, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Row-wise rational certificate R U = W. No matrix inverse is trusted. -/
def Solve (R : Mat m m) (W U : Mat m l) : Prop :=
  ∀ i j, (∑ k, R i k * U k j) = W i j

theorem solve_form (R : Mat m m) (W U : Mat m l) (h : Solve R W U)
    (x : Vec m) (z : Vec l) : form R x (mulV U z) = form W x z := by
  unfold form mulV
  refine sum_congr rfl ?_
  intro i _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro j _
  rw [← h i j, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro k _
  ring

/-- S = B - Wᵀ U. For the small test B is the reciprocal weight diagonal. -/
def schur (B : Mat l l) (W U : Mat m l) : Mat l l :=
  fun i j => B i j - ∑ k, W k i * U k j

theorem schur_form (B : Mat l l) (W U : Mat m l) (z : Vec l) :
    form (schur B W U) z z = form B z z - form W (mulV U z) z := by
  unfold form schur mulV
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro i _
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro k _
  refine sum_congr rfl ?_
  intro j _
  ring

def block (R : Mat m m) (W : Mat m l) (B : Mat l l) (v : Vec m) (z : Vec l) : ℚ :=
  form R v v - 2 * form W v z + form B z z

theorem complete (R : Mat m m) (W : Mat m l) (B : Mat l l) (U : Mat m l)
    (hr : Sym R) (hu : Solve R W U) (v : Vec m) (z : Vec l) :
    block R W B v z =
      form R (v-mulV U z) (v-mulV U z) + form (schur B W U) z z := by
  unfold block
  rw [schur_form, subLeft, subRight R v, subRight R (mulV U z),
    symmetric R hr v (mulV U z)]
  simp only [solve_form R W U hu]
  ring

theorem block_iff (R : Mat m m) (W : Mat m l) (B : Mat l l) (U : Mat m l)
    (hr : Sym R) (hp : PSD R) (hu : Solve R W U) :
    (∀ v z, 0 ≤ block R W B v z) ↔ PSD (schur B W U) := by
  constructor
  · intro h z
    have hz := h (mulV U z) z
    rw [complete R W B U hr hu, sub_self] at hz
    simpa [form] using hz
  · intro h v z
    rw [complete R W B U hr hu]
    exact add_nonneg (hp _) (h _)

theorem schur_iff (R : Mat m m) (W : Mat m l) (B : Mat l l)
    (U : Mat m l) (V : Mat l m)
    (hr : Sym R) (hp : PSD R) (hu : Solve R W U)
    (hb : Sym B) (hq : PSD B) (hv : Solve B (flip W) V) :
    PSD (schur B W U) ↔ PSD (schur R (flip W) V) := by
  rw [← block_iff R W B U hr hp hu, ← block_iff B (flip W) R V hb hq hv]
  have swap (v : Vec m) (z : Vec l) : block R W B v z = block B (flip W) R z v := by
    unfold block
    rw [flip_form]
    ring
  constructor
  · intro h z v
    rw [← swap]
    exact h v z
  · intro h v z
    rw [swap]
    exact h z v

/-- Cutoffs are specified by their least-integer characterizations. -/
def Cutoffs (d m N L : ℕ) : Prop :=
  d*m ≤ N^4 ∧ (∀ t < N, t^4 < d*m) ∧
  ∃ k : ℕ, L = min m k ∧ d*m ≤ 2^k ∧ ∀ t < k, 2^t < d*m

def prefixSample (digit : ℕ → ℕ → ℤ) (N L i : ℕ) : ℚ :=
  if i < L then ∑ n ∈ Icc 2 N, (digit N n : ℚ) / ((N : ℚ)^4 * (n : ℚ)^(6+i)) else 0

def kernel (i j : ℕ) : ℚ := 1 / (11 + (i : ℚ) + (j : ℚ))
def pole (i : ℕ) : ℚ := 1 / (5 + (i : ℚ))

theorem pole_split (i j : ℕ) :
    (pole i + pole j) * kernel i j =
      (pole i + 2) * kernel i j * (pole j + 2) - 4 * kernel i j - pole i * pole j := by
  unfold kernel pole
  field_simp
  <;> ring

theorem prime_split (x y x' y' : ℚ) :
    ((x+y)*(x'+y') - (x-y)*(x'-y'))/2 = x*y' + y*x' := by ring

def harmonic (i : ℕ) : ℚ := ∑ t ∈ range (6+i), 1 / ((t : ℚ)+1)
def mask (L : ℕ) (q : ℕ → ℚ) (i : ℕ) : ℚ := if i < L then q i else 0
def X (q : ℕ → ℚ) (i : ℕ) (k : Fin l) : ℚ := if k.val = i then q i else 0

private theorem ksym (i j : ℕ) : kernel i j = kernel j i := by
  unfold kernel
  rw [add_right_comm (11 : ℚ) (i : ℚ) (j : ℚ)]

private theorem picked (L : ℕ) (q : ℕ → ℚ) (i j : ℕ) :
    (∑ k : Fin L, X q i k * kernel j k.val) = mask L q i * kernel i j := by
  by_cases hi : i < L
  · rw [sum_eq_single (⟨i,hi⟩ : Fin L)]
    · simp [X, mask, hi, ksym j i]
    · intro k _ hne
      have hk : k.val ≠ i := fun e => hne (Fin.ext e)
      simp [X, hk]
    · simp
  · have hk (k : Fin L) : k.val ≠ i := by omega
    simp [X, mask, hi, hk]

def squares (s : ℚ) (L : ℕ) (q : ℕ → ℚ) (i j : ℕ) : ℚ :=
  ∑ k : Fin L, (X q i k + s * kernel i k.val) * (X q j k + s * kernel j k.val)

theorem squares_diff (L : ℕ) (q : ℕ → ℚ) (i j : ℕ) :
    (squares 1 L q i j - squares (-1) L q i j)/2 =
      (mask L q i + mask L q j) * kernel i j := by
  unfold squares
  rw [← sum_sub_distrib, Finset.sum_div,
    add_mul (mask L q i) (mask L q j), ← picked L q i j]
  have h := picked L q j i
  rw [ksym j i] at h
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

def ridge (m : ℕ) (i j : Fin m) : ℚ := if i = j then 1 / (2 * (m : ℚ)^2) else 0

def base (m L b e : ℕ) (q : ℕ → ℚ) : Mat m m := fun i j =>
  (b : ℚ) * ((harmonic i.val + harmonic j.val) * kernel i.val j.val) -
    (4 * (e : ℚ) + 1/10) * kernel i.val j.val +
    (e : ℚ) * (pole i.val + 2) * kernel i.val j.val * (pole j.val + 2) +
    ridge m i j + squares (-1) L q i.val j.val / 2

def large (m L b e : ℕ) (q : ℕ → ℚ) : Mat m m := fun i j =>
  ((b : ℚ) * (harmonic i.val + harmonic j.val) +
   (e : ℚ) * (pole i.val + pole j.val) -
   (mask L q i.val + mask L q j.val)) * kernel i.val j.val -
   kernel i.val j.val / 10 + ridge m i j

/-- Put the pole first. At e = 0 its column is zero with auxiliary
weight one, giving an independent unit pivot that can be discarded. -/
def columns (m L e : ℕ) (q : ℕ → ℚ) : Mat m (L+1) := fun i =>
  Fin.cons (α := fun _ => ℚ) (if e = 0 then 0 else pole i.val)
    (fun k : Fin L => X q i.val k + kernel i.val k.val)

def weight (L e : ℕ) : Vec (L+1) :=
  Fin.cons (α := fun _ => ℚ) (if e = 0 then 1 else (e : ℚ)) (fun _ : Fin L => 1/2)

def reciprocal (L e : ℕ) : Mat (L+1) (L+1) := fun i j =>
  if i = j then (weight L e i)⁻¹ else 0

def scaled (e : ℕ) (W : Mat m (l+1)) : Mat (l+1) m :=
  fun i j => weight l e i * W j i

theorem weight_pos (L e : ℕ) (i : Fin (L+1)) : 0 < weight L e i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · by_cases he : e = 0
    · simp [weight, he]
    · have hp : 0 < (e : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero he
      simpa [weight, he] using hp
  · norm_num [weight]

theorem reciprocal_sym (L e : ℕ) : Sym (reciprocal L e) := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp [reciprocal, h, Ne.symm h]

theorem reciprocal_psd (L e : ℕ) : PSD (reciprocal L e) := by
  intro z
  unfold form
  refine sum_nonneg fun i _ => ?_
  rw [sum_eq_single i]
  · rw [reciprocal, if_pos rfl, mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (weight_pos L e i).le)
  · intro j _ h
    simp [reciprocal, Ne.symm h]
  · simp

theorem reciprocal_solve (e : ℕ) (W : Mat m (l+1)) :
    Solve (reciprocal l e) (flip W) (scaled e W) := by
  intro i j
  rw [sum_eq_single i]
  · rw [reciprocal, if_pos rfl, scaled, flip, ← mul_assoc,
      inv_mul_cancel₀ (weight_pos l e i).ne', one_mul]
  · intro k _ h
    simp [reciprocal, Ne.symm h]
  · simp

theorem complement (m L b e : ℕ) (q : ℕ → ℚ) :
    schur (base m L b e q) (flip (columns m L e q)) (scaled e (columns m L e q)) =
    large m L b e q := by
  funext i j
  have hsum : (∑ k, columns m L e q i k * (weight L e k * columns m L e q j k)) =
      (e : ℚ) * (pole i.val * pole j.val) + squares 1 L q i.val j.val / 2 := by
    rw [Fin.sum_univ_succ]
    congr 1
    · by_cases he : e = 0 <;> simp [columns, weight, he] <;> ring
    · unfold squares
      rw [Finset.sum_div]
      refine sum_congr rfl fun k _ => ?_
      simp [columns, weight]
      <;> ring
  simp only [schur, flip, scaled, hsum, base, large]
  linear_combination -(e : ℚ) * pole_split i.val j.val - squares_diff L q i.val j.val

theorem base_sym (m L b e : ℕ) (q : ℕ → ℚ) : Sym (base m L b e q) := by
  intro i j
  have hr : ridge m i j = ridge m j i := by
    by_cases h : i = j
    · subst j; rfl
    · simp [ridge, h, Ne.symm h]
  have hs : squares (-1) L q i.val j.val = squares (-1) L q j.val i.val := by
    unfold squares
    refine sum_congr rfl fun _ _ => ?_
    exact mul_comm _ _
  unfold base
  rw [hr, hs, ksym i.val j.val]
  ring

/-- The order-m positive solve is checked by multiplication. No matrix
inverse enters the certificate. Positivity of the base remains an input. -/
theorem short_iff (m L b e : ℕ) (q : ℕ → ℚ) (U : Mat m (L+1))
    (hp : PSD (base m L b e q))
    (hu : Solve (base m L b e q) (columns m L e q) U) :
    PSD (schur (reciprocal L e) (columns m L e q) U) ↔ PSD (large m L b e q) := by
  rw [← complement m L b e q]
  exact schur_iff _ _ _ _ _ (base_sym m L b e q) hp hu (reciprocal_sym L e) (reciprocal_psd L e)
    (reciprocal_solve e _)

/-- Scalar transfer on one restricted direction. A, T are the squared norm
divided by n² and m² respectively, so 0 ≤ T ≤ A. C is the Cauchy form,
P the prefix kernel, H the exact kernel and G the frozen smaller grid. -/
theorem margin (A T C P H G : ℝ) (hle : T ≤ A)
    (hshort : 0 ≤ P - C/10 + T/2) (htail : P - H ≤ C/10 + T/10)
    (hgrid : H + 17/22*A ≤ G) : 19/110*A ≤ G := by
  linarith

end FRONTIER10B.C05
