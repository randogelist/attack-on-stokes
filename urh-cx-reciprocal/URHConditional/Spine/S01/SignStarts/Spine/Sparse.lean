import URHConditional.Spine.S01.SignStarts.Spine.Reduction

/-!
A finite proof of the support bound. Move one pole at a time from the
negative block of a Cauchy matrix to the positive block. The same linear
transformation works at shift zero and at shift k/2. It preserves the
unshifted form, and its loss on the shifted form is controlled by one
factor. Only real finite sums and Cauchy positivity enter the proof.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace URHConditional.S01Core.SignStarts
namespace SparseAux
open Baseline
variable {m : ℕ}

/-- The two blocks are orthogonal. -/
def K (a b : ℝ) : ℝ :=
  if 0 < a then
    if 0 < b then 1 / (|a| + |b|) else 0
  else
    if 0 < b then 0 else 1 / (|a| + |b|)

def energy (p : Fin m → ℝ) (d : ℝ) (v : Fin m → ℝ) : ℝ :=
  ∑ i, v i * ∑ j, v j * K (p i + d) (p j + d)

theorem energy_nonneg (p : Fin m → ℝ) (d : ℝ) (v : Fin m → ℝ)
    (hp : ∀ i, p i + d ≠ 0) : 0 ≤ energy p d v := by
  let u (i : Fin m) := |p i + d|
  let l (i : Fin m) := if 0 < p i + d then v i else 0
  let r (i : Fin m) := if 0 < p i + d then 0 else v i
  have hu (i : Fin m) : 0 < u i := abs_pos.mpr (hp i)
  have he : energy p d v = cform u l + cform u r := by
    unfold energy cform
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : 0 < p i + d <;> by_cases hj : 0 < p j + d <;>
      simp only [K, u, l, r, hi, hj, if_true, if_false] <;> ring
  rw [he]
  exact add_nonneg (cauchy_psd u hu l) (cauchy_psd u hu r)

/-- A finite Schur product argument, eliminating the first Cauchy factor. -/
def productForm (x y v : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * (1/(x i + x j)) * v j * (1/(y i + y j))

theorem product_nonneg (x y : Fin m → ℝ) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (v : Fin m → ℝ) : 0 ≤ productForm x y v := by
  suffices all : ∀ S : Finset (Fin m), ∀ w : Fin m → ℝ,
      (∀ i, i ∉ S → w i = 0) → 0 ≤ productForm x y w from
    all Finset.univ v (fun i hi => (hi (Finset.mem_univ _)).elim)
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro w hw
      have z (i : Fin m) : w i = 0 := hw i (by simp)
      simp [productForm, z]
  | @insert k S hk ih =>
      intro w hw
      let a := x k
      let u (i : Fin m) := w i / (x i + a)
      let z (i : Fin m) := (x i - a) * u i
      have ha : 0 < a := hx k
      have hz : 0 ≤ productForm x y z := by
        apply ih
        intro i hi
        by_cases e : i = k
        · subst i
          simp [z, a]
        · have hb := hw i (by simp [e, hi])
          simp [z, u, hb]
      have he : productForm x y w = 2*a * cform y u + productForm x y z := by
        unfold productForm cform
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 := hx i
        have h2 := hx j
        have h3 := hy i
        have h4 := hy j
        dsimp only [z, u]
        field_simp <;> ring
      rw [he]
      exact add_nonneg (mul_nonneg (by positivity) (cauchy_psd y hy u)) hz

theorem positive_shift (x : Fin m → ℝ) (hx : ∀ i, 0 < x i)
    (d : ℝ) (hd : 0 ≤ d) (v : Fin m → ℝ) : energy x d v ≤ energy x 0 v := by
  let y (i : Fin m) := x i + d
  have hy (i : Fin m) : 0 < y i := add_pos_of_pos_of_nonneg (hx i) hd
  have he : energy x 0 v = energy x d v + 2*d * productForm x y v := by
    unfold energy productForm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := hx i
    have hj := hx j
    have hi' : 0 < x i + d := hy i
    have hj' : 0 < x j + d := hy j
    simp only [K, y, add_zero, if_pos hi, if_pos hj, if_pos hi', if_pos hj',
      abs_of_pos hi, abs_of_pos hj, abs_of_pos hi', abs_of_pos hj']
    field_simp <;> ring
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (product_nonneg x y hx hy v))

def lifted (a b x u v : ℝ) : ℝ :=
  u * (v * K a b + (1-v) * K a x) +
    (1-u) * (v * K x b + (1-v) * K x x)

def scale (a x : ℝ) : ℝ := |a| / (|a|+x)
def rem (a x : ℝ) : ℝ := 1 / (|a|+x)

/-- The remainder is a diagonal congruence of the old kernel plus a square. -/
theorem entry (a b x y : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : 0 < x) (hy : 0 < y) (ha' : a-x ≠ 0) (hb' : b-x ≠ 0) :
    (x/y)^2 * lifted a b x ((a+y)/(a-x)) ((b+y)/(b-x)) =
      K a b + ((x/y)^2 - 1) *
        (scale a x * scale b x * K a b + (x/2) * rem a x * rem b x) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;>
    rcases lt_or_gt_of_ne hb with hb | hb
  · have hna := not_lt.mpr ha.le
    have hnb := not_lt.mpr hb.le
    have h1 : 0 < -a := neg_pos.mpr ha
    have h2 : 0 < -b := neg_pos.mpr hb
    simp only [lifted, scale, rem, K, if_neg hna, if_neg hnb, if_pos hx,
      abs_of_neg ha, abs_of_neg hb, abs_of_pos hx]
    field_simp <;> ring
  · have hna := not_lt.mpr ha.le
    have h1 : 0 < -a := neg_pos.mpr ha
    simp only [lifted, scale, rem, K, if_neg hna, if_pos hb, if_pos hx,
      abs_of_neg ha, abs_of_pos hb, abs_of_pos hx]
    field_simp <;> ring
  · have hnb := not_lt.mpr hb.le
    have h2 : 0 < -b := neg_pos.mpr hb
    simp only [lifted, scale, rem, K, if_pos ha, if_neg hnb, if_pos hx,
      abs_of_pos ha, abs_of_neg hb, abs_of_pos hx]
    field_simp <;> ring
  · simp only [lifted, scale, rem, K, if_pos ha, if_pos hb, if_pos hx,
      abs_of_pos ha, abs_of_pos hb, abs_of_pos hx]
    field_simp <;> ring

def move (j : Fin m) (A v : Fin m → ℝ) (i : Fin m) : ℝ :=
  A i * v i + if i = j then ∑ l, (1-A l) * v l else 0

theorem move_sum (j : Fin m) (A p q v : Fin m → ℝ) (d r : ℝ)
    (hj : A j = 0) (hq : q j = r) (ho : ∀ i, i ≠ j → q i = p i)
    (f : ℝ → ℝ) :
    (∑ i, move j A v i * f (q i+d)) =
      ∑ i, v i * (A i * f (p i+d) + (1-A i) * f (r+d)) := by
  let Z := ∑ l, (1-A l) * v l
  calc
    _ = (∑ i, A i * v i * f (p i+d)) +
        ∑ i, if i = j then Z * f (r+d) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · subst i
        simp [move, hj, hq, Z]
      · simp [move, hi, ho i hi]
    _ = (∑ i, A i * v i * f (p i+d)) + Z * f (r+d) := by simp
    _ = _ := by
      dsimp only [Z]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

theorem move_energy (j : Fin m) (A p q v : Fin m → ℝ) (d r : ℝ)
    (hj : A j = 0) (hq : q j = r) (ho : ∀ i, i ≠ j → q i = p i) :
    energy q d (move j A v) = ∑ i, ∑ l, v i * v l *
      lifted (p i+d) (p l+d) (r+d) (A i) (A l) := by
  have h := move_sum j A p q v d r hj hq ho
  unfold energy
  rw [h (fun z => ∑ l, move j A v l * K z (q l+d))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (K (p i+d)), h (K (r+d))]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold lifted
  ring

def coeff (p : Fin m → ℝ) (r : ℝ) (i : Fin m) : ℝ := (p i+r) / (p i-r)

/-- One transformation works simultaneously for the shifted and unshifted
forms. The surplus U is nonnegative and is multiplied by zero at d = 0. -/
theorem move_identity (j : Fin m) (p q v : Fin m → ℝ) (d r : ℝ)
    (hd : 0 ≤ d) (hr : d < r) (hp : ∀ i, p i+d ≠ 0) (hn : ∀ i, p i ≠ r)
    (hj : p j = -r) (hq : q j = r) (ho : ∀ i, i ≠ j → q i = p i) :
    ∃ U : ℝ, 0 ≤ U ∧
      ((r+d)/(r-d))^2 * energy q d (move j (coeff p r) v) =
        energy p d v + (((r+d)/(r-d))^2 - 1) * U := by
  let x := r+d
  let y := r-d
  let A := coeff p r
  let u (i : Fin m) := v i * scale (p i+d) x
  let z (i : Fin m) := v i * rem (p i+d) x
  have hx : 0 < x := add_pos_of_pos_of_nonneg (hd.trans_lt hr) hd
  have hy : 0 < y := sub_pos.mpr hr
  have hA (i : Fin m) : A i = (p i+d+y)/(p i+d-x) := by
    dsimp only [A, coeff, x, y]
    rw [show p i+d+(r-d) = p i+r by ring, show p i+d-(r+d) = p i-r by ring]
  have hne (i : Fin m) : p i+d-x ≠ 0 := by
    dsimp only [x]
    rw [show p i+d-(r+d) = p i-r by ring]
    exact sub_ne_zero.mpr (hn i)
  have he (i l : Fin m) : (x/y)^2 * lifted (p i+d) (p l+d) x (A i) (A l) =
      K (p i+d) (p l+d) + ((x/y)^2-1) *
        (scale (p i+d) x * scale (p l+d) x * K (p i+d) (p l+d) +
          (x/2) * rem (p i+d) x * rem (p l+d) x) := by
    rw [hA, hA]
    exact entry _ _ _ _ (hp i) (hp l) hx hy (hne i) (hne l)
  have hj' : A j = 0 := by simp [A, coeff, hj]
  refine ⟨energy p d u + (x/2) * (∑ i, z i)^2,
    add_nonneg (energy_nonneg _ _ _ hp) (mul_nonneg (by positivity) (sq_nonneg _)), ?_⟩
  change (x/y)^2 * energy q d (move j A v) = energy p d v +
    ((x/y)^2 - 1) * (energy p d u + (x/2) * (∑ i, z i)^2)
  rw [move_energy j A p q v d r hj' hq ho]
  rw [pow_two (∑ i, z i), Finset.sum_mul]
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  dsimp only [u, z]
  have h := he i l
  dsimp only [x] at h ⊢
  linear_combination v i * v l * h

def pole (S : Finset (Fin m)) (i : Fin m) : ℝ := if i ∈ S then -node i else node i

theorem node_gt (k : ℕ) (hk : k ≤ 10) (i : Fin m) : (k : ℝ)/2 < node i := by
  have hk' : (k : ℝ) ≤ 10 := by exact_mod_cast hk
  unfold node
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem pole_ne (S : Finset (Fin m)) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ i : Fin m, d < node i) (i : Fin m) : pole S i + d ≠ 0 := by
  unfold pole
  split <;> intro he <;> linarith [h i]

theorem factor_eq (k : ℕ) (i : Fin m) :
    factor k i.val = (node i + (k : ℝ)/2)/(node i - (k : ℝ)/2) := by
  unfold factor node
  rw [show 2*(i.val : ℝ)+11+(k : ℝ) = 2*(11/2+(i.val : ℝ)+(k : ℝ)/2) by ring,
      show 2*(i.val : ℝ)+11-(k : ℝ) = 2*(11/2+(i.val : ℝ)-(k : ℝ)/2) by ring]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

theorem flip (k : ℕ) (hk : k ≤ 10) (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S)
    (v : Fin m → ℝ) :
    ∃ w : Fin m → ℝ,
      energy (pole (insert j S)) ((k : ℝ)/2) v ≤
        (factor k j.val)^2 * energy (pole S) ((k : ℝ)/2) w ∧
      energy (pole S) 0 w = energy (pole (insert j S)) 0 v := by
  let p := pole (insert j S)
  let q := pole S
  let r := node j
  let d := (k : ℝ)/2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hr : d < r := node_gt k hk j
  have hr0 : 0 < r := node_pos j
  have hj' : p j = -r := by simp [p, pole, r]
  have hq : q j = r := by simp [q, pole, hj, r]
  have ho (i : Fin m) (hi : i ≠ j) : q i = p i := by simp [q, p, pole, hi]
  have hn (i : Fin m) : p i ≠ r := by
    dsimp only [p, pole, r]
    split
    · intro he
      linarith [node_pos i, node_pos j]
    · rename_i hi
      intro he
      unfold node at he
      have hval : (i.val : ℝ) = (j.val : ℝ) := add_left_cancel he
      have hij : i = j := Fin.ext (by exact_mod_cast hval)
      exact hi (by simp [hij])
  obtain ⟨U, hU, h₁⟩ := move_identity j p q v d r hd hr
    (pole_ne (insert j S) d hd (node_gt k hk)) hn hj' hq ho
  obtain ⟨V, _, h₀⟩ := move_identity j p q v 0 r le_rfl hr0
    (pole_ne (insert j S) 0 le_rfl node_pos) hn hj' hq ho
  refine ⟨move j (coeff p r) v, ?_, ?_⟩
  · have hfac : factor k j.val = (r+d)/(r-d) := factor_eq k j
    rw [← hfac] at h₁
    have hc : 0 ≤ (factor k j.val)^2 - 1 := by
      nlinarith [one_le_factor k j.val hk]
    exact (le_add_of_nonneg_right (mul_nonneg hc hU)).trans_eq h₁.symm
  · simpa only [add_zero, sub_zero, div_self hr0.ne', one_pow, one_mul, sub_self,
      zero_mul] using h₀

theorem finite_bound (k : ℕ) (hk : k ≤ 10) (S : Finset (Fin m)) (v : Fin m → ℝ) :
    energy (pole S) ((k : ℝ)/2) v ≤
      (∏ i ∈ S, factor k i.val)^2 * energy (pole S) 0 v := by
  induction S using Finset.induction_on generalizing v with
  | empty =>
      have he : pole (∅ : Finset (Fin m)) = node := by
        funext i
        simp [pole]
      rw [he, Finset.prod_empty, one_pow, one_mul]
      exact positive_shift node node_pos ((k : ℝ)/2) (by positivity) v
  | @insert j S hj ih =>
      obtain ⟨w, hw, hw0⟩ := flip k hk S j hj v
      rw [Finset.prod_insert hj, mul_pow, mul_assoc, ← hw0]
      exact hw.trans (mul_le_mul_of_nonneg_left (ih w) (sq_nonneg _))

/-- The Cauchy energy is the integral. The moment convention uses twice it. -/
theorem from_support (v : Fin m → ℝ) (S : Finset (Fin m))
    (hS : ∀ i, v i ≠ 0 → i ∈ S) (k : ℕ) (hk : k ≤ 10) :
    2 * energy (pole S) ((k : ℝ)/2) v = realMoment v k := by
  simp only [energy, realMoment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have hi' : -node i + (k : ℝ)/2 < 0 := by linarith [node_gt k hk i]
  have hj' : -node j + (k : ℝ)/2 < 0 := by linarith [node_gt k hk j]
  have he : -(-node i + (k : ℝ)/2) + -(-node j + (k : ℝ)/2) =
      11 - (k : ℝ) + (i.val : ℝ) + (j.val : ℝ) := by unfold node; ring
  simp only [pole, if_pos (hS i hi), if_pos (hS j hj), K, if_neg (not_lt.mpr hi'.le),
    if_neg (not_lt.mpr hj'.le), abs_of_neg hi', abs_of_neg hj', he]
  simp only [div_eq_mul_inv]
  ring

end SparseAux

/-- The support comparison follows from the finite Cauchy transformations. -/
theorem sparseBound : SparseBound := by
  classical
  intro m v k hk
  let S := Finset.univ.filter fun i : Fin m => v i ≠ 0
  have hS (i : Fin m) (hi : v i ≠ 0) : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have he : cost k (realSupport v) = ∏ i ∈ S, factor k i.val := by
    change (∏ a ∈ S.image Fin.val, factor k a) = _
    have hinj : Set.InjOn Fin.val (S : Set (Fin m)) := fun _ _ _ _ hij => Fin.ext hij
    rw [Finset.prod_image hinj]
  have h := SparseAux.finite_bound k hk S v
  have h0 := SparseAux.from_support v S hS 0 (by decide)
  rw [Nat.cast_zero, zero_div] at h0
  rw [← SparseAux.from_support v S hS k hk, ← h0, he]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (mul_left_comm _ _ _)

end URHConditional.S01Core.SignStarts
end

#print axioms URHConditional.S01Core.SignStarts.sparseBound
