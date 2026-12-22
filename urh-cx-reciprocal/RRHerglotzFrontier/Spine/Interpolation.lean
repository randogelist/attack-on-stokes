import RRHerglotzFrontier.Spine.E09DyadicCompression
import RRHerglotzFrontier.Spine.Geometry
import RRHerglotzFrontier.Spine.Primitive
import Mathlib.Data.Nat.Choose.Bounds

/-!
Finite interpolation for the consecutive dyadic grid.
All calculations before the final comparison are rational.
The difference operator uses the convention D = identity minus shift.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace URHConditional.RRHerglotzFrontier

open scoped BigOperators
namespace DiffBound

def df (f : ℕ → ℚ) (i : ℕ) : ℚ := f i - f (i+1)

def dif : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, f => f
  | k+1, f => df (dif k f)

theorem dif_succ (k : ℕ) (f : ℕ → ℚ) : dif (k+1) f = dif k (df f) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg df ih

theorem dif_add (k : ℕ) (f g : ℕ → ℚ) (i : ℕ) :
    dif k (fun j => f j + g j) i = dif k f i + dif k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [dif, df, ih]; ring

theorem dif_sub (k : ℕ) (f g : ℕ → ℚ) (i : ℕ) :
    dif k (fun j => f j - g j) i = dif k f i - dif k g i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [dif, df, ih]; ring

theorem dif_scale (k : ℕ) (a : ℚ) (f : ℕ → ℚ) (i : ℕ) :
    dif k (fun j => a * f j) i = a * dif k f i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [dif, df, ih]; ring

theorem dif_sum {ι : Type} (s : Finset ι) (k : ℕ) (g : ι → ℕ → ℚ) (i : ℕ) :
    dif k (fun j => ∑ a ∈ s, g a j) i = ∑ a ∈ s, dif k (g a) i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [dif, df, ih, Finset.sum_sub_distrib]

theorem dif_shift (k : ℕ) (f : ℕ → ℚ) (i : ℕ) :
    dif k (fun j => f (j+1)) i = dif k f (i+1) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [dif, df, ih]

theorem dif_const (k : ℕ) (a : ℚ) (i : ℕ) :
    dif (k+1) (fun _ => a) i = 0 := by
  induction k generalizing i with
  | zero => simp [dif, df]
  | succ k ih =>
    change dif (k+1) _ i - dif (k+1) _ (i+1) = _
    rw [ih, ih, sub_zero]

/-- Discrete Rolle estimate. A function zero on a run of k lattice points has
its value controlled by the k-th difference, in either extrapolation direction. -/
theorem extrapolate (r k a x : ℕ) (f : ℕ → ℚ) (M : ℚ)
    (left : a + k ≤ x + 1 + r) (right : x ≤ a + r)
    (hz : ∀ i, a ≤ i → i < a + k → f i = 0)
    (hd : ∀ i, min a x ≤ i → i + k ≤ max (a+k-1) x → |dif k f i| ≤ M)
    (hM : 0 ≤ M) :
    |f x| ≤ (r.choose k : ℚ) * M := by
  induction r generalizing k a x f with
  | zero =>
    cases k with
    | zero => simpa [dif] using hd x (min_le_right _ _) (by simp)
    | succ k =>
      rw [hz x (by omega) (by omega), abs_zero]
      positivity
  | succ r ih =>
    cases k with
    | zero => simpa [dif] using hd x (min_le_right _ _) (by simp)
    | succ k =>
      by_cases hx : a ≤ x ∧ x < a + (k+1)
      · rw [hz x hx.1 hx.2, abs_zero]
        positivity
      have hdf : ∀ i, a ≤ i → i < a + k → df f i = 0 := by
        intro i hi hj
        unfold df
        rw [hz i hi (by omega), hz (i+1) (by omega) (by omega), sub_zero]
      rw [Nat.choose_succ_succ]
      push_cast
      by_cases hb : x < a
      · have hv := ih (k+1) a (x+1) f (by omega) (by omega) hz
          (fun i hi hj => hd i (by omega) (by omega))
        have hu := ih k a x (df f) (by omega) (by omega) hdf (by
          intro i hi hj
          rw [← dif_succ]
          apply hd i hi
          omega)
        have eq : f x = df f x + f (x+1) := by unfold df; ring
        calc
          |f x| = |df f x + f (x+1)| := congrArg abs eq
          _ ≤ |df f x| + |f (x+1)| := abs_add_le _ _
          _ ≤ _ := by linarith
      · have hv := ih (k+1) a (x-1) f (by omega) (by omega) hz
          (fun i hi hj => hd i (by omega) (by omega))
        have hu := ih k a (x-1) (df f) (by omega) (by omega) hdf (by
          intro i hi hj
          rw [← dif_succ]
          apply hd i (by omega)
          omega)
        have eq : f x = f (x-1) - df f (x-1) := by
          unfold df
          rw [show x - 1 + 1 = x by omega]
          ring
        calc
          |f x| = |f (x-1) - df f (x-1)| := congrArg abs eq
          _ ≤ |f (x-1)| + |df f (x-1)| := abs_sub _ _
          _ ≤ _ := by linarith

/-- An affine factor raises the vanishing-difference order by at most one. -/
theorem affine (n : ℕ) (f : ℕ → ℚ) (h : ∀ i, dif n f i = 0) (p q : ℚ) :
    ∀ i, dif (n+1) (fun j => (p*j+q)*f j) i = 0 := by
  induction n generalizing f with
  | zero =>
    intro i
    change ∀ i, f i = 0 at h
    simp [dif, df, h]
  | succ n ih =>
    intro i
    rw [dif_succ (n+1)]
    have eq : df (fun j => (p*j+q)*f j) =
        fun j => (p*j+q)*df f j - p*f (j+1) := by
      funext j
      simp only [df, Nat.cast_add, Nat.cast_one]
      ring
    rw [eq, dif_sub, dif_scale, dif_shift, h]
    rw [ih (df f) (by intro j; rw [← dif_succ]; exact h j) i]
    ring

theorem binom_factor (p q : ℤ) (n k : ℕ) (f : ℕ → ℚ)
    (h : ∀ i, dif k f i = 0) :
    ∀ i, dif (k+n) (fun j => binomQ (p*j+q) n * f j) i = 0 := by
  induction n with
  | zero => simpa [binomQ] using h
  | succ n ih =>
    intro i
    have eq : (fun j : ℕ => binomQ (p*j+q) (n+1) * f j) =
        fun j : ℕ => (((p : ℚ)/(n+1))*j+((q : ℚ)-n)/(n+1)) *
          (binomQ (p*j+q) n * f j) := by
      funext j
      unfold binomQ
      rw [Finset.prod_range_succ, Nat.factorial_succ]
      push_cast
      rw [div_mul_eq_div_div]
      ring
    rw [eq]
    exact affine _ _ ih _ _ i

/-- Complete monotonicity on a finite integer interval. -/
def CM (N : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ k i, i+k ≤ N → 0 ≤ dif k f i

theorem CM.mass {N : ℕ} {f : ℕ → ℚ} (hm : CM N f) (n r : ℕ) :
    ∀ a b, a+b+n+r ≤ N →
      ((n+r).choose r : ℚ) * dif (b+r) f (a+n) ≤ dif b f a := by
  induction n generalizing r with
  | zero =>
    induction r with
    | zero => intro a b hab; simp
    | succ r ih =>
      intro a b hab
      have h := ih a (b+1) (by omega)
      have hd : dif (b+1) f a ≤ dif b f a :=
        sub_le_self _ (hm b (a+1) (by omega))
      simpa only [Nat.zero_add, Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul,
        show b+1+r = b+(r+1) by omega] using h.trans hd
  | succ n ih =>
    induction r with
    | zero =>
      intro a b hab
      have h := ih 0 (a+1) b (by omega)
      have hd : dif b f (a+1) ≤ dif b f a := by
        exact sub_nonneg.mp (hm (b+1) a (by omega))
      simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        show a+1+n = a+n.succ by omega] using h.trans hd
    | succ r hh =>
      intro a b hab
      have h₁ := ih (r+1) (a+1) b (by omega)
      have h₂ := hh a (b+1) (by omega)
      rw [show a+1+n = a+n.succ by omega] at h₁
      rw [show b+1+r = b+(r+1) by omega] at h₂
      rw [show n.succ + r.succ = (n.succ + r).succ by omega, Nat.choose_succ_succ]
      rw [show n+(r+1) = n.succ+r by omega] at h₁
      push_cast
      change _ ≤ dif b f a - dif b f (a+1) at h₂
      linarith

theorem CM.choose {N : ℕ} {f : ℕ → ℚ} (hm : CM N f) (n r : ℕ) (hn : n+r ≤ N) :
    ((n+r).choose r : ℚ) * dif r f n ≤ f 0 := by
  simpa [dif] using hm.mass n r 0 0 (by omega)

theorem CM.weight {N : ℕ} {f : ℕ → ℚ} (hm : CM N f) (n r : ℕ) (hn : n+r ≤ N)
    (A : ℕ) (ha : A ≤ n+1) :
    (A : ℚ)^r * dif r f n ≤ (r.factorial : ℚ) * f 0 := by
  have hh : A^r ≤ r.factorial * (n+r).choose r := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose]
    exact (Nat.pow_le_pow_left ha r).trans (Nat.pow_succ_le_ascFactorial n.succ r)
  calc
    _ ≤ ((r.factorial : ℚ) * (n+r).choose r) * dif r f n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (hm r n hn)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm.choose n r hn) (by positivity)

def errAt (L : Input) (m : ℕ) (i : Fin m) (f : ℕ → ℚ) : ℚ :=
  f (3+i.val) - ∑ j : Node L m, W L m i j * f (3+j.val.val)

private def wPoly (L : Input) (m : ℕ) (i : Fin m) (j : Node L m) (x : ℕ) : ℚ :=
  let l := degreeCount L m
  let a := middle m l i.val
  let r := j.val.val - a
  if block i.val ≠ block j.val.val then 0
  else binomQ (1*(x : ℤ)+(-(3:ℤ)-a)) r *
    binomQ ((-1)*(x : ℤ)+((a : ℤ) + l - 1 + 3)) (l-1-r)

private theorem wPoly_dif (L : Input) (m : ℕ) (i : Fin m)
    (h : ¬ spanLen m i.val < 2 * degreeCount L m)
    (hl : 1 ≤ degreeCount L m) (j : Node L m) (x : ℕ) :
    dif (degreeCount L m) (wPoly L m i j) x = 0 := by
  let l := degreeCount L m
  let a := middle m l i.val
  let r := j.val.val - a
  rcases central_geometry L m i h with ⟨_,_,_,_,_,_,geo⟩
  by_cases hb : block i.val ≠ block j.val.val
  · have eq : wPoly L m i j = fun _ => 0 := by
      funext y
      simp only [wPoly, if_pos hb]
    rw [eq]
    obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (show degreeCount L m ≠ 0 by omega)
    rw [hp]
    exact dif_const p 0 x
  · have hj : a ≤ j.val.val ∧ j.val.val < a+l := geo j (not_not.mp hb).symm
    have hr : r < l := by dsimp [r]; omega
    let V : ℕ → ℚ := fun t => binomQ ((-1)*(t : ℤ)+((a : ℤ) + l - 1 + 3)) (l-1-r)
    have hv : ∀ t, dif (1+(l-1-r)) V t = 0 := by
      simpa only [V, mul_one] using binom_factor (-1) ((a : ℤ)+l-1+3) (l-1-r) 1
        (fun _ => 1) (dif_const 0 1)
    have hh := binom_factor 1 (-(3:ℤ)-a) r _ V hv x
    rw [show 1+(l-1-r)+r = l by omega] at hh
    have eq : wPoly L m i j =
        fun t : ℕ => binomQ (1*(t : ℤ)+(-(3:ℤ)-a)) r * V t := by
      funext t
      simp only [wPoly, if_neg hb] <;> rfl
    rw [eq]
    exact hh

private theorem wPoly_eval (L : Input) (m : ℕ) (i : Fin m)
    (h : ¬ spanLen m i.val < 2 * degreeCount L m)
    (j : Node L m) (k : Fin m) (hk : block k.val = block i.val) :
    wPoly L m i j (3+k.val) = W L m k j := by
  have hs : spanLen m k.val = spanLen m i.val := by
    simp only [spanLen, «first», hk]
  have ha : middle m (degreeCount L m) k.val = middle m (degreeCount L m) i.val := by
    simp only [middle, «first», hs, hk]
  simp only [wPoly, W, hs, ha, hk, if_neg h]
  rw [show 1*((3+k.val:ℕ):ℤ)+(-(3:ℤ) - middle m (degreeCount L m) i.val) =
    (k.val:ℤ) - middle m (degreeCount L m) i.val by omega,
    show (-1)*((3+k.val:ℕ):ℤ)+((middle m (degreeCount L m) i.val:ℤ) +
      degreeCount L m - 1 + 3) =
       (middle m (degreeCount L m) i.val:ℤ) + degreeCount L m - 1 - k.val by omega]

def rate (L : Input) (m : ℕ) : ℚ := (3/4 : ℚ)^(degreeCount L m)

/-- A CM majorant controls just the last difference. This also applies
    to the residual in the other coordinate. -/
theorem errAt_le (L : Input) (m : ℕ) (i : Fin m) (hl : 1 ≤ degreeCount L m)
    (f g : ℕ → ℚ) (hg : CM (m+2) g)
    (c : ℚ) (hc : 0 ≤ c)
    (hd : ∀ n, n + degreeCount L m ≤ m+2 →
      |dif (degreeCount L m) f n| ≤ c * dif (degreeCount L m) g n) :
    |errAt L m i f| ≤ rate L m * (c * g 0) := by
  have hg0 : 0 ≤ g 0 := hg 0 0 (by omega)
  have he (k : Fin m) (hk : k ∈ chosen L m) :
      f (3+k.val) - ∑ j : Node L m, W L m k j * f (3+j.val.val) = 0 := by
    let z : Node L m := ⟨k,hk⟩
    change f (3+z.val.val) - ∑ j : Node L m, W L m z.val j * f (3+j.val.val) = 0
    simp [W_cardinal, ite_mul]
  by_cases h : spanLen m i.val < 2 * degreeCount L m
  · have hi : i ∈ chosen L m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩
    unfold errAt
    rw [he i hi, abs_zero]
    unfold rate
    positivity
  let l := degreeCount L m
  let a := middle m l i.val
  let A := block i.val
  rcases central_geometry L m i h with ⟨ha,hb,hi,hu,⟨r,hr,h₀,h₁⟩,hc',_⟩
  let v : ℕ → ℚ := fun n => f n - ∑ j : Node L m, f (3+j.val.val) * wPoly L m i j n
  have hv (k : Fin m) (hk : block k.val = block i.val) :
      v (3+k.val) = errAt L m k f := by
    unfold v errAt
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [wPoly_eval L m i h j k hk, mul_comm]
  have hz : ∀ n, 3+a ≤ n → n < 3+a+l → v n = 0 := by
    intro n h₁' h₂'
    change a+l ≤ m at hu
    let k : Fin m := ⟨n-3, by omega⟩
    have hk : k.val = n-3 := rfl
    obtain ⟨h₃,h₄⟩ := hc' k (by change a ≤ k.val; omega)
      (by change k.val < a+l; omega)
    have eq : 3+k.val=n := by omega
    exact (congrArg v eq.symm).trans ((hv k h₃).trans (he k h₄))
  have hap : 0 < (A : ℚ) := by exact_mod_cast ha
  have hap' := pow_pos hap l
  let M := (l.factorial : ℚ) * (c * g 0) / (A : ℚ)^l
  have hM : 0 ≤ M := by unfold M; positivity
  have hD (n : ℕ) (hn : min (3+a) (3+i.val) ≤ n)
      (hn' : n + l ≤ max (3+a+l-1) (3+i.val)) : |dif l v n| ≤ M := by
    change a+l ≤ m at hu
    change A ≤ 3+a at hb
    change A ≤ 3+i.val at hi
    have hng : n+l ≤ m+2 := by omega
    have hA : A ≤ n+1 := by omega
    have eq : dif l v n = dif l f n := by
      dsimp only [v]
      rw [dif_sub, dif_sum Finset.univ l
        (fun j t => f (3+j.val.val) * wPoly L m i j t)]
      simp only [dif_scale, l, wPoly_dif L m i h hl, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [eq]
    refine le_trans (hd n hng) ?_
    apply (le_div_iff₀ hap').mpr
    calc
      _ = c * ((A : ℚ)^l * dif l g n) := by dsimp [l]; ring
      _ ≤ c * ((l.factorial : ℚ) * g 0) :=
        mul_le_mul_of_nonneg_left (hg.weight n l hng A hA) hc
      _ = _ := by ring

  change a+l ≤ i.val+1+r at h₀
  change i.val ≤ a+r at h₁
  rw [← hv i rfl]
  refine le_trans (extrapolate r l (3+a) (3+i.val) v M (by omega) (by omega) hz hD hM) ?_
  have hfac : (r.choose l : ℚ) * (l.factorial : ℚ) ≤ (r : ℚ)^l := by
    rw [mul_comm]
    exact_mod_cast (show l.factorial * r.choose l ≤ r^l by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow r l)
  have hrat : (r : ℚ) ≤ (3/4 : ℚ) * A := by
    have hr' : 4*(r : ℚ) ≤ 3*A := by exact_mod_cast hr
    linarith
  calc
    _ = ((r.choose l : ℚ) * l.factorial) * (c*g 0) / (A : ℚ)^l := by
      unfold M
      ring
    _ ≤ ((3/4 : ℚ)*A)^l * (c*g 0) / (A : ℚ)^l :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hfac.trans (pow_le_pow_left₀ (by positivity) hrat l))
          (by positivity)) hap'.le
    _ = _ := by
      change _ = (3/4 : ℚ)^l * (c*g 0)
      rw [mul_pow]
      field_simp

def CMto (N r : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ k, k ≤ r → ∀ i, i+k ≤ N → 0 ≤ dif k f i

theorem mul_step (k : ℕ) (f g : ℕ → ℚ) :
    dif (k+1) (fun n => f n * g n) =
      fun n => dif k (fun j => df f j * g j) n +
        dif k (fun j => f (j+1) * df g j) n := by
  rw [dif_succ]
  have eq : df (fun n => f n * g n) =
      fun j => df f j * g j + f (j+1) * df g j := by
    funext j
    unfold df
    ring
  funext n
  rw [eq, dif_add]

theorem CMto.mul {r : ℕ} : ∀ {N : ℕ} {f g : ℕ → ℚ}, CMto N r f → CMto N r g →
    CMto N r (fun i => f i * g i) := by
  induction r with
  | zero =>
    intro N f g hf hg k hk i hi
    have : k = 0 := by omega
    subst k
    exact mul_nonneg (hf 0 le_rfl i hi) (hg 0 le_rfl i hi)
  | succ r ih =>
    intro N f g hf hg k hk i hi
    cases k with
    | zero => exact mul_nonneg (hf 0 (by omega) i hi) (hg 0 (by omega) i hi)
    | succ k =>
      rw [mul_step]
      have hdf : CMto (N-1) r (df f) := by
        intro j hj n hn
        rw [← dif_succ]
        exact hf _ (by omega) _ (by omega)
      have hdg : CMto (N-1) r (df g) := by
        intro j hj n hn
        rw [← dif_succ]
        exact hg _ (by omega) _ (by omega)
      have hsf : CMto (N-1) r (fun j => f (j+1)) := by
        intro j hj n hn
        rw [dif_shift]
        exact hf _ (by omega) _ (by omega)
      have hsg : CMto (N-1) r g := by
        intro j hj n hn
        exact hg _ (by omega) _ (by omega)
      exact add_nonneg (ih hdf hsg k (by omega) i (by omega))
        (ih hsf hdg k (by omega) i (by omega))

theorem CM.mul {N : ℕ} {f g : ℕ → ℚ} (hf : CM N f) (hg : CM N g) :
    CM N (fun i => f i * g i) := by
  intro k i hi
  exact CMto.mul (r := k) (f := f) (g := g)
    (fun p _ => hf p) (fun p _ => hg p) k le_rfl i hi

theorem cm_const (N : ℕ) (c : ℚ) (hc : 0 ≤ c) : CM N (fun _ => c) := by
  intro k i _
  cases k with
  | zero => exact hc
  | succ k => rw [dif_const]

def recp (a : ℚ) (n : ℕ) : ℚ := 1/(a+n)

theorem cm_recp (N : ℕ) {a : ℚ} (ha : 0 < a) : CM N (recp a) := by
  suffices H : ∀ r : ℕ, ∀ b : ℚ, 0 < b → CMto N r (recp b) from
    fun k i hi => H k a ha k le_rfl i hi
  intro r
  induction r with
  | zero =>
    intro b hb k hk i hi
    have : k = 0 := by omega
    subst k
    change 0 ≤ 1 / (b+(i:ℚ))
    positivity
  | succ r ih =>
    intro b hb k hk i hi
    cases k with
    | zero => change 0 ≤ 1 / (b+(i:ℚ)); positivity
    | succ k =>
      have he : df (recp b) = fun j => recp b j * recp (b+1) j := by
        funext j
        simp only [df, recp, Nat.cast_add, Nat.cast_one]
        rw [show b + ((j:ℚ)+1) = b+1+j by ring]
        field_simp
        <;> ring
      rw [dif_succ, he]
      exact (ih b hb).mul (ih (b+1) (by positivity)) k (by omega) i (by omega)

theorem cm_geometric (N : ℕ) (r : ℚ) (h : 0 ≤ r) (h' : r ≤ 1) :
    CM N (fun n => r^n) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    change 0 ≤ r^i
    positivity
  | succ k ih =>
    intro i hi
    have he : df (fun n => r^n) = fun j => (1-r) * r^j := by
      funext j
      simp only [df, pow_succ]
      ring
    rw [dif_succ, he, dif_scale]
    exact mul_nonneg (sub_nonneg.mpr h') (ih i (by omega))

theorem cm_gap (m : ℕ) :
    CM (m+2) (fun n => ((m:ℚ)+5) - harmonic (3+n)) := by
  intro k i hi
  cases k with
  | zero =>
    change 0 ≤ (m : ℚ)+5 - harmonic (3+i)
    apply sub_nonneg.mpr
    refine (harmonic_bound _).2.trans ?_
    exact_mod_cast (show 3+i ≤ m+5 by omega)
  | succ k =>
    have e : df (fun n => ((m:ℚ)+5) - harmonic (3+n)) = recp 4 := by
      funext n
      simp only [df, recp, ← harmonic_step]
      ring
    rw [dif_succ, e]
    exact cm_recp (m+2) (by norm_num : (0:ℚ) < 4) k i (by omega)

theorem CM.dec {N : ℕ} {f : ℕ → ℚ} (hf : CM N f) (n : ℕ) (hn : n ≤ N) :
    f n ≤ f 0 := by
  simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, dif]
    using hf.choose n 0 hn

theorem errAt_cm (L : Input) (m : ℕ) (i : Fin m) (hl : 1 ≤ degreeCount L m)
    {f : ℕ → ℚ} (h : CM (m+2) f) :
    |errAt L m i f| ≤ rate L m * f 0 := by
  simpa only [one_mul] using errAt_le L m i hl f f h 1 zero_le_one
    (by intro n hn; rw [abs_of_nonneg (h _ _ hn), one_mul])

private theorem dif_translate (n a b : ℕ) (f : ℕ → ℚ) :
    dif n (fun i => f (a+i)) b = dif n f (a+b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [dif, df, ih, Nat.add_assoc]

private theorem dif_recp (k i j : ℕ) :
    dif k (recp (5+(i:ℚ))) j = dif k (recp (5+(j:ℚ))) i := by
  have he (n : ℕ) : recp (5+(n:ℚ)) = fun x => recp 5 (n+x) := by
    funext x
    simp [recp, Nat.add_assoc, add_assoc]
  simp only [he i, he j, dif_translate, Nat.add_comm]

private theorem cm_recp_x (N k j : ℕ) :
    CM N (fun i => dif k (recp (5+(i:ℚ))) j) := by
  have he : (fun i : ℕ => dif k (recp (5+(i:ℚ))) j) =
      dif k (recp (5+(j:ℚ))) := funext (fun i => dif_recp k i j)
  rw [he]
  intro l i hi
  have eq : ∀ s t : ℕ, ∀ f : ℕ → ℚ, dif s (dif t f) = dif (t+s) f := by
    intro s t f
    induction s with
    | zero => rfl
    | succ s ih => simp only [dif, ih, Nat.add_succ]
  rw [eq]
  exact cm_recp (N+k) (by positivity : 0 < 5+(j:ℚ)) _ _ (by omega)

/-- Left contribution to the finite kernel. The other contribution is its transpose. -/
def halfEntry (f : ℕ → ℚ) (i j : ℕ) : ℚ := f i * recp (5+(i:ℚ)) j

def halfError (L : Input) (m : ℕ) (i j : Fin m) (f : ℕ → ℚ) : ℚ :=
  halfEntry f (3+i.val) (3+j.val) -
    ∑ r : Node L m, ∑ s : Node L m, W L m i r *
      halfEntry f (3+r.val.val) (3+s.val.val) * W L m j s

private theorem err_2d (L : Input) (m : ℕ) (i j : Fin m) (f : ℕ → ℚ) :
    halfError L m i j f =
      errAt L m i (fun x => halfEntry f x (3+j.val)) +
      errAt L m j (halfEntry f (3+i.val)) -
      errAt L m j (fun y => errAt L m i (fun x => halfEntry f x y)) := by
  unfold halfError errAt
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have h : (∑ s : Node L m, ∑ r : Node L m, W L m j s *
      (W L m i r * halfEntry f (3+r.val.val) (3+s.val.val))) =
      ∑ r : Node L m, ∑ s : Node L m, W L m i r *
        halfEntry f (3+r.val.val) (3+s.val.val) * W L m j s := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

private theorem err_dif (L : Input) (m : ℕ) (i : Fin m) (f : ℕ → ℚ) (k n : ℕ) :
    dif k (fun y => errAt L m i (fun x => halfEntry f x y)) n =
      errAt L m i (fun x => f x * dif k (recp (5+(x:ℚ))) n) := by
  unfold errAt halfEntry
  rw [dif_sub, dif_sum Finset.univ k
    (fun r y => W L m i r * (f (3+r.val.val) * recp (5+((3+r.val.val : ℕ):ℚ)) y))]
  simp only [dif_scale]

theorem halfError_cm (L : Input) (m : ℕ) (hl : 1 ≤ degreeCount L m)
    (i j : Fin m) {f : ℕ → ℚ} (hf : CM (m+2) f) :
    |halfError L m i j f| ≤ 3 * rate L m * (f 0 * (1/5)) := by
  let c := rate L m
  have hc : 0 ≤ c := by unfold c rate; positivity
  have hc' : c ≤ 1 := pow_le_one₀ (by norm_num : (0:ℚ) ≤ 3/4) (by norm_num)
  have hc₂ : 0 ≤ f 0 := hf 0 0 (by omega)
  have h00 : recp (5+((0 : ℕ):ℚ)) 0 = 1/5 := by norm_num [recp]
  have hx (y : ℕ) : CM (m+2) (fun x => halfEntry f x y) :=
    hf.mul (cm_recp_x (m+2) 0 y)
  have hy (x : ℕ) (h : x ≤ m+2) : CM (m+2) (halfEntry f x) :=
    (cm_const (m+2) (f x) (hf 0 x h)).mul (cm_recp _ (by positivity))
  have b₁ := (errAt_cm L m i hl (hx (3+j.val))).trans
    (mul_le_mul_of_nonneg_left ((hy 0 (by omega)).dec (3+j.val) (by omega)) hc)
  have b₂ := (errAt_cm L m j hl (hy (3+i.val) (by omega))).trans
    (mul_le_mul_of_nonneg_left ((hx 0).dec (3+i.val) (by omega)) hc)
  have b₃ := errAt_le L m j hl (fun y => errAt L m i (fun x => halfEntry f x y))
    _ (hy 0 (by omega)) c hc (by
      intro n hn
      rw [err_dif]
      have h := errAt_cm L m i hl (hf.mul (cm_recp_x (m+2) (degreeCount L m) n))
      unfold halfEntry
      rw [dif_scale]
      exact h)
  have h₀ : halfEntry f 0 0 = f 0 * (1/5) := by unfold halfEntry; rw [h00]
  have b₄ : c * (c * halfEntry f 0 0) ≤ c * halfEntry f 0 0 := by
    apply mul_le_of_le_one_left
    · rw [h₀]; positivity
    · exact hc'
  rw [err_2d]
  have b₅ := b₃.trans b₄
  rw [h₀] at b₁ b₂ b₅
  dsimp only [c] at b₅
  rw [abs_le]
  obtain ⟨u,v⟩ := abs_le.mp b₁
  obtain ⟨w,z⟩ := abs_le.mp b₂
  obtain ⟨a,b⟩ := abs_le.mp b₅
  constructor <;> linarith

private theorem half_sub (L : Input) (m : ℕ) (i j : Fin m) (f g : ℕ → ℚ) :
    halfError L m i j (fun n => f n - g n) =
      halfError L m i j f - halfError L m i j g := by
  simp only [halfError, halfEntry, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem half_add (L : Input) (m : ℕ) (i j : Fin m) (f g : ℕ → ℚ) :
    halfError L m i j (fun n => f n + g n) =
      halfError L m i j f + halfError L m i j g := by
  simp only [halfError, halfEntry, add_mul, mul_add, Finset.sum_add_distrib]
  ring

private theorem half_mul (L : Input) (m : ℕ) (i j : Fin m) (b : ℚ) (f : ℕ → ℚ) :
    halfError L m i j (fun n => b * f n) = b * halfError L m i j f := by
  simp only [halfError, halfEntry, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem half_sum (L : Input) (m : ℕ) (i j : Fin m)
    (s : Finset ℕ) (f : ℕ → ℕ → ℚ) :
    halfError L m i j (fun n => ∑ a ∈ s, f a n) =
      ∑ a ∈ s, halfError L m i j (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [halfError, halfEntry]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, half_add, ih]

def coeff (L : Input) (m r : ℕ) : ℚ :=
  (L.code.digit (prefixSize L m) r : ℚ) / ((prefixSize L m : ℚ)^4 * (r:ℚ)^3)

def atom (L : Input) (m r n : ℕ) : ℚ := coeff L m r * (1/(r:ℚ))^n

def seqVal (L : Input) (m n : ℕ) : ℚ :=
  (L.code.bias : ℚ) * harmonic (3+n) + (L.code.pole : ℚ) * recp 2 n -
    ∑ r ∈ Finset.Icc 2 (prefixSize L m), atom L m r n

theorem seqVal_eq (L : Input) (m i : ℕ) :
    seqVal L m (3+i) = approxValue L m i := by
  unfold seqVal approxValue
  dsimp only
  rw [← Nat.add_assoc 3 3 i]
  congr 1
  · unfold recp
    push_cast
    ring
  · refine Finset.sum_congr rfl fun r _ => ?_
    unfold atom coeff
    rw [show 6+i = 3+(3+i) by omega, pow_add _ 3 (3+i), div_pow, one_pow]
    ring

private theorem half_series (L : Input) (m : ℕ) (i j : Fin m)
    (hl : 1 ≤ degreeCount L m) (hp : L.d*m^2 ≤ (prefixSize L m)^4) :
    |halfError L m i j (fun n => ∑ r ∈ Finset.Icc 2 (prefixSize L m), atom L m r n)| ≤
      (3 * rate L m / 5) * (2*(L.d : ℚ)) := by
  let S := Finset.Icc 2 (prefixSize L m)
  have hc : 0 ≤ rate L m := by unfold rate; positivity
  rw [half_sum L m i j S (atom L m)]
  calc
    _ ≤ ∑ r ∈ S, |halfError L m i j (atom L m r)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ S, (3 * rate L m / 5) * |coeff L m r| := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' : 1 ≤ (r:ℚ) := by
        exact_mod_cast (show 1 ≤ r from le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hr).1)
      have hh := halfError_cm L m hl i j
        (cm_geometric (m+2) (1/(r:ℚ)) (by positivity) (one_div_le_one_div_of_le
          (by norm_num : (0:ℚ) < 1) hr' |>.trans (by norm_num)))
      change |halfError L m i j (fun n => coeff L m r * (1/(r:ℚ))^n)| ≤ _
      rw [half_mul, abs_mul, mul_comm _ |coeff L m r|]
      exact mul_le_mul_of_nonneg_left (by simpa only [pow_zero, one_mul, ← div_eq_mul_one_div] using hh)
        (abs_nonneg _)
    _ = (3 * rate L m / 5) * ∑ r ∈ S, |coeff L m r| := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (raw_cost L m hp) (by positivity)

private theorem half_bound (L : Input) (m : ℕ) (i j : Fin m)
    (hl : 1 ≤ degreeCount L m) (hp : L.d*m^2 ≤ (prefixSize L m)^4) :
    |halfError L m i j (seqVal L m)| ≤ 3 * rate L m * (workBound L m : ℚ) / 2 := by
  let c := rate L m
  have hc : 0 ≤ c := by unfold c rate; positivity
  have hh : |halfError L m i j (fun n => harmonic (3+n))| ≤
      3 * c * (2*((m:ℚ)+5) / 5) := by
    have eq : (fun n : ℕ => harmonic (3+n)) =
        fun n => ((m:ℚ)+5) - (((m:ℚ)+5) - harmonic (3+n)) := by
      funext n
      ring
    rw [eq, half_sub]
    refine le_trans (abs_sub _ _) ?_
    have h₁ := halfError_cm L m hl i j (cm_const (m+2) ((m:ℚ)+5) (by positivity))
    have h₂ := halfError_cm L m hl i j (cm_gap m)
    have h₃ := mul_nonneg hc (harmonic_bound (3+0)).1
    dsimp only [c] at h₃ ⊢
    linarith
  have he := halfError_cm L m hl i j (cm_recp (m+2) (by norm_num : (0:ℚ) < 2))
  have hr := half_series L m i j hl hp
  have hh' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℚ) L.code.bias)
  have he' := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℚ) L.code.pole)
  change |halfError L m i j (fun n =>
    (L.code.bias:ℚ) * harmonic (3+n) + (L.code.pole:ℚ) * recp 2 n -
      ∑ r ∈ Finset.Icc 2 (prefixSize L m), atom L m r n)| ≤ _
  rw [half_sub, half_add, half_mul, half_mul]
  refine le_trans (abs_sub _ _) ?_
  refine le_trans (add_le_add (abs_add_le _ _) hr) ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) L.code.bias),
    abs_of_nonneg (Nat.cast_nonneg (α := ℚ) L.code.pole)]
  refine le_trans (add_le_add (add_le_add hh' he') le_rfl) ?_
  change _ ≤ 3 * c * (workBound L m : ℚ) / 2
  unfold workBound
  push_cast
  rw [show recp 2 0 = 1 / 2 by norm_num [recp]]
  dsimp only [c] at hc ⊢
  linarith only [mul_nonneg hc (Nat.cast_nonneg (α := ℚ) L.code.bias),
    mul_nonneg hc (Nat.cast_nonneg (α := ℚ) L.code.pole),
    mul_nonneg hc (Nat.cast_nonneg (α := ℚ) L.d),
    mul_nonneg (mul_nonneg hc (Nat.cast_nonneg (α := ℚ) L.code.bias))
      (Nat.cast_nonneg (α := ℚ) m)]

private theorem entry_sum (L : Input) (m i j : ℕ) :
    (approxValue L m i + approxValue L m j) / (11+(i:ℚ)+(j:ℚ)) =
      halfEntry (seqVal L m) (3+i) (3+j) + halfEntry (seqVal L m) (3+j) (3+i) := by
  unfold halfEntry recp
  rw [seqVal_eq, seqVal_eq]
  push_cast
  rw [show 5 + (3+(i:ℚ)) + (3+(j:ℚ)) = 11+i+j by ring,
      show 5 + (3+(j:ℚ)) + (3+(i:ℚ)) = 11+i+j by ring]
  ring

theorem interpolate_Q (L : Input) (m : ℕ) (he : eligible L m)
    (hp : L.d*m^2 ≤ (prefixSize L m)^4) (hl : 1 ≤ degreeCount L m)
    (hr : 300*workBound L m*m^3*3^(degreeCount L m) ≤ 4^(degreeCount L m))
    (i j : Fin m) :
    |(approxValue L m i.val + approxValue L m j.val) /
      (11+(i.val : ℚ)+(j.val : ℚ)) - reconstructed L m i j| ≤ 1 / (100*(m : ℚ)^3) := by
  let f := seqVal L m
  have eq : (approxValue L m i.val + approxValue L m j.val) /
      (11+(i.val : ℚ)+(j.val : ℚ)) - reconstructed L m i j =
      halfError L m i j f + halfError L m j i f := by
    have e : reconstructed L m i j =
        (∑ r : Node L m, ∑ s : Node L m, W L m i r *
          halfEntry f (3+r.val.val) (3+s.val.val) * W L m j s) +
        (∑ s : Node L m, ∑ r : Node L m, W L m j s *
          halfEntry f (3+s.val.val) (3+r.val.val) * W L m i r) := by
      conv_rhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold smallB
      rw [entry_sum]
      dsimp only [f]
      ring
    rw [entry_sum, e]
    unfold halfError
    dsimp only [f]
    ring
  rw [eq]
  refine le_trans (abs_add_le _ _) (le_trans
    (add_le_add (half_bound L m i j hl hp) (half_bound L m j i hl hp)) ?_)
  have hm : 0 < m := by unfold eligible at he; omega
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  let l := degreeCount L m
  have hq : 300*(workBound L m : ℚ)*(m:ℚ)^3*3^l ≤ (4:ℚ)^l := by exact_mod_cast hr
  rw [show rate L m = 3^l / (4:ℚ)^l by unfold rate; rw [div_pow]]
  field_simp
  <;> linarith only [hq]

end DiffBound

theorem interpolation_entry (L : Input) (m : ℕ) (he : eligible L m)
    (hp : L.d*m^2 ≤ (prefixSize L m)^4) (hl : 1 ≤ degreeCount L m)
    (hr : 300*workBound L m*m^3*3^(degreeCount L m) ≤ 4^(degreeCount L m))
    (_hw : ∀ i j : Node L m, W L m i.val j = if i=j then 1 else 0)
    (i j : Fin m) :
    |(((approxValue L m i.val + approxValue L m j.val) /
      (11+(i.val : ℚ)+(j.val : ℚ)) : ℚ) : ℝ) - (reconstructed L m i j : ℝ)| ≤
      1 / (100*(m : ℝ)^3) := by
  have h := DiffBound.interpolate_Q L m he hp hl hr i j
  have hr' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr' ⊢
  exact hr'

end URHConditional.RRHerglotzFrontier
end
