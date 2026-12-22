import FRONTIER10A.Spine.Receiver

/-! C07. All comparisons take place in the rationals. A proposed solve can
be checked by multiplication. No Hilbert inverse theorem is required. -/
set_option autoImplicit false
namespace URHConditional.FRONTIER10A.C07

open S01Core
variable {k m : ℕ}

def H (i j : Fin k) : ℚ := 1 / ((i.val : ℚ) + j.val + 1)

def gram (x : Fin k → ℚ) : ℚ := ∑ i, ∑ j, x i * H i j * x j

def line (r : ℕ) (x : Fin k → ℚ) (i : Fin k) : ℚ :=
  x i / ((i.val : ℚ) + r + 1)

def residual (r : ℕ) (x : Fin k → ℚ) (i : Fin k) : ℚ :=
  ((i.val : ℚ) - r) * line r x i

/-- Eliminate a Cauchy pivot by rational arithmetic. -/
theorem pivot (r : ℕ) (x : Fin k → ℚ) :
    gram x = (2 * (r : ℚ) + 1) * (∑ i, line r x i)^2 + gram (residual r x) := by
  have step (i j : Fin k) :
      x i * H i j * x j =
        (2 * (r : ℚ) + 1) * line r x i * line r x j +
          residual r x i * H i j * residual r x j := by
    have hi : (0 : ℚ) < (i.val : ℚ) + (r : ℚ) + 1 := by positivity
    have hj : (0 : ℚ) < (j.val : ℚ) + (r : ℚ) + 1 := by positivity
    have hij : (0 : ℚ) < (i.val : ℚ) + j.val + 1 := by positivity
    unfold residual line H
    field_simp <;> ring
  have square :
      (∑ i, ∑ j, (2 * (r : ℚ) + 1) * line r x i * line r x j) =
        (2 * (r : ℚ) + 1) * (∑ i, line r x i)^2 := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
  unfold gram
  simp_rw [step, Finset.sum_add_distrib]
  rw [square]

theorem gram_nonneg (x : Fin k → ℚ) : 0 ≤ gram x := by
  have aux (n : ℕ) : ∀ (r : ℕ) (y : Fin k → ℚ), k ≤ n + r →
      (∀ i : Fin k, i.val < r → y i = 0) → 0 ≤ gram y := by
    induction n with
    | zero =>
        intro r y hr hy
        have h0 (i : Fin k) : y i = 0 := hy i (by omega)
        simp [gram, h0]
    | succ n ih =>
        intro r y hr hy
        rw [pivot r y]
        refine add_nonneg (by positivity) (ih (r+1) (residual r y) (by omega) ?_)
        intro i hi
        by_cases he : i.val = r
        · simp [residual, he]
        · simp [residual, line, hy i (by omega)]
  exact aux k 0 x (by omega) (by intro i hi; omega)

theorem moment_sq_le (x : Fin k → ℚ) :
    (∑ i, line 0 x i)^2 ≤ gram x := by
  rw [pivot 0 x]
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
  exact le_add_of_nonneg_right (gram_nonneg (residual 0 x))

def idx (h : 11 * (k - 1) < m) (i : Fin k) : Fin m :=
  ⟨11 * i.val, by omega⟩

def spread (h : 11 * (k - 1) < m) (u : Fin k → ℚ) (a : Fin m) : ℚ :=
  ∑ i, if idx h i = a then u i else 0

private theorem spread_sum (h : 11 * (k - 1) < m) (u : Fin k → ℚ) (f : Fin m → ℚ) :
    (∑ a, spread h u a * f a) = ∑ i, u i * f (idx h i) := by
  unfold spread
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem spread_form (c : Code) (h : 11 * (k - 1) < m) (u : Fin k → ℚ) :
    form c m (spread h u) =
      ∑ i, ∑ j, u i * grid c m (11*i.val) (11*j.val) * u j := by
  have row (a : Fin m) :
      (∑ b, grid c m a.val b.val * spread h u b) =
        ∑ j, grid c m a.val (11*j.val) * u j := by
    simpa only [mul_comm, idx] using
      spread_sum h u (fun b => grid c m a.val b.val)
  unfold form
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [spread_sum h u (fun a => ∑ b : Fin m, grid c m a.val b.val * spread h u b)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun r : ℚ => u i * r) (row (idx h i))

def s (c : Code) (m : ℕ) (i : Fin k) : ℚ := sample c m (11 * i.val)

def g (c : Code) (m : ℕ) (i : Fin k) : ℚ :=
  (s c m i - c.bias) / (s c m i + c.bias)

def state (c : Code) (m : ℕ) (v : Fin k → ℚ) (j : ℕ) (i : Fin k) : ℚ :=
  g c m i ^ j * v i

def coord (c : Code) (m : ℕ) (v : Fin k → ℚ) (j : ℕ) (i : Fin k) : ℚ :=
  state c m v j i / (s c m i + c.bias)

def z (c : Code) (h : 11 * (k - 1) < m) (v : Fin k → ℚ) (j : ℕ) :=
  spread h (coord c m v j)

def cost (c : Code) (m : ℕ) (v : Fin k → ℚ) (j : ℕ) : ℚ :=
  22 * (c.bias : ℚ) / (m : ℚ)^2 * (∑ i, (coord c m v j i)^2)

def delta (c : Code) (m : ℕ) (v : Fin k → ℚ) (p : ℕ) : ℚ :=
  ∑ j ∈ Finset.range p, cost c m v j

private theorem scalar (a b t x y d : ℚ) (ha : a+t ≠ 0) (hb : b+t ≠ 0)
    (hd : 0 < d) :
    22*t * (x/(a+t) * ((a+b)/(11*d)) * (y/(b+t))) =
      x * (1/d) * y - ((a-t)/(a+t)*x) * (1/d) * ((b-t)/(b+t)*y) := by
  field_simp <;> ring

theorem step (c : Code) (h : 11 * (k - 1) < m) (v : Fin k → ℚ)
    (hd : ∀ i : Fin k, s c m i + c.bias ≠ 0) (j : ℕ) :
    22 * (c.bias : ℚ) * form c m (z c h v j) =
      gram (state c m v j) - gram (state c m v (j+1)) + cost c m v j := by
  let u := coord c m v j
  let a := state c m v j
  let b := state c m v (j+1)
  have succ (i : Fin k) : b i = g c m i * a i := by
    dsimp [a, b, state]
    rw [pow_succ]
    ring
  have entry (i l : Fin k) :
      22 * (c.bias : ℚ) * (u i * grid c m (11*i.val) (11*l.val) * u l) =
        (a i * H i l * a l - b i * H i l * b l) +
        (if i = l then 22 * (c.bias : ℚ) / (m : ℚ)^2 * (u i)^2 else 0) := by
    have hden : 11 + ((11*i.val : ℕ) : ℚ) + ((11*l.val : ℕ) : ℚ) =
        11 * ((i.val : ℚ) + l.val + 1) := by push_cast; ring
    have hf : 22 * (c.bias : ℚ) * (u i *
        ((s c m i + s c m l) / (11 * ((i.val : ℚ) + l.val + 1))) * u l) =
        a i * H i l * a l - b i * H i l * b l := by
      rw [succ i, succ l]
      exact scalar (s c m i) (s c m l) c.bias (a i) (a l)
        ((i.val : ℚ) + l.val + 1) (hd i) (hd l) (by positivity)
    have hg : grid c m (11*i.val) (11*l.val) =
        (s c m i + s c m l) / (11 * ((i.val : ℚ) + l.val + 1)) +
          (if 11*i.val = 11*l.val then ((m : ℚ)⁻¹)^2 else 0) := by
      unfold grid s
      rw [hden]
    rw [hg, mul_add (u i), add_mul, mul_add (22 * (c.bias : ℚ)), hf]
    congr 1
    by_cases hil : i = l
    · subst l
      rw [if_pos (rfl : 11 * i.val = 11 * i.val), if_pos (rfl : i = i)]
      simp only [div_eq_mul_inv, inv_pow]
      ring
    · have hne : 11 * i.val ≠ 11 * l.val := by
        intro he
        exact hil (Fin.ext (by omega))
      simp [hil, hne]
  unfold z
  rw [spread_form]
  change 22 * (c.bias : ℚ) *
    (∑ i : Fin k, ∑ l : Fin k, u i * grid c m (11*i.val) (11*l.val) * u l) =
    gram a - gram b + cost c m v j
  simp_rw [Finset.mul_sum, entry, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  unfold gram cost
  rw [Finset.mul_sum]
  simp [a, b, u]

/-- Exact telescope on the original signed grid. -/
theorem telescope (c : Code) (h : 11 * (k - 1) < m) (v : Fin k → ℚ)
    (hd : ∀ i : Fin k, s c m i + c.bias ≠ 0) (p : ℕ) :
    22 * (c.bias : ℚ) * (∑ j ∈ Finset.range p, form c m (z c h v j)) =
      gram v - gram (state c m v p) + delta c m v p := by
  unfold delta
  induction p with
  | zero =>
      have hz : state c m v 0 = v := by funext i; simp [state]
      simp [hz]
  | succ p ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, step c h v hd p]
      ring

/-- The inverse formula proposes a rational vector. Validation consists of
multiplication by H and is independent of the method that found the vector. -/
def legendre (l i : Fin k) : ℚ :=
  if i.val ≤ l.val then (-1 : ℚ) ^ (l.val-i.val) * Nat.choose l.val i.val *
    Nat.choose (l.val+i.val) i.val else 0

def proposal (c : Code) (m p k : ℕ) (i : Fin k) : ℚ :=
  ∑ l : Fin k, legendre l i * (2 * (l.val : ℚ) + 1) *
    (∑ j : Fin k, legendre l j * (g c m j ^ p / ((j.val : ℚ) + 1)))

def Solves (c : Code) (m p : ℕ) (v : Fin k → ℚ) : Prop :=
  ∀ i : Fin k, (∑ l, H i l * v l) = g c m i ^ p / ((i.val : ℚ) + 1)

instance (c : Code) (m p : ℕ) (v : Fin k → ℚ) : Decidable (Solves c m p v) := by
  unfold Solves
  infer_instance

theorem solve_moment (c : Code) (m p : ℕ) (v : Fin k → ℚ) (hv : Solves c m p v) :
    gram v = ∑ i, line 0 (state c m v p) i := by
  unfold gram
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hv i]
  simp only [line, state, Nat.cast_zero, add_zero]
  ring

def multiplier (x : Fin m → ℚ) : ℚ := ∏ i, ((x i).den : ℚ)

def clearDen (x : Fin m → ℚ) (i : Fin m) : ℤ :=
  (∏ j ∈ Finset.univ.erase i, ((x j).den : ℤ)) * (x i).num

def liftInt (u : Fin m → ℤ) (i : Fin m) : ℚ := u i

theorem clearDen_spec (x : Fin m → ℚ) (i : Fin m) :
    liftInt (clearDen x) i = multiplier x * x i := by
  have hp : (0 : ℚ) < ((x i).den : ℚ) := by exact_mod_cast (x i).den_pos
  have hnum : ((x i).num : ℚ) = ((x i).den : ℚ) * x i := by
    rw [mul_comm]
    exact (div_eq_iff hp.ne').mp (Rat.num_div_den (x i))
  unfold liftInt clearDen multiplier
  push_cast
  rw [← Finset.prod_erase_mul Finset.univ (fun j => ((x j).den : ℚ))
    (Finset.mem_univ i), hnum, mul_assoc]

theorem clear_negative (c : Code) (x : Fin m → ℚ) (hx : form c m x < 0) :
    form c m (liftInt (clearDen x)) < 0 := by
  have hp : 0 < multiplier x :=
    Finset.prod_pos fun i _ => by exact_mod_cast (x i).den_pos
  have eq : form c m (liftInt (clearDen x)) = multiplier x ^ 2 * form c m x := by
    unfold form
    simp_rw [clearDen_spec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [eq]
  exact mul_neg_of_pos_of_neg (pow_pos hp _) hx

theorem reject (c : Code) (x : Fin m → ℚ) (hx : form c m x < 0) : ¬ Pass c m := by
  intro hpass
  have hne : x ≠ 0 := by
    intro he
    rw [he] at hx
    simp [form] at hx
  exact (not_lt_of_ge (((pass_iff_strict c m).mp hpass).2 x hne).le) hx

/-- A direct terminal comparison works with any v, without a prior solve. -/
theorem of_terminal (c : Code) (h : 11 * (k - 1) < m) (p : ℕ) (v : Fin k → ℚ)
    (hd : ∀ i : Fin k, s c m i + c.bias ≠ 0)
    (gap : delta c m v p < gram (state c m v p) - gram v) :
    ∃ j < p, form c m (z c h v j) < 0 ∧
      form c m (liftInt (clearDen (z c h v j))) < 0 ∧ ¬ Pass c m := by
  have hex : ∃ j < p, form c m (z c h v j) < 0 := by
    by_contra! hnone
    have hn : 0 ≤ ∑ j ∈ Finset.range p, form c m (z c h v j) :=
      Finset.sum_nonneg fun j hj => hnone j (Finset.mem_range.mp hj)
    have hh := mul_nonneg (show (0 : ℚ) ≤ 22 * (c.bias : ℚ) by positivity) hn
    rw [telescope c h v hd p] at hh
    linarith only [hh, gap]
  obtain ⟨j, hj, hj'⟩ := hex
  exact ⟨j, hj, hj', clear_negative c _ hj', reject c _ hj'⟩

/-- The finite C07 energy-gap test. A strict gap itself forces p > 0. -/
theorem main (c : Code) (h : 11 * (k - 1) < m) (p : ℕ) (v : Fin k → ℚ)
    (hd : ∀ i : Fin k, s c m i + c.bias ≠ 0) (hv : Solves c m p v)
    (gap : delta c m v p < gram v ^ 2 - gram v) :
    ∃ j < p, form c m (z c h v j) < 0 ∧
      form c m (liftInt (clearDen (z c h v j))) < 0 ∧ ¬ Pass c m := by
  have bound : gram v ^ 2 ≤ gram (state c m v p) := by
    rw [solve_moment c m p v hv]
    exact moment_sq_le _
  exact of_terminal c h p v hd (gap.trans_le (sub_le_sub bound le_rfl))

/-- The finite list of failing exponents is computable from the code. -/
def hits (c : Code) (h : 11 * (k - 1) < m) (p : ℕ) (v : Fin k → ℚ) : Finset ℕ :=
  (Finset.range p).filter (fun j => form c m (z c h v j) < 0)

theorem hits_nonempty (c : Code) (h : 11 * (k - 1) < m) (p : ℕ) (v : Fin k → ℚ)
    (hd : ∀ i : Fin k, s c m i + c.bias ≠ 0) (hv : Solves c m p v)
    (gap : delta c m v p < gram v ^ 2 - gram v) :
    (hits c h p v).Nonempty := by
  obtain ⟨j, hj, hj', _⟩ := main c h p v hd hv gap
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj'⟩⟩

def firstVector (c : Code) (h : 11 * (k - 1) < m) (p : ℕ) (v : Fin k → ℚ)
    (hh : (hits c h p v).Nonempty) : Fin m → ℤ :=
  clearDen (z c h v ((hits c h p v).min' hh))

theorem firstVector_spec (c : Code) (h : 11 * (k - 1) < m) (p : ℕ) (v : Fin k → ℚ)
    (hh : (hits c h p v).Nonempty) :
    form c m (liftInt (firstVector c h p v hh)) < 0 ∧ ¬ Pass c m := by
  have hit := (hits c h p v).min'_mem hh
  unfold hits at hit
  have hx := (Finset.mem_filter.mp hit).2
  exact ⟨clear_negative c _ hx, reject c _ hx⟩

end URHConditional.FRONTIER10A.C07
