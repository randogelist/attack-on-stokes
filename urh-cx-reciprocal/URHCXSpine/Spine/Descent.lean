import URHCXSpine.Spine.Basic

/-!
# CX₅. Finite descent for the remaining motives

The three registries are fixed before any node is chosen. A node records
the identity H X^e = ∏ L_i ∏ Y_j, with repetitions allowed. The Y_j have
strictly smaller depth. Only H needs to have nonnegative order on the
right. An arithmetic constructor below uses fixed logarithmic derivative
coefficients and an explicit additive order readout.
-/

set_option autoImplicit false

namespace URHCXSpine

structure DescentNode (I M H : Type) where
  exponent : ℕ
  positive : 0 < exponent
  auxiliary : H
  leafCount : ℕ
  leaf : Fin leafCount → I
  childCount : ℕ
  child : Fin childCount → M

variable {I M H : Type}

def DescentNode.Earlier (r : DescentNode I M H) (depth : M → ℕ) (m : M) : Prop :=
  ∀ j, depth (r.child j) < depth m

def DescentNode.OrderIdentity (r : DescentNode I M H)
    (known : I → ℂ → ℤ) (motive : M → ℂ → ℤ) (cofactor : H → ℂ → ℤ) (m : M) : Prop :=
  ∀ z, Right z →
    cofactor r.auxiliary z + (r.exponent : ℤ) * motive m z =
      (∑ i, known (r.leaf i) z) + ∑ j, motive (r.child j) z

/-- The order form of CX₅. There is no common upper bound on the depths.
The cofactor must be a member of the independently supplied registry. -/
def CX_5 (known : I → ℂ → ℤ) (motive : M → ℂ → ℤ) (cofactor : H → ℂ → ℤ) : Prop :=
  ∃ depth : M → ℕ, ∀ m : M, ∃ r : DescentNode I M H,
    r.Earlier depth m ∧
    (∀ z, Right z → 0 ≤ cofactor r.auxiliary z) ∧
    r.OrderIdentity known motive cofactor m

variable {known : I → ℂ → ℤ} {motive : M → ℂ → ℤ} {cofactor : H → ℂ → ℤ}

theorem DescentNode.propagate (r : DescentNode I M H) {m : M}
    (identity : r.OrderIdentity known motive cofactor m)
    (regular : ∀ z, Right z → 0 ≤ cofactor r.auxiliary z)
    (leaves : ∀ i, NoZero (known (r.leaf i)))
    (children : ∀ j, NoZero (motive (r.child j))) : NoZero (motive m) := by
  intro z hz
  have hl : (∑ i, known (r.leaf i) z) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => leaves i z hz)
  have hc : (∑ j, motive (r.child j) z) ≤ 0 :=
    Finset.sum_nonpos (fun j _ => children j z hz)
  apply le_of_not_gt
  intro hpos
  have he : (0 : ℤ) < (r.exponent : ℤ) := by exact_mod_cast r.positive
  have h := add_pos_of_nonneg_of_pos (regular z hz) (mul_pos he hpos)
  rw [identity z hz] at h
  exact (not_lt_of_ge (add_nonpos hl hc)) h

/-- At depth zero the list of unfinished children is necessarily empty. -/
theorem motives_of_CX_5 (leaves : ∀ i, NoZero (known i))
    (cx : CX_5 known motive cofactor) : ∀ m, NoZero (motive m) := by
  obtain ⟨depth, rows⟩ := cx
  have bounded (n : ℕ) : ∀ m : M, depth m < n → NoZero (motive m) := by
    induction n with
    | zero =>
      intro m hm
      exact (Nat.not_lt_zero (depth m) hm).elim
    | succ n ih =>
      intro m hm
      obtain ⟨r, before, regular, identity⟩ := rows m
      exact r.propagate identity regular (fun i => leaves (r.leaf i))
        (fun j => ih (r.child j) (lt_of_lt_of_le (before j) (Nat.le_of_lt_succ hm)))
  exact fun m => bounded (depth m + 1) m (Nat.lt_succ_self _)

/-! ## Arithmetic input for the order identity -/

/-- Use the integral span of the genuine logarithmic derivative columns
with all prime powers, ramified factors and any corrections included.
The arithmetic realization fixes these columns independently of the orders. -/
structure DescentEulerRows (I M H : Type) where
  columns : AddSubgroup (ℕ → ℂ)
  base : I → columns
  target : M → columns
  extra : H → columns

/-- Realization input. Compatible meromorphic continuations must assign
the same order to any two equal virtual Euler columns. In particular a
power identity alone does not construct a continuation of its base. -/
def DescentEulerRows.Readout (a : DescentEulerRows I M H)
    (known : I → ℂ → ℤ) (motive : M → ℂ → ℤ) (cofactor : H → ℂ → ℤ) : Prop :=
  ∀ z, Right z → ∃ ord : a.columns →+ ℤ,
    (∀ i, ord (a.base i) = known i z) ∧
    (∀ m, ord (a.target m) = motive m z) ∧
    (∀ h, ord (a.extra h) = cofactor h z)

def DescentNode.Matches (r : DescentNode I M H) (a : DescentEulerRows I M H)
    (m : M) : Prop :=
  a.extra r.auxiliary + r.exponent • a.target m =
    (∑ i, a.base (r.leaf i)) + ∑ j, a.target (r.child j)

theorem CX_5_of_euler (a : DescentEulerRows I M H)
    (readout : a.Readout known motive cofactor) (depth : M → ℕ)
    (rows : ∀ m : M, ∃ r : DescentNode I M H,
      r.Earlier depth m ∧ (∀ z, Right z → 0 ≤ cofactor r.auxiliary z) ∧
      r.Matches a m) : CX_5 known motive cofactor := by
  refine ⟨depth, ?_⟩
  intro m
  obtain ⟨r, before, regular, eq⟩ := rows m
  refine ⟨r, before, regular, ?_⟩
  intro z hz
  obtain ⟨ord, hbase, htarget, hextra⟩ := readout z hz
  unfold DescentNode.Matches at eq
  simpa only [map_add, map_nsmul, map_sum, nsmul_eq_mul, hbase, htarget, hextra]
    using congrArg ord eq

/-! ## The three intermediate fields of an S₅ extension -/

/-- The permutation identity X T₁₅ = T₆ T₁₀ suffices by itself. No
continuation of an individual nontrivial constituent is required. -/
theorem s5_descent {x t6 t10 t15 : ℂ → ℤ}
    (identity : ∀ z, Right z → t15 z + x z = t6 z + t10 z)
    (h6 : NoZero t6) (h10 : NoZero t10)
    (regular : ∀ z, Right z → 0 ≤ t15 z) : NoZero x := by
  intro z hz
  calc
    x z ≤ t15 z + x z := le_add_of_nonneg_left (regular z hz)
    _ = t6 z + t10 z := identity z hz
    _ ≤ 0 := add_nonpos (h6 z hz) (h10 z hz)

/-- The fixed-coset decompositions have constituents 1 + W', 1 + V + W
and 1 + V + W + W'. Their actual order readouts are inputs. The degree-15
function need only be holomorphic on the right. -/
theorem s5_descent_of_constituents
    {x v w wSign t6 t10 t15 : ℂ → ℤ}
    (six : ∀ z, Right z → t6 z = x z + wSign z)
    (ten : ∀ z, Right z → t10 z = x z + v z + w z)
    (fifteen : ∀ z, Right z → t15 z = x z + v z + w z + wSign z)
    (h6 : NoZero t6) (h10 : NoZero t10)
    (regular : ∀ z, Right z → 0 ≤ t15 z) : NoZero x := by
  refine s5_descent ?_ h6 h10 regular
  intro z hz
  rw [six z hz, ten z hz, fifteen z hz]
  ring

end URHCXSpine
